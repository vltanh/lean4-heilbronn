module

public import Heilbronn.Ten.IntervalCertificate
public import Heilbronn.Ten.OneCorner.TwoLowerSideTop.Factors

/-! Relate literal physical-coordinate polynomials to normalized certificate expressions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr IntervalCertificate
open TwoLowerSideTop (Endpoints Box coord coord_eval unitCoordinates unit_mem)

def productExpr : List Expr → Expr
  | [] => k 1
  | e :: es => e * productExpr es

def sumExpr : List Expr → Expr
  | [] => k 0
  | e :: es => e + sumExpr es

def physicalExpr (x : ℕ → Expr) (p : Polynomial) : Expr :=
  sumExpr (p.map (fun t => k t.1 * productExpr (t.2.map x)))

theorem productExpr_eval (z : ℕ → ℝ) (es : List Expr) :
    (productExpr es).eval z = (es.map (Expr.eval z)).prod := by
  induction es with
  | nil => simp [productExpr]
  | cons e es ih => simp [productExpr,ih]

theorem sumExpr_eval (z : ℕ → ℝ) (es : List Expr) :
    (sumExpr es).eval z = (es.map (Expr.eval z)).sum := by
  induction es with
  | nil => simp [sumExpr]
  | cons e es ih => simp [sumExpr,ih]

theorem physicalExpr_eval (x : ℕ → Expr) (p : Polynomial) (z : ℕ → ℝ) :
    (physicalExpr x p).eval z = p.eval (fun i => (x i).eval z) := by
  simp [physicalExpr,IntervalCertificate.Polynomial.eval,sumExpr_eval,productExpr_eval,List.map_map,Function.comp_def]

theorem physicalExpr_unit (bounds : Endpoints) (z : ℕ → ℝ) (p : Polynomial)
    (hw : ∀ i, (bounds i).1 < (bounds i).2) :
    (physicalExpr (coord bounds) p).eval (unitCoordinates bounds z) = p.eval z := by
  rw [physicalExpr_eval]
  simp only [coord_eval _ _ hw]

def samePoly (a b : Expr) : Bool :=
  decide (a.deg < 32 ∧ b.deg < 32) &&
    (trimZeros (scalePoly b.toPoly.1 a.toPoly.2) == trimZeros (scalePoly a.toPoly.1 b.toPoly.2))

theorem samePoly_sound {a b : Expr} (hc : samePoly a b = true) (z : ℕ → ℝ) :
    a.eval z = b.eval z := by
  simp only [samePoly,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨ap,ae,_⟩ := a.toPoly_spec z hc.1.1
  obtain ⟨bp,be,_⟩ := b.toPoly_spec z hc.1.2
  have he := congrArg (Cert.Poly.eval z) hc.2
  simp only [eval_trimZeros,eval_scalePoly,Int.cast_natCast,ae,be] at he
  have hp : 0 < (a.toPoly.1 : ℝ)*(b.toPoly.1 : ℝ) := by positivity
  apply mul_left_cancel₀ hp.ne'
  nlinarith only [he]

def weightedExpr (fs : List Expr) (ts : List (ℤ × List ℕ)) : Expr :=
  sumExpr (ts.map (fun (w,ks) => k (w : ℚ) * productExpr (ks.map (fun i => fs.getD i (k 0)))))

theorem weightedExpr_nonneg (fs : List Expr) (ts : List (ℤ × List ℕ)) (z : ℕ → ℝ)
    (ht : ∀ t ∈ ts, 0 ≤ t.1) (hf : ∀ f ∈ fs, 0 ≤ f.eval z) :
    0 ≤ (weightedExpr fs ts).eval z := by
  rw [weightedExpr,sumExpr_eval]
  simp only [List.map_map]
  apply List.sum_nonneg
  intro r hr
  obtain ⟨⟨w,ks⟩,he,rfl⟩ := List.mem_map.mp hr
  change 0 ≤ (k (w : ℚ) * productExpr (ks.map (fun i => fs.getD i (k 0)))).eval z
  rw [eval_times,eval_k,productExpr_eval,List.map_map]
  apply mul_nonneg
  · exact_mod_cast ht (w,ks) he
  · apply List.prod_nonneg
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    by_cases hi : i < fs.length
    · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using hf fs[i] (List.getElem_mem hi)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),eval_k]

def linearizedNonneg (fs : List Expr) (ts : List (ℤ × List ℕ)) (target : Expr) : Bool :=
  ts.all (fun t => decide (0 ≤ t.1)) && samePoly (weightedExpr fs ts) target

theorem linearizedNonneg_sound {fs : List Expr} {ts : List (ℤ × List ℕ)} {target : Expr}
    (hc : linearizedNonneg fs ts target = true) (z : ℕ → ℝ) (hf : ∀ f ∈ fs, 0 ≤ f.eval z) :
    0 ≤ target.eval z := by
  simp only [linearizedNonneg,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  rw [← samePoly_sound hc.2 z]
  exact weightedExpr_nonneg _ _ _ hc.1 hf

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
