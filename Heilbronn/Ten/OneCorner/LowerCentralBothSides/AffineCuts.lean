module

public import Heilbronn.Ten.OneCorner.LowerCentralBothSides.AreaRelations
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.AffineTerminal

/-! Weighted affine consequences of actual areas, with immutable envelope endpoints. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralBothSides

open Cover SignTrace Cert Expr IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint Relation canCut canCut_sound areaVars recordAt select)
open CentralPairThreeCaps (EnvelopeTerm RecordsHold record_sound physicalExpr physicalExpr_eval samePoly samePoly_sound
  sumExpr sumExpr_eval)

inductive AffineFactor
  | bound (reference : ℕ)
  | relation (r : Relation) (sg : Bool)
  | envelope (r : Relation) (sg : Bool) (terms : List EnvelopeTerm)

def AffineFactor.expr (f : AffineFactor) (tb : List SFact) (rs : Array Endpoint) : Expr :=
  match f with
  | .bound ref =>
    let e := recordAt rs ref
    if e.lower then v e.index-k e.value else k e.value-v e.index
  | .relation r sg => (r.index tb sg).elim (k 0) (physicalExpr v)
  | .envelope r sg ts =>
    if ts.all (fun t => t.check rs) then
      (r.index tb sg).elim (k 0) (fun p =>
        if samePoly (sumExpr (ts.map (fun t => t.raw rs))) (physicalExpr v p) then
          sumExpr (ts.map (fun t => t.affine rs)) else k 0)
    else k 0

structure WeightedAffineFactor where
  weight : ℤ
  factor : AffineFactor

structure AffineCut where
  factors : List WeightedAffineFactor
  polynomial : Polynomial
  bounds : List ℕ

def AffineCut.expr (r : AffineCut) (tb : List SFact) (rs : Array Endpoint) : Expr :=
  sumExpr (r.factors.map fun f => k (f.weight : ℚ) * f.factor.expr tb rs)

def AffineCut.check (r : AffineCut) (tb : List SFact) (rs : Array Endpoint) (out : Endpoint) : Bool :=
  r.factors.all (fun f => decide (0 < f.weight)) &&
    samePoly (r.expr tb rs) (physicalExpr v r.polynomial) &&
    canCut r.polynomial (select rs r.bounds) out

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.affine_factor (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    (f : AffineFactor) : 0 ≤ (f.expr tb rs).eval A := by
  cases f with
  | bound i =>
    have he := record_sound (S.domain.area_vars 0).1 hr i
    cases h : (recordAt rs i).lower <;> simp [AffineFactor.expr,Endpoint.Holds,h] at he ⊢ <;> linarith only [he]
  | relation r sg =>
    cases hh : r.index tb sg with
    | none => simp [AffineFactor.expr,hh]
    | some p =>
      simpa only [AffineFactor.expr,hh,Option.elim_some,physicalExpr_eval,eval_v] using S.index_nonnegative ht hh
  | envelope r sg ts =>
    simp only [AffineFactor.expr]
    split_ifs with h
    · rcases he : r.index tb sg with _ | p
      · simp [he]
      · simp only [he,Option.elim_some]
        split_ifs with heq
        · have hp := S.index_nonnegative ht he
          have hEq := samePoly_sound heq A
          rw [physicalExpr_eval] at hEq
          simp only [eval_v] at hEq
          have hle (terms : List EnvelopeTerm) (hvalid : ∀ t ∈ terms, t.check rs = true) :
              (sumExpr (terms.map (fun t => t.raw rs))).eval A ≤
                (sumExpr (terms.map (fun t => t.affine rs))).eval A := by
            simp only [sumExpr_eval,List.map_map,Function.comp_def]
            induction terms with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons,List.sum_cons]
              exact add_le_add (a.sound (S.domain.area_vars 0).1 hr (hvalid a (by simp)))
                (ih (fun z hz => hvalid z (List.mem_cons_of_mem _ hz)))
          exact (hEq ▸ hp).trans (hle ts (List.all_eq_true.mp h))
        · simp
    · simp

theorem Core.affine_cut (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs)
    {r : AffineCut} {out : Endpoint} (hc : r.check tb rs out = true) : out.Holds A := by
  simp only [AffineCut.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have expr_nonneg : 0 ≤ (r.expr tb rs).eval A := by
    simp only [AffineCut.expr,sumExpr_eval,List.map_map,Function.comp_def]
    apply List.sum_nonneg
    intro y hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    simp only [eval_times,eval_k,Rat.cast_intCast]
    exact mul_nonneg (by exact_mod_cast (hc.1.1 f hf).le) (S.affine_factor ht hr f.factor)
  have he := samePoly_sound hc.1.2 A
  rw [he,physicalExpr_eval] at expr_nonneg
  apply canCut_sound S.domain.area_vars ?_ expr_nonneg hc.2
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  exact record_sound (S.domain.area_vars 0).1 hr i

end
end Heilbronn.Ten.OneCorner.LowerCentralBothSides
