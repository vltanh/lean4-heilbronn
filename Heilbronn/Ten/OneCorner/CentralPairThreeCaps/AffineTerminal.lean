module

public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.ScalarStage
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalPolynomials

/-! Positive combinations of area relations and their affine product envelopes. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cert Expr Cover SignTrace IntervalCertificate
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralSidePair (Endpoint ScalarBox Relation areaVars recordAt select scalarBox scalarBox_sound
  polynomialMaximum polynomialMaximum_sound)

abbrev RecordsHold (x : ℕ → ℝ) (rs : Array Endpoint) :=
  ∀ i (hi : i < rs.size), rs[i].Holds x

theorem record_sound {x : ℕ → ℝ} {rs : Array Endpoint} (hn : 0 ≤ x 0)
    (hr : RecordsHold x rs) (i : ℕ) : (recordAt rs i).Holds x := by
  unfold recordAt
  by_cases h : i < rs.size
  · simpa [Array.getElem?_eq_getElem h] using hr i h
  · simpa [Array.getElem?_eq_none (Nat.le_of_not_gt h),Endpoint.Holds] using hn

structure EnvelopeTerm where
  coefficient : ℚ
  first : ℕ
  second : ℕ

def EnvelopeTerm.raw (e : EnvelopeTerm) (rs : Array Endpoint) : Expr :=
  k e.coefficient * (v (recordAt rs e.first).index * v (recordAt rs e.second).index)

def EnvelopeTerm.affine (e : EnvelopeTerm) (rs : Array Endpoint) : Expr :=
  let a := recordAt rs e.first
  let b := recordAt rs e.second
  k e.coefficient*(k a.value*v b.index+k b.value*v a.index-k (a.value*b.value))

def EnvelopeTerm.check (e : EnvelopeTerm) (rs : Array Endpoint) : Bool :=
  let a := recordAt rs e.first
  let b := recordAt rs e.second
  if a.lower == b.lower then decide (e.coefficient ≤ 0) else decide (0 ≤ e.coefficient)

theorem EnvelopeTerm.sound (e : EnvelopeTerm) {x : ℕ → ℝ} {rs : Array Endpoint}
    (hn : 0 ≤ x 0) (hr : RecordsHold x rs) (hc : e.check rs = true) :
    (e.raw rs).eval x ≤ (e.affine rs).eval x := by
  let a := recordAt rs e.first
  let b := recordAt rs e.second
  have ha := record_sound hn hr e.first
  have hb := record_sound hn hr e.second
  have goal (h : 0 ≤ -(e.coefficient : ℝ)*(x a.index-(a.value : ℝ))*(x b.index-(b.value : ℝ))) :
      (e.raw rs).eval x ≤ (e.affine rs).eval x := by
    simp only [EnvelopeTerm.raw,EnvelopeTerm.affine,eval_times,eval_k,eval_v,eval_plus,eval_minus,Rat.cast_mul]
    dsimp [a,b] at h
    nlinarith only [h]
  apply goal
  cases hA : a.lower <;> cases hB : b.lower
  all_goals
    change a.Holds x at ha
    change b.Holds x at hb
    change (if a.lower == b.lower then decide (e.coefficient ≤ 0) else decide (0 ≤ e.coefficient)) = true at hc
    simp [Endpoint.Holds,hA,hB] at ha hb hc
  · have hm : (e.coefficient : ℝ) ≤ 0 := by exact_mod_cast hc
    nlinarith only [mul_nonneg (neg_nonneg.mpr hm) (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]
  · have hm : 0 ≤ (e.coefficient : ℝ) := by exact_mod_cast hc
    nlinarith only [mul_nonneg hm (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]
  · have hm : 0 ≤ (e.coefficient : ℝ) := by exact_mod_cast hc
    nlinarith only [mul_nonneg hm (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]
  · have hm : (e.coefficient : ℝ) ≤ 0 := by exact_mod_cast hc
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hm) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)

inductive AffineFactor
  | relation (r : Relation) (sg : Bool)
  | envelope (r : Relation) (sg : Bool) (ts : List EnvelopeTerm)

def AffineFactor.expr (f : AffineFactor) (tb : List SFact) (rs : Array Endpoint) : Expr :=
  match f with
  | .relation r sg =>
    if admissible r then (r.index tb sg).elim (k 0) (physicalExpr v) else k 0
  | .envelope r sg ts =>
    if admissible r && ts.all (fun t => t.check rs) then
      (r.index tb sg).elim (k 0) (fun p =>
        if samePoly (sumExpr (ts.map (fun t => t.raw rs))) (physicalExpr v p) then
          sumExpr (ts.map (fun t => t.affine rs)) else k 0)
    else k 0

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)
local notation "A" => areaVars V

theorem Core.affine_factor (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {rs : Array Endpoint} (hr : RecordsHold A rs) (f : AffineFactor) :
    0 ≤ (f.expr tb rs).eval A := by
  cases f with
  | relation r sg =>
    simp only [AffineFactor.expr]
    split_ifs with h
    · rcases he : r.index tb sg with _ | p
      · simp [he]
      · simp only [he,Option.elim_some,physicalExpr_eval,eval_v]
        exact S.index_nonnegative ht he h
    · simp
  | envelope r sg ts =>
    simp only [AffineFactor.expr]
    split_ifs with h
    · simp only [Bool.and_eq_true,List.all_eq_true] at h
      rcases he : r.index tb sg with _ | p
      · simp [he]
      · simp only [he,Option.elim_some]
        split_ifs with heq
        · have hp := S.index_nonnegative ht he h.1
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
          exact (hEq ▸ hp).trans (hle ts h.2)
        · simp
    · simp

end

structure AffineTerminal where
  factors : List AffineFactor
  weights : List ℤ
  sum : Polynomial
  box : List ℕ

def AffineTerminal.check (t : AffineTerminal) (tb : List SFact) (rs : Array Endpoint) : Bool :=
  let fs := t.factors.map (fun f => f.expr tb rs)
  let weights := t.weights.zipIdx.map (fun (w,i) => (w,[i]))
  let b := scalarBox (select rs t.box)
  linearizedNonneg fs weights (physicalExpr v t.sum) &&
    t.sum.support.all (fun i => decide (0 ≤ b.1 i)) &&
    decide (polynomialMaximum t.sum b < 0)

theorem Core.affine_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f Y Z P Q R))) tb)
    {rs : Array Endpoint} (hr : RecordsHold (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))) rs)
    {t : AffineTerminal} (hc : t.check tb rs = true) : False := by
  let x := areaVars (physicalPoint (coordinates h c d f Y Z P Q R))
  simp only [AffineTerminal.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have he := linearizedNonneg_sound hc.1.1 x (fun e he => by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
    exact S.affine_factor ht hr f)
  rw [physicalExpr_eval] at he
  simp only [eval_v] at he
  have hb := scalarBox_sound (x := x) S.domain.area_vars (facts := select rs t.box) (fun e he => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact record_sound (S.domain.area_vars 0).1 hr i)
  have hu := polynomialMaximum_sound hb hc.1.2
  exact (not_lt_of_ge (he.trans hu)) (by exact_mod_cast hc.2)

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps

namespace Heilbronn.Ten.OneCorner.CentralPairThreeCaps

open Cover SignTrace
open LowerCentralSidePair (Endpoint ScalarEnd areaVars recordAt)
open TwoLowerSideTop (coordinates physicalPoint)

theorem Core.interval_false {h c d f : ℝ} {Y Z P Q R : Point} (S : Core h c d f Y Z P Q R)
    {rs : Array Endpoint} (hr : RecordsHold (areaVars (physicalPoint (coordinates h c d f Y Z P Q R))) rs)
    {i j : ℕ} (hc : (ScalarEnd.interval i j).check [] rs = true) : False := by
  simp only [ScalarEnd.check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at hc
  have h₁ := record_sound (S.domain.area_vars 0).1 hr i
  have h₂ := record_sound (S.domain.area_vars 0).1 hr j
  simp only [Endpoint.Holds,hc.1.1.2,hc.1.2,Bool.false_eq_true,ite_false,ite_true] at h₁ h₂
  rw [hc.1.1.1] at h₁
  exact (not_lt_of_ge (h₁.trans h₂)) (by exact_mod_cast hc.2)

end Heilbronn.Ten.OneCorner.CentralPairThreeCaps
