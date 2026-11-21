module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.AreaFactors

/-! Exact replay of the coordinate bounds printed in the leaf tables. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace IntervalCertificate
open CentralPairThreeCaps (CoordinateBound)
open TwoLowerSideTop (coordinates physicalPoint)
open Pentagon (triangleCost areaTriangleOK)

inductive Rule
  | leg (horizontal : Bool) (label : ℕ) (inside : List ℕ)
  | top (mode : Fin 4)
  | order (pair : Fin 3)
  | endpoint (right : Bool) (u w : ℕ)

def topDenominatorAxis (i : Fin 4) : ℕ := if i = 0 ∨ i = 3 then 3 else 2

def topBound (b : Box) (i : Fin 4) : CoordinateBound :=
  let q := (93/1000 : ℚ)/(1-b.lower (topDenominatorAxis i))
  if i = 0 then ⟨2,false,1-q⟩
  else if i = 1 then ⟨3,false,1-q⟩
  else if i = 2 then ⟨10,true,b.lower 3+q⟩
  else ⟨11,true,b.lower 2+q⟩

def orderIndices : Fin 3 → ℕ × ℕ
  | 0 => (0,2)
  | 1 => (1,3)
  | _ => (0,1)

structure Update where
  rule : Rule
  out : CoordinateBound

def sameBound (a b : CoordinateBound) : Bool :=
  a.axis == b.axis && a.lower == b.lower && a.bound == b.bound

theorem sameBound_eq {a b : CoordinateBound} (hc : sameBound a b = true) : a = b := by
  cases a
  cases b
  simp only [sameBound,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hc
  rfl

def Update.check (u : Update) (tb : List SFact) (b : Box) : Bool :=
  let e := u.out
  match u.rule with
  | .leg hor p ps =>
    let anchor := legAxis hor
    let j := legIndex hor p
    let cost := triangleCost ps.length
    legOK tb hor p ps && e.lower &&
      (if p < 5 then e.axis == anchor && decide (e.bound ≤ cost)
       else if e.axis == anchor then decide (0 < b.upper j ∧ e.bound ≤ cost/(b.upper j))
       else e.axis == j && decide (0 < b.upper anchor ∧ e.bound ≤ cost/(b.upper anchor)))
  | .top i => decide (b.lower (topDenominatorAxis i) < 1) && sameBound e (topBound b i)
  | .order i =>
    let (a,j) := orderIndices i
    sameBound e ⟨a,true,b.lower j⟩
  | .endpoint right j k =>
    endpoint5OK tb right j k && sameBound e ⟨if right then 2 else 3,true,endpointFloor⟩

def run (tb : List SFact) (b : Box) : List Update → Option Box
  | [] => some b
  | u::us => if u.check tb b then run tb (u.out.result b) us else none

def containsBox (out inner : Box) : Bool :=
  decide (out.length = 14 ∧ inner.length = 14) &&
    (List.range 14).all (fun i => decide (out.lower i ≤ inner.lower i ∧ inner.upper i ≤ out.upper i))

theorem containsBox_sound {out inner : Box} {x : ℕ → ℝ} (hc : containsBox out inner = true)
    (hn : inner.Holds x) : out.Holds x := by
  simp only [containsBox,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  intro i
  by_cases hi : i < 14
  · obtain ⟨ha,hb⟩ := hc.2 i hi
    exact ⟨(by exact_mod_cast ha : (out.lower i : ℝ) ≤ inner.lower i).trans (hn i).1,
      (hn i).2.trans (by exact_mod_cast hb)⟩
  · have hni := Nat.le_of_not_gt hi
    have ha := List.getElem?_eq_none (hc.1.1.symm ▸ hni : out.length ≤ i)
    have hb := List.getElem?_eq_none (hc.1.2.symm ▸ hni : inner.length ≤ i)
    simpa only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,ha,hb,Option.getD_none] using hn i

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "x" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint x

theorem Core.physical_box (S : Core h c d f Y Z P Q R) : Box.Holds boundsList x := by
  intro i
  by_cases hi : i < 14
  · have hI : i < boundsList.length := hi
    simpa [bounds,Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hI] using S.base_box i
  · have hI : boundsList.length ≤ i := Nat.le_of_not_gt hi
    have hx : x i = 0 := by
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
        first | omega | rfl
    simp only [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_none hI,Option.getD_none,hx,
      Rat.cast_zero,le_refl,and_self]

private theorem product_lower {q cost a b up : ℝ}
    (hu : 0 < up) (hq : q ≤ cost/up) (hn : 0 ≤ a) (hb : b ≤ up) (hp : cost ≤ a*b) :
    q ≤ a :=
  hq.trans ((div_le_iff₀ hu).2 (hp.trans (mul_le_mul_of_nonneg_left hb hn)))

theorem top_upper {a b lo cost : ℝ} (ha : a ≤ 1) (hl : lo ≤ b) (hp : lo < 1)
    (hm : cost ≤ (1-a)*(1-b)) : a ≤ 1-cost/(1-lo) := by
  have hh := hm.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (sub_nonneg.mpr ha))
  have h := (div_le_iff₀ (sub_pos.mpr hp)).2 hh
  linarith only [h]

theorem top_lower {a b y loA loB cost : ℝ} (ha : loA ≤ a) (hb : loB ≤ b) (hp : loB < 1)
    (hy : a ≤ y) (hm : cost ≤ (1-b)*(y-a)) : loA+cost/(1-loB) ≤ y := by
  have hh := hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hb _) (sub_nonneg.mpr hy))
  have h : cost/(1-loB) ≤ y-a :=
    (div_le_iff₀ (sub_pos.mpr hp)).2 (by simpa only [mul_comm] using hh)
  linarith only [h,ha]

private theorem Core.top_bound (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds x) (i : Fin 4)
    (hi : b.lower (topDenominatorAxis i) < 1) : (topBound b i).Holds x := by
  have hQ := ThreeLowerTwoTop.top_edges S.anchors (S.square 3) S.topQ
  have ht : areaTriangleOK initial (3,4,8) false [] = true := by decide +kernel
  obtain ⟨hX,hY⟩ := S.top_products S.initial_signs ht
  norm_num [triangleCost,Pentagon.σ] at hX hY
  have castLT {q : ℚ} (hq : q < 1) : (q : ℝ) < 1 := by exact_mod_cast hq
  fin_cases i
  all_goals
    norm_num [topBound,topDenominatorAxis,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,Rat.cast_add,
      Fin.ext_iff,coordinates] at hi ⊢
  · exact top_upper (S.coordinates_mem 2).2 (hb 3).1 (castLT hi) S.top_support
  · have h : (93/1000 : ℝ) ≤ (1-f)*(1-d) := by
      rw [mul_comm (1-f)]
      exact S.top_support
    exact top_upper (S.coordinates_mem 3).2 (hb 2).1 (castLT hi) h
  · exact top_lower (hb 3).1 (hb 2).1 (castLT hi) hQ.beyond_f.le hX
  · exact top_lower (hb 2).1 (hb 3).1 (castLT hi) hQ.above_d.le hY

theorem leg_update_sound (dom : LowerCentralSidePair.Domain V) (hmem : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    {tb : List SFact} (ht : AllHold (SFact.Holds V) tb) {b : Box} (hb : b.Holds x)
    {hor : Bool} {j : ℕ} {ps : List ℕ} {e : CoordinateBound}
    (hc : (Update.mk (.leg hor j ps) e).check tb b = true) : e.Holds x := by
  simp only [Update.check,Bool.and_eq_true] at hc
  have hs := leg_cost_of dom ht hc.1.1
  simp only [CoordinateBound.Holds,hc.1.2,ite_true]
  by_cases hj : j < 5
  · simp only [hj,ite_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    simp only [legCoordinate,hj,ite_true,mul_one] at hs
    rw [hc.2.1]
    exact (by exact_mod_cast hc.2.2 : (e.bound : ℝ) ≤ (triangleCost ps.length : ℝ)).trans hs
  simp only [legCoordinate,hj,ite_false] at hs
  by_cases he : e.axis = legAxis hor
  · simp only [hj,he,ite_false,beq_self_eq_true,ite_true,decide_eq_true_eq] at hc
    rw [he]
    exact product_lower (by exact_mod_cast hc.2.1) (by exact_mod_cast hc.2.2)
      (hmem _).1 (hb (legIndex hor j)).2 hs
  · simp only [hj,ite_false,beq_iff_eq,he,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [hc.2.1]
    have h' : (triangleCost ps.length : ℝ) ≤ x (legIndex hor j) * x (legAxis hor) := by
      simpa only [mul_comm] using hs
    exact product_lower (by exact_mod_cast hc.2.2.1) (by exact_mod_cast hc.2.2.2)
      (hmem _).1 (hb (legAxis hor)).2 h'

theorem Core.update_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b : Box} (hb : b.Holds x) {u : Update}
    (hc : u.check tb b = true) : u.out.Holds x := by
  rcases u with ⟨rule,e⟩
  cases rule with
  | leg hor j ps => exact leg_update_sound S.domain S.coordinates_mem ht hb hc
  | top i =>
    simp only [Update.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [sameBound_eq hc.2]
    exact S.top_bound hb i hc.1
  | order i =>
    have he : e = ⟨(orderIndices i).1,true,b.lower (orderIndices i).2⟩ := sameBound_eq hc
    rw [he]
    fin_cases i
    · exact (hb 2).1.trans S.anchors.2.1
    · exact (hb 3).1.trans S.anchors.2.2.2.2.1
    · exact (hb 1).1.trans S.order
  | endpoint r p q =>
    simp only [Update.check,Bool.and_eq_true] at hc
    rw [sameBound_eq hc.2]
    have hh := S.endpoint5 ht hc.1
    cases r <;> exact hh

theorem Core.run_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b final : Box} {us : List Update}
    (hb : b.Holds x) (hc : run tb b us = some final) : final.Holds x := by
  induction us generalizing b with
  | nil =>
    have he : b = final := Option.some.inj hc
    exact he ▸ hb
  | cons u us ih =>
    by_cases he : u.check tb b = true
    · exact ih (CoordinateBound.result_sound hb (S.update_sound ht hb he)) (by simpa [run,he] using hc)
    · simp [run,he] at hc

end

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
