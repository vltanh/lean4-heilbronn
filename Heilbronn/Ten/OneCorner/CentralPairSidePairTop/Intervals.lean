module

public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.UpperCaps
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Endpoint

/-! The manuscript's ordered interval refinements, with their geometric premises. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.CentralPairSidePairTop

open Cover SignTrace IntervalCertificate
open Pentagon (σ triangleCost areaTriangleOK hasSign hasSign_sound)
open TwoLowerSideTop (physicalPoint coordinates)
open CentralPairThreeCaps (CoordinateBound)

inductive TopCut
  | d | f | x | y

inductive Reason
  | leg (triangle : Bracket) (inside : List ℕ)
  | top (cut : TopCut) (inside : List ℕ)
  | pair (vertical : Bool) (lower : Bool)
  | order (vertical : Bool) (lower : Bool)
  | endpoint

structure IntervalStep where
  reason : Reason
  out : CoordinateBound

def wingSlots : List (Bracket × Bool × ℕ × ℕ) := [
  ((0,1,3),false,0,14),((0,2,4),true,1,14),((0,1,4),false,0,3),((0,2,3),true,1,2),
  ((0,1,5),false,0,4),((0,2,5),true,1,5),
  ((0,1,6),false,0,6),((0,2,6),true,1,7),
  ((0,1,7),false,0,8),((0,2,7),true,1,9),
  ((0,1,8),false,0,10),((0,2,8),true,1,11),
  ((0,1,9),false,0,12),((0,2,9),true,1,13)]

theorem wingSlot_first {t : Bracket} {sg : Bool} {i j : ℕ}
    (hm : (t,sg,i,j) ∈ wingSlots) : i = 0 ∨ i = 1 := by
  have h := List.mem_map_of_mem (f := fun (x : Bracket × Bool × ℕ × ℕ) => x.2.2.1) hm
  simp [wingSlots] at h
  tauto

def wingHigh (b : Box) (i : ℕ) : ℚ := if i = 14 then 1 else b.upper i

def legCheck (tb : List SFact) (b : Box) (t : Bracket) (ps : List ℕ) (w : CoordinateBound) : Bool :=
  w.lower && decide (w.axis < 14) &&
  wingSlots.any fun (u,sg,i,j) => t == u && areaTriangleOK tb t sg ps &&
    ((w.axis == i && decide (0 < wingHigh b j ∧ w.bound ≤ triangleCost ps.length / wingHigh b j)) ||
     (w.axis == j && decide (0 < wingHigh b i ∧ w.bound ≤ triangleCost ps.length / wingHigh b i)))

def TopCut.output (b : Box) (cost : ℚ) : TopCut → CoordinateBound
  | .d => ⟨2,false,1-cost/(1-b.lower 3)⟩
  | .f => ⟨3,false,1-cost/(1-b.lower 2)⟩
  | .x => ⟨12,true,b.lower 3+cost/(1-b.lower 2)⟩
  | .y => ⟨13,true,b.lower 2+cost/(1-b.lower 3)⟩

def TopCut.denom : TopCut → ℕ
  | .d | .y => 3
  | .f | .x => 2

def pairOutput (b : Box) (vertical lower : Bool) : CoordinateBound :=
  match vertical,lower with
  | false,true => ⟨10,true,(5*b.lower 1+2+2*b.lower 8)/9⟩
  | false,false => ⟨10,false,(2*b.upper 1+2*b.upper 8+5)/9⟩
  | true,true => ⟨11,true,2*(b.lower 2+b.lower 9)/9⟩
  | true,false => ⟨11,false,(5*b.upper 2+2*b.upper 9)/9⟩

def orderOutput (b : Box) (vertical lower : Bool) : CoordinateBound :=
  match vertical,lower with
  | false,true => ⟨1,true,b.lower 3⟩
  | false,false => ⟨3,false,b.upper 1⟩
  | true,true => ⟨0,true,b.lower 2⟩
  | true,false => ⟨2,false,b.upper 0⟩

def IntervalStep.check (tb : List SFact) (b : Box) (u : IntervalStep) : Bool :=
  match u.reason with
  | .leg t ps => legCheck tb b t ps u.out
  | .top cut ps => areaTriangleOK tb (3,4,9) false ps && decide (b.lower cut.denom < 1) &&
      (cut.output b (triangleCost ps.length)).weaken u.out
  | .pair vertical lower => (pairOutput b vertical lower).weaken u.out
  | .order vertical lower => (orderOutput b vertical lower).weaken u.out
  | .endpoint => hasSign tb (0,3,5) false && (⟨2,true,837/1000⟩ : CoordinateBound).weaken u.out

def replayIntervals (tb : List SFact) (b : Box) : List IntervalStep → Option Box
  | [] => some b
  | u::us => if u.check tb b then replayIntervals tb (u.out.result b) us else none

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

def augmented (x : ℕ → ℝ) (i : ℕ) : ℝ := if i = 14 then 1 else x i

theorem wingSlot_sound {t : Bracket} {sg : Bool} {i j : ℕ}
    (ht : (t,sg,i,j) ∈ wingSlots) : sgArea sg (t.eval V) = augmented z i * augmented z j := by
  simp only [wingSlots,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
    cases e <;> simp [sgArea,Bracket.eval,sarea,physicalPoint,coordinates,augmented]

theorem Core.leg_cut (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : b.Holds z) {t : Bracket} {ps : List ℕ} {w : CoordinateBound}
    (hc : legCheck tb b t ps w = true) : w.Holds z := by
  simp only [legCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨⟨lower,index⟩,⟨⟨u,sg,i,j⟩,slot,yes⟩⟩ := hc
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨rfl,tri⟩,yes⟩ := yes
  have prod := S.domain.triangle_checked ht tri
  rw [wingSlot_sound slot] at prod
  have coords (i : ℕ) : 0 ≤ augmented z i ∧ augmented z i ≤ (wingHigh b i : ℝ) := by
    by_cases he : i = 14
    · simp [he,augmented,wingHigh]
    · simp only [he,ite_false,augmented,wingHigh]
      refine ⟨?_,(hb i).2⟩
      have q := S.base_box i
      exact (by exact_mod_cast base_lower_nonneg i : (0 : ℝ) ≤ (baseBox.lower i : ℝ)).trans q.1
  have finish {i j : ℕ} (hi : w.axis = i) (pos : 0 < wingHigh b j)
      (bound : w.bound ≤ triangleCost ps.length/wingHigh b j)
      (hp : (triangleCost ps.length : ℝ) ≤ augmented z i * augmented z j) : w.Holds z := by
    have pos' : (0 : ℝ) < (wingHigh b j : ℝ) := by exact_mod_cast pos
    have cast : (w.bound : ℝ) ≤ (triangleCost ps.length : ℝ)/(wingHigh b j : ℝ) := by exact_mod_cast bound
    have out := cast.trans ((div_le_iff₀ pos').2
      (hp.trans (mul_le_mul_of_nonneg_left (coords j).2 (coords i).1)))
    rw [← hi,augmented,ite_eq_right (by omega : w.axis ≠ 14)] at out
    simpa [CoordinateBound.Holds,lower] using out
  rcases yes with ⟨hi,hp,hq⟩ | ⟨hi,hp,hq⟩
  · exact finish hi hp hq prod
  · exact finish hi hp hq (by simpa only [mul_comm] using prod)

private theorem top_upper {cost a a₀ b : ℝ} (ha : a₀ ≤ a) (ho : a₀ < 1) (hb : b ≤ 1)
    (he : cost ≤ (1-a)*(1-b)) : b ≤ 1-cost/(1-a₀) := by
  rw [le_sub_comm,div_le_iff₀ (sub_pos.mpr ho)]
  have p := mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (sub_nonneg.mpr hb)
  linarith only [p,he]

private theorem top_lower {cost a a₀ b b₀ x : ℝ} (ha : a₀ ≤ a) (ho : a₀ < 1) (hb : b₀ ≤ b) (hx : b ≤ x)
    (he : cost ≤ (1-a)*(x-b)) : b₀+cost/(1-a₀) ≤ x := by
  rw [← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr ho)]
  have p := mul_le_mul_of_nonneg_right (sub_le_sub_left ha 1) (sub_nonneg.mpr hx)
  have q := mul_le_mul_of_nonneg_left (sub_le_sub_left hb x) (sub_nonneg.mpr ho.le)
  linarith only [p,q,he]

theorem Core.top_cut (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : b.Holds z) {cut : TopCut} {ps : List ℕ}
    (tri : areaTriangleOK tb (3,4,9) false ps = true) (positive : b.lower cut.denom < 1) :
    (cut.output b (triangleCost ps.length)).Holds z := by
  have floor := S.domain.triangle_checked ht tri
  change (triangleCost ps.length : ℝ) ≤ -sarea (1,d) (f,1) R at floor
  rw [← sarea_swap₂₃ (1,d) (f,1) R] at floor
  obtain ⟨x,y,top⟩ := S.top_costs floor
  have d₀ : (b.lower 2 : ℝ) ≤ d := (hb 2).1
  have f₀ : (b.lower 3 : ℝ) ≤ f := (hb 3).1
  have d₁ := (S.anchors.2.1.trans_lt S.anchors.2.2.1).le
  have f₁ := (S.anchors.2.2.2.2.1.trans_lt S.anchors.2.2.2.2.2).le
  have r : f < R.1 ∧ d < R.2 := TopPair.top_position S.anchors (S.square 4) S.topR
  have p : (b.lower cut.denom : ℝ) < 1 := by exact_mod_cast positive
  cases cut
  · simp [TopCut.output,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates]
    exact top_upper f₀ p d₁ (by simpa only [mul_comm (1-d) (1-f)] using top)
  · simp [TopCut.output,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates]
    exact top_upper d₀ p f₁ top
  · simp [TopCut.output,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,coordinates]
    exact top_lower d₀ p f₀ r.1.le x
  · simp [TopCut.output,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,coordinates]
    exact top_lower f₀ p d₀ r.2.le y

theorem Core.pair_cut (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z)
    (vertical lower : Bool) : (pairOutput b vertical lower).Holds z := by
  obtain ⟨xl,xh,yl,yh⟩ := S.pair_affine
  have c := hb 1
  have d := hb 2
  have p := hb 8
  have q := hb 9
  simp only [coordinates] at c d p q
  cases vertical <;> cases lower <;> norm_num [pairOutput,CoordinateBound.Holds,coordinates]
  all_goals linarith only [xl,xh,yl,yh,c.1,c.2,d.1,d.2,p.1,p.2,q.1,q.2]

theorem Core.order_cut (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z)
    (vertical lower : Bool) : (orderOutput b vertical lower).Holds z := by
  cases vertical <;> cases lower <;> simp [orderOutput,CoordinateBound.Holds,coordinates]
  · exact S.anchors.2.2.2.2.1.trans (hb 1).2
  · exact (hb 3).1.trans S.anchors.2.2.2.2.1
  · exact S.anchors.2.1.trans (hb 0).2
  · exact (hb 2).1.trans S.anchors.2.1

theorem Core.interval_step (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : b.Holds z) {u : IntervalStep}
    (hc : u.check tb b = true) : u.out.Holds z := by
  rcases u with ⟨reason,w⟩
  cases reason with
  | leg t ps => exact S.leg_cut ht hb hc
  | top cut ps =>
    simp only [IntervalStep.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact CoordinateBound.weaken_sound (S.top_cut ht hb hc.1.1 hc.1.2) hc.2
  | pair x l => exact CoordinateBound.weaken_sound (S.pair_cut hb x l) hc
  | order x l => exact CoordinateBound.weaken_sound (S.order_cut hb x l) hc
  | endpoint =>
    simp only [IntervalStep.check,Bool.and_eq_true] at hc
    have e := S.endpoint_height (hasSign_sound ht hc.1)
    have h : (⟨2,true,837/1000⟩ : CoordinateBound).Holds z := by
      norm_num [CoordinateBound.Holds,coordinates]
      linarith only [e]
    exact CoordinateBound.weaken_sound h hc.2

theorem Core.replay_intervals (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b out : Box}
    (hb : b.Holds z) {us : List IntervalStep} (hc : replayIntervals tb b us = some out) : out.Holds z := by
  induction us generalizing b with
  | nil => exact (Option.some.inj hc) ▸ hb
  | cons u us ih =>
    simp only [replayIntervals] at hc
    split_ifs at hc with chk
    exact ih (CoordinateBound.result_sound hb (S.interval_step ht hb chk)) hc

end

def outwardCheck (inner outer : Box) : Bool :=
  decide (inner.length = 14 ∧ outer.length = 14) &&
    (List.range 14).all fun i => decide (outer.lower i ≤ inner.lower i ∧ inner.upper i ≤ outer.upper i)

theorem outward_sound {inner outer : Box} {x : ℕ → ℝ} (hb : inner.Holds x)
    (hc : outwardCheck inner outer = true) : outer.Holds x := by
  simp only [outwardCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  intro i
  by_cases hi : i < 14
  · obtain ⟨l,u⟩ := hc.2 i (List.mem_range.mpr hi)
    exact ⟨(by exact_mod_cast l : (outer.lower i : ℝ) ≤ (inner.lower i : ℝ)).trans (hb i).1,
      (hb i).2.trans (by exact_mod_cast u)⟩
  · have ix : inner.length ≤ i := by rw [hc.1.1]; omega
    have ox : outer.length ≤ i := by rw [hc.1.2]; omega
    simpa [Box.lower,Box.upper,List.getD_eq_getElem?_getD,List.getElem?_eq_none ix,List.getElem?_eq_none ox]
      using hb i

end Heilbronn.Ten.OneCorner.CentralPairSidePairTop
