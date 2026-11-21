module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.SignReplay
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Intervals
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Endpoint

/-! Replay the actual triangle and pair-affine coordinate bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace IntervalCertificate
open CentralPairThreeCaps (CoordinateBound)
open CentralPairSidePairTop (TopCut pairOutput orderOutput legCheck wingSlot_sound augmented wingHigh)
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralThreeCaps (coordinates_mem_of sameBound sameBound_eq top_upper)
open Pentagon (triangleCost areaTriangleOK hasSign hasSign_sound)

inductive Rule
  | leg (triangle : Bracket) (inside : List ℕ)
  | top (cut : TopCut) (inside : List ℕ)
  | pair (vertical lower : Bool)
  | order (vertical lower : Bool)
  | endpoint (second : Bool)

structure Update where
  rule : Rule
  out : CoordinateBound

def Update.check (u : Update) (tb : List SFact) (b : Box) : Bool :=
  let e := u.out
  match u.rule with
  | .leg t ps => legCheck tb b t ps e
  | .top cut ps => areaTriangleOK tb (3,4,9) false ps && decide (b.lower cut.denom < 1) &&
      sameBound e (cut.output b (triangleCost ps.length))
  | .pair vertical lower => sameBound e (pairOutput b vertical lower)
  | .order vertical lower => sameBound e (orderOutput b vertical lower)
  | .endpoint second =>
    hasSign tb (0,3,if second then 6 else 5) false && sameBound e ⟨2,true,837/1000⟩

def run (tb : List SFact) (b : Box) : List Update → Option Box
  | [] => some b
  | u::us => if u.check tb b then run tb (u.out.result b) us else none

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "z" => coordinates h c d f Y Z P Q R
local notation "V" => physicalPoint z

private theorem Core.leg_cut (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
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
      exact (coordinates_mem_of S.anchors S.square i).1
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

theorem Core.top_triangle (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {ps : List ℕ}
    (hc : areaTriangleOK tb (3,4,9) false ps = true) :
    (triangleCost ps.length : ℝ) ≤ (1-d)*(R.1-f) ∧
      (triangleCost ps.length : ℝ) ≤ (1-f)*(R.2-d) ∧
      (triangleCost ps.length : ℝ) ≤ (1-d)*(1-f) := by
  have hi := S.domain.triangle_checked ht hc
  change (triangleCost ps.length : ℝ) ≤ -sarea (1,d) (f,1) R at hi
  rw [← sarea_swap₂₃ (1,d) (f,1) R] at hi
  exact S.toSideCore.top_costs hi

private theorem Core.top_cut (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : b.Holds z) {cut : TopCut} {ps : List ℕ}
    (tri : areaTriangleOK tb (3,4,9) false ps = true) (pos : b.lower cut.denom < 1) :
    (cut.output b (triangleCost ps.length)).Holds z := by
  obtain ⟨x,y,top⟩ := S.top_triangle ht tri
  have dl : (b.lower 2 : ℝ) ≤ d := (hb 2).1
  have fl : (b.lower 3 : ℝ) ≤ f := (hb 3).1
  have hd := S.anchors.2.1.trans S.anchors.2.2.1.le
  have hf := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  have r : f < R.1 ∧ d < R.2 := TopPair.top_position S.anchors (S.square 4) S.topR
  have p : (b.lower cut.denom : ℝ) < 1 := by exact_mod_cast pos
  have tp : (triangleCost ps.length : ℝ) ≤ (1-f)*(1-d) := by
    simpa only [mul_comm (1-d)] using top
  cases cut
  · simpa [TopCut.output,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates] using
      top_upper hd fl p top
  · simpa [TopCut.output,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates] using
      top_upper hf dl p tp
  · simpa [TopCut.output,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,coordinates] using
      LowerCentralThreeCaps.top_lower fl dl p r.1.le x
  · simpa [TopCut.output,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,coordinates] using
      LowerCentralThreeCaps.top_lower dl fl p r.2.le y

private theorem Core.pair_cut (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z)
    (vertical lower : Bool) : (pairOutput b vertical lower).Holds z := by
  obtain ⟨xl,xh,yl,yh⟩ := S.toSideCore.pair_affine
  have hc := hb 1
  have hd := hb 2
  have hp := hb 8
  have hq := hb 9
  simp only [coordinates] at hc hd hp hq
  cases vertical <;> cases lower <;> norm_num [pairOutput,CoordinateBound.Holds,coordinates]
  all_goals linarith only [xl,xh,yl,yh,hc.1,hc.2,hd.1,hd.2,hp.1,hp.2,hq.1,hq.2]

private theorem Core.order_cut (S : Core h c d f Y Z P Q R) {b : Box} (hb : b.Holds z)
    (vertical lower : Bool) : (orderOutput b vertical lower).Holds z := by
  cases vertical <;> cases lower <;> simp [orderOutput,CoordinateBound.Holds,coordinates]
  · exact S.anchors.2.2.2.2.1.trans (hb 1).2
  · exact (hb 3).1.trans S.anchors.2.2.2.2.1
  · exact S.anchors.2.1.trans (hb 0).2
  · exact (hb 2).1.trans S.anchors.2.1

private theorem Core.endpoint_cut (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {second : Bool}
    (hc : hasSign tb (0,3,if second then 6 else 5) false = true) : (837/1000 : ℝ) ≤ d := by
  cases second
  · have hCD := (SidePairOppositeCentral.lower_extra_signs S.anchors S.lowerY).2.2.1
    have hh := S.toSideCore.endpoint_height hCD (hasSign_sound ht hc)
    linarith only [hh]
  · have hh := (swapFree S.toSideCore).endpoint_height S.centralZ.2.1 (hasSign_sound ht hc)
    linarith only [hh]

theorem Core.update_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b : Box} (hb : b.Holds z) {u : Update}
    (hc : u.check tb b = true) : u.out.Holds z := by
  rcases u with ⟨rule,e⟩
  cases rule with
  | leg t ps => exact S.leg_cut ht hb hc
  | top cut ps =>
    simp only [Update.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [sameBound_eq hc.2]
    exact S.top_cut ht hb hc.1.1 hc.1.2
  | pair vertical lower =>
    have he : e = pairOutput b vertical lower := sameBound_eq hc
    rw [he]
    exact S.pair_cut hb vertical lower
  | order vertical lower =>
    have he : e = orderOutput b vertical lower := sameBound_eq hc
    rw [he]
    exact S.order_cut hb vertical lower
  | endpoint sec =>
    simp only [Update.check,Bool.and_eq_true] at hc
    rw [sameBound_eq hc.2]
    have hh := S.endpoint_cut ht hc.1
    norm_num [CoordinateBound.Holds,coordinates]
    exact hh

theorem Core.run_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b final : Box} {us : List Update}
    (hb : b.Holds z) (hc : run tb b us = some final) : final.Holds z := by
  induction us generalizing b with
  | nil =>
    have he : b = final := Option.some.inj hc
    exact he ▸ hb
  | cons u us ih =>
    by_cases he : u.check tb b = true
    · exact ih (CoordinateBound.result_sound hb (S.update_sound ht hb he)) (by simpa [run,he] using hc)
    · simp [run,he] at hc

end

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
