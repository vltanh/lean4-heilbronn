module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignReplay
public import Heilbronn.Ten.OneCorner.CentralPairSidePairTop.Intervals
public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.Intervals

/-! Replay the actual triangle and pair-affine coordinate bounds. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace IntervalCertificate
open CentralPairThreeCaps (CoordinateBound)
open CentralPairSidePairTop (TopCut legCheck wingSlot_sound augmented wingHigh)
open TwoLowerSideTop (coordinates physicalPoint)
open LowerCentralThreeCaps (coordinates_mem_of sameBound sameBound_eq top_upper)
open Pentagon (triangleCost areaTriangleOK hasSign hasSign_sound)

inductive Rule
  | leg (triangle : Bracket) (inside : List ℕ)
  | top (point : Fin 3) (cut : TopCut) (inside : List ℕ)

structure Update where
  rule : Rule
  out : CoordinateBound

def topOutput (p : Fin 3) (cut : TopCut) (b : Box) (cost : ℚ) : CoordinateBound :=
  match cut with
  | .d => ⟨2,false,1-cost/(1-b.lower 3)⟩
  | .f => ⟨3,false,1-cost/(1-b.lower 2)⟩
  | .x => ⟨8+2*p.val,true,b.lower 3+cost/(1-b.lower 2)⟩
  | .y => ⟨9+2*p.val,true,b.lower 2+cost/(1-b.lower 3)⟩

def Update.check (u : Update) (tb : List SFact) (b : Box) : Bool :=
  match u.rule with
  | .leg t ps => legCheck tb b t ps u.out
  | .top p cut ps => areaTriangleOK tb (3,4,7+p.val) false ps && decide (b.lower cut.denom < 1) &&
      sameBound u.out (topOutput p cut b (triangleCost ps.length))

def run (tb : List SFact) (b : Box) : List Update → Option Box
  | [] => some b
  | u::us => if u.check tb b then run tb (u.out.result b) us else none

def boxConflict (b : Box) : Bool :=
  (List.range 14).any (fun i => decide (b.upper i < b.lower i))

theorem boxConflict_false {b : Box} {x : ℕ → ℝ} (hb : b.Holds x) (hc : boxConflict b = true) : False := by
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp hc
  have g : b.upper i < b.lower i := decide_eq_true_eq.mp h
  exact (not_lt_of_ge ((hb i).1.trans (hb i).2)) (by exact_mod_cast g)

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
    (ht : AllHold (SFact.Holds V) tb) (p : Fin 3) {ps : List ℕ}
    (hc : areaTriangleOK tb (3,4,7+p.val) false ps = true) :
    let T := (![P,Q,R] : Fin 3 → Point) p
    (triangleCost ps.length : ℝ) ≤ (1-d)*(T.1-f) ∧
      (triangleCost ps.length : ℝ) ≤ (1-f)*(T.2-d) ∧
      (triangleCost ps.length : ℝ) ≤ (1-d)*(1-f) := by
  have he : V (7+p.val) = ![P,Q,R] p := by fin_cases p <;> rfl
  have hi := S.domain.triangle_checked ht hc
  change (triangleCost ps.length : ℝ) ≤ -sarea (1,d) (f,1) (V (7+p.val)) at hi
  rw [he] at hi
  exact top_products S.anchors (S.top_square p) hi

private theorem Core.top_cut (S : Core h c d f Y Z P Q R) {tb : List SFact} {b : Box}
    (ht : AllHold (SFact.Holds V) tb) (hb : b.Holds z) {p : Fin 3} {cut : TopCut} {ps : List ℕ}
    (tri : areaTriangleOK tb (3,4,7+p.val) false ps = true) (pos : b.lower cut.denom < 1) :
    (topOutput p cut b (triangleCost ps.length)).Holds z := by
  let T := (![P,Q,R] : Fin 3 → Point) p
  have hx : z (8+2*p.val) = T.1 := by fin_cases p <;> rfl
  have hy : z (9+2*p.val) = T.2 := by fin_cases p <;> rfl
  obtain ⟨hx',hy',top⟩ := S.top_triangle ht p tri
  have dl : (b.lower 2 : ℝ) ≤ d := (hb 2).1
  have fl : (b.lower 3 : ℝ) ≤ f := (hb 3).1
  have hd := S.anchors.2.1.trans S.anchors.2.2.1.le
  have hf := S.anchors.2.2.2.2.1.trans S.anchors.2.2.2.2.2.le
  have r : f < T.1 ∧ d < T.2 := TopPair.top_position S.anchors (S.top_square p) (S.top_mem p)
  have p0 : (b.lower cut.denom : ℝ) < 1 := by exact_mod_cast pos
  have tp : (triangleCost ps.length : ℝ) ≤ (1-f)*(1-d) := by
    simpa only [mul_comm (1-d)] using top
  cases cut
  · simpa [topOutput,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates] using
      top_upper hd fl p0 top
  · simpa [topOutput,CoordinateBound.Holds,Rat.cast_sub,Rat.cast_div,coordinates] using
      top_upper hf dl p0 tp
  · simpa [topOutput,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,hx] using
      LowerCentralThreeCaps.top_lower fl dl p0 r.1.le hx'
  · simpa [topOutput,CoordinateBound.Holds,Rat.cast_add,Rat.cast_div,hy] using
      LowerCentralThreeCaps.top_lower dl fl p0 r.2.le hy'

theorem Core.update_sound (S : Core h c d f Y Z P Q R) {tb : List SFact}
    (ht : AllHold (SFact.Holds V) tb) {b : Box} (hb : b.Holds z) {u : Update}
    (hc : u.check tb b = true) : u.out.Holds z := by
  rcases u with ⟨rule,e⟩
  cases rule with
  | leg t ps => exact S.leg_cut ht hb hc
  | top p cut ps =>
    simp only [Update.check,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [sameBound_eq hc.2]
    exact S.top_cut ht hb hc.1.1 hc.1.2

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

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
