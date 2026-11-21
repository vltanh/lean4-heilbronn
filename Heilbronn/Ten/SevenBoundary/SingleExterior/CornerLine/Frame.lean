module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Tables
public import Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine.Placement

/-! The common signs in the AB/EF line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine

open SameUpperCap (capHull)
open Cover SignTrace
open EightBoundary (lineWord)

def lineSigns : List SFact :=
  (List.finRange 8).map fun i => orient i.val 8 9 (decide (i=0 ∨ 5 ≤ i.val))

def initialSigns : List SFact := TopThreeFive.hullSigns ++ lineSigns ++ extraSigns

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint u)
local notation "V" => (capHull a h b c d e f G)

theorem line_hold (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) :
    AllHold (SFact.Holds W) lineSigns := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  refine Bracket.fact_intro (i.val,8,9) (decide (i=0 ∨ 5 ≤ i.val)) ?_
  change OrientHolds (decide (i=0 ∨ 5 ≤ i.val)) (sarea (W i.val) O P)
  rw [TopThreeFive.realPoint_hull,← sarea_cycle (V i) O P]
  by_cases h : i=0 ∨ 5 ≤ i.val
  · simp only [h,decide_true,OrientHolds]
    exact CornerLine.line_positive S hw h
  · simp only [h,decide_false,OrientHolds]
    have hn : 1 ≤ i.val ∧ i.val ≤ 4 := by
      push Not at h
      constructor
      · exact Nat.pos_of_ne_zero (fun he => h.1 (Fin.ext he))
      · omega
    exact CornerLine.line_negative S hw hn

theorem extra_hold (S : Setting a h b c d e f G O P) (F : CornerLine.Placement a h b e f G O P) : AllHold (SFact.Holds W) extraSigns := by
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  intro x hx
  simp only [extraSigns,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bracket.fact_intro (0,1,8) true (hO 0)
  · exact Bracket.fact_intro (0,1,9) true (hP 0)
  · exact Bracket.fact_intro (1,2,8) true (hO 1)
  · exact Bracket.fact_intro (1,2,9) true (hP 1)
  · exact Bracket.fact_intro (2,3,8) true (hO 2)
  · exact Bracket.fact_intro (2,3,9) true (hP 2)
  · exact Bracket.fact_intro (3,4,8) true (hO 3)
  · exact Bracket.fact_intro (3,4,9) true (hP 3)
  · exact Bracket.fact_intro (4,5,8) true (hO 4)
  · exact Bracket.fact_intro (4,5,9) true (hP 4)
  · exact Bracket.fact_intro (5,6,8) true (hO 5)
  · exact Bracket.fact_intro (5,6,9) true (hP 5)
  · exact Bracket.fact_intro (6,7,8) true (hO 6)
  · exact Bracket.fact_intro (6,7,9) true (hP 6)
  · exact Bracket.fact_intro (7,0,8) true (hO 7)
  · exact Bracket.fact_intro (7,0,9) true (hP 7)
  · exact Bracket.fact_intro (1,4,8) true F.O_abe.2.1
  · exact Bracket.fact_intro (4,0,8) true F.O_abe.2.2
  · exact Bracket.fact_intro (1,5,8) true F.O_abf.2.1
  · exact Bracket.fact_intro (5,0,8) true F.O_abf.2.2
  · exact Bracket.fact_intro (0,4,9) true F.P_aef.1
  · exact Bracket.fact_intro (5,0,9) true F.P_aef.2.2
  · exact Bracket.fact_intro (1,4,9) true F.P_bef.1
  · exact Bracket.fact_intro (5,1,9) true F.P_bef.2.2
  · exact Bracket.fact_intro (5,7,8) true S.O_in.2.2.2.2.2.1
  · exact Bracket.fact_intro (5,7,9) true S.P_in.2.2.2.2.2.1

theorem base_sound (S : Setting a h b c d e f G O P) (F : CornerLine.Placement a h b e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 5 3 i) : AllHold (SFact.Holds W) initialSigns :=
  (TopThreeFive.base_hull S).append ((line_hold S hw).append (extra_hold S F))

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.CornerLine
