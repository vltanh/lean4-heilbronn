module

public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Tables
public import Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine.Placement

/-! The common signs in the CD/GH line class. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine

open SameUpperCap (capHull)
open Cover SignTrace
open EightBoundary (lineWord)

def lineSigns : List SFact :=
  (List.finRange 8).map fun i => orient i.val 8 9 (decide (3 ≤ i.val ∧ i.val ≤ 6))

def initialSigns : List SFact := TopThreeFive.hullSigns ++ lineSigns ++ extraSigns

section
variable {a h b c d e f : ℝ} {G O P : Point}
local notation "u" => (TopThreeFive.coordinates a h b c d e f G O P)
local notation "W" => (TopThreeFive.realPoint u)
local notation "V" => (capHull a h b c d e f G)

theorem line_hold (S : Setting a h b c d e f G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) :
    AllHold (SFact.Holds W) lineSigns := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  refine Bracket.fact_intro (i.val,8,9) (decide (3 ≤ i.val ∧ i.val ≤ 6)) ?_
  change OrientHolds (decide (3 ≤ i.val ∧ i.val ≤ 6)) (sarea (W i.val) O P)
  rw [TopThreeFive.realPoint_hull,← sarea_cycle (V i) O P]
  by_cases h : 3 ≤ i.val ∧ i.val ≤ 6
  · simp only [h,OrientHolds]
    exact OppositeCornerLine.line_positive hw h
  · simp only [h,decide_false,OrientHolds]
    have hn : i.val < 3 ∨ 6 < i.val := by omega
    exact OppositeCornerLine.line_negative S hw hn

theorem extra_hold (S : Setting a h b c d e f G O P) (F : Placement h c d G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) : AllHold (SFact.Holds W) extraSigns := by
  have hO := S.in_octagon 8 (by decide) S.O_in
  have hP := S.in_octagon 9 (by decide) S.P_in
  intro x hx
  simp only [extraSigns,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Bracket.fact_intro (5,7,8) true S.O_in.2.2.2.2.2.1
  · exact Bracket.fact_intro (5,7,9) true S.P_in.2.2.2.2.2.1
  · exact Bracket.fact_intro (3,6,8) true F.O_inside.2.1
  · exact Bracket.fact_intro (3,6,9) true F.P_inside.2.1
  · exact Bracket.fact_intro (7,2,8) true F.O_inside.2.2.2
  · exact Bracket.fact_intro (7,2,9) true F.P_inside.2.2.2
  · exact Bracket.fact_intro (2,6,8) true F.cgO
  · exact Bracket.fact_intro (2,6,9) false F.cgP
  · exact Bracket.fact_intro (3,7,8) false F.dhO
  · exact Bracket.fact_intro (3,7,9) true F.dhP
  · exact Bracket.fact_intro (5,0,9) true (positive_FA S hw)

theorem base_sound (S : Setting a h b c d e f G O P) (F : Placement h c d G O P)
    (hw : ∀ i, lineWord V O P i = arcWord 3 3 i) : AllHold (SFact.Holds W) initialSigns :=
  (TopThreeFive.base_hull S).append ((line_hold S hw).append (extra_hold S F hw))

end
end Heilbronn.Ten.SevenBoundary.SingleExterior.OppositeCornerLine
