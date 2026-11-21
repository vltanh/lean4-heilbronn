module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.Mixed
public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Signs

/-! The signed determinant data for the AB/RE crossing. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE

open EightBoundary Cover SignTrace
open Nine.SixBoundaryTwoSideUpper (octagonXY)
open TwoLowerSide (vertices)

set_option maxHeartbeats 0
set_option maxRecDepth 8192

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "V" => octagonXY a h b c e f (X 2) (X 3)
local notation "W" => vertices a h b c e f X

def base : List SFact :=
  [Bracket.fact (0,2,3) true,
    Bracket.fact (0,2,8) true,
    Bracket.fact (0,2,4) true,
    Bracket.fact (0,2,5) true,
    Bracket.fact (0,2,9) true,
    Bracket.fact (0,2,1) true,
    Bracket.fact (0,3,8) true,
    Bracket.fact (0,3,4) true,
    Bracket.fact (0,3,5) true,
    Bracket.fact (0,3,9) true,
    Bracket.fact (0,3,1) true,
    Bracket.fact (0,4,8) false,
    Bracket.fact (0,5,8) false,
    Bracket.fact (0,8,9) true,
    Bracket.fact (0,1,8) false,
    Bracket.fact (0,4,5) true,
    Bracket.fact (0,4,9) true,
    Bracket.fact (0,4,1) true,
    Bracket.fact (0,5,9) true,
    Bracket.fact (0,5,1) true,
    Bracket.fact (0,1,9) false,
    Bracket.fact (2,3,8) true,
    Bracket.fact (2,3,4) true,
    Bracket.fact (2,3,5) true,
    Bracket.fact (2,3,9) true,
    Bracket.fact (2,3,1) true,
    Bracket.fact (2,4,8) false,
    Bracket.fact (2,5,8) false,
    Bracket.fact (2,8,9) true,
    Bracket.fact (2,1,8) false,
    Bracket.fact (2,4,5) true,
    Bracket.fact (2,4,9) true,
    Bracket.fact (2,4,1) true,
    Bracket.fact (2,5,9) true,
    Bracket.fact (2,5,1) true,
    Bracket.fact (2,1,9) false,
    Bracket.fact (3,4,8) false,
    Bracket.fact (3,5,8) false,
    Bracket.fact (3,8,9) true,
    Bracket.fact (3,1,8) false,
    Bracket.fact (3,4,5) true,
    Bracket.fact (3,4,9) true,
    Bracket.fact (3,4,1) true,
    Bracket.fact (3,5,9) true,
    Bracket.fact (3,5,1) true,
    Bracket.fact (3,1,9) false,
    Bracket.fact (4,5,8) true,
    Bracket.fact (4,8,9) false,
    Bracket.fact (4,1,8) true,
    Bracket.fact (5,8,9) false,
    Bracket.fact (5,1,8) true,
    Bracket.fact (1,8,9) true,
    Bracket.fact (4,5,9) true,
    Bracket.fact (4,5,1) true,
    Bracket.fact (4,1,9) false,
    Bracket.fact (5,1,9) false,
    Bracket.fact (0,2,6) true,
    Bracket.fact (2,3,6) true,
    Bracket.fact (3,6,8) false,
    Bracket.fact (4,6,8) true,
    Bracket.fact (4,5,6) true,
    Bracket.fact (5,6,9) false,
    Bracket.fact (1,6,9) true,
    Bracket.fact (0,1,6) false,
    Bracket.fact (3,1,6) true,
    Bracket.fact (2,6,8) false,
    Bracket.fact (0,4,6) false,
    Bracket.fact (0,2,7) true,
    Bracket.fact (2,3,7) true,
    Bracket.fact (3,7,8) false,
    Bracket.fact (4,7,8) true,
    Bracket.fact (4,5,7) true,
    Bracket.fact (5,7,9) false,
    Bracket.fact (1,7,9) true,
    Bracket.fact (0,1,7) false,
    Bracket.fact (3,1,7) false,
    Bracket.fact (3,4,7) true,
    Bracket.fact (5,1,7) true,
    Bracket.fact (2,7,8) false,
    Bracket.fact (0,4,7) false,
    Bracket.fact (4,1,7) true,
    Bracket.fact (5,1,6) true,
    Bracket.fact (3,4,6) true,
    Bracket.fact (0,6,7) true,
    Bracket.fact (2,6,7) false,
    Bracket.fact (3,6,7) false,
    Bracket.fact (6,7,8) false,
    Bracket.fact (4,6,7) true,
    Bracket.fact (5,6,7) true,
    Bracket.fact (6,7,9) true,
    Bracket.fact (1,6,7) true]

theorem base_holds (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 3) : AllHold (SFact.Holds W) base := by
  have h0 := p.lower_in_radial_octagon
  have h1 := p.upper_in_radial_octagon
  obtain ⟨hc0,hc1⟩ := hc.in_hull h0 h1 (T := {V 0, V 1, V 3, V 4}) (by simp) (by simp) (by simp) (by simp)
  have hBRP : 0 < sarea (V 1) (V 3) (X 0) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 1) (j := 3) (by decide) 0).symm
    apply sarea_nonneg_of_hull hc0
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (show 0 < sarea (V 1) (V 3) (V 0) from p.cyclic_area_pos 1 (j := 2) (k := 7) (by decide) (by decide)).le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact (show 0 < sarea (V 1) (V 3) (V 4) from p.cyclic_area_pos 1 (j := 2) (k := 3) (by decide) (by decide)).le
  have hEAP : 0 < sarea (V 4) (V 0) (X 0) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 4) (j := 0) (by decide) 0).symm
    apply sarea_nonneg_of_hull hc0
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [sarea_self₂₃]
    · exact (show 0 < sarea (V 4) (V 0) (V 1) from p.cyclic_area_pos 4 (j := 4) (k := 5) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 4) (V 0) (V 3) from p.cyclic_area_pos 4 (j := 4) (k := 7) (by decide) (by decide)).le
    · rw [sarea_self₁₃]
  have hBRQ : 0 < sarea (V 1) (V 3) (X 1) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 1) (j := 3) (by decide) 1).symm
    apply sarea_nonneg_of_hull hc1
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (show 0 < sarea (V 1) (V 3) (V 0) from p.cyclic_area_pos 1 (j := 2) (k := 7) (by decide) (by decide)).le
    · rw [sarea_self₁₃]
    · rw [sarea_self₂₃]
    · exact (show 0 < sarea (V 1) (V 3) (V 4) from p.cyclic_area_pos 1 (j := 2) (k := 3) (by decide) (by decide)).le
  have hEAQ : 0 < sarea (V 4) (V 0) (X 1) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 4) (j := 0) (by decide) 1).symm
    apply sarea_nonneg_of_hull hc1
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [sarea_self₂₃]
    · exact (show 0 < sarea (V 4) (V 0) (V 1) from p.cyclic_area_pos 4 (j := 4) (k := 5) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 4) (V 0) (V 3) from p.cyclic_area_pos 4 (j := 4) (k := 7) (by decide) (by decide)).le
    · rw [sarea_self₁₃]
  have hEHQ : 0 < sarea (V 4) (V 7) (X 1) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 4) (j := 7) (by decide) 1).symm
    apply sarea_nonneg_of_hull hc1
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (show 0 < sarea (V 4) (V 7) (V 0) from p.cyclic_area_pos 4 (j := 3) (k := 4) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 4) (V 7) (V 1) from p.cyclic_area_pos 4 (j := 3) (k := 5) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 4) (V 7) (V 3) from p.cyclic_area_pos 4 (j := 3) (k := 7) (by decide) (by decide)).le
    · rw [sarea_self₁₃]
  have hFHP : 0 < sarea (V 5) (V 7) (X 0) := by
    apply lt_of_le_of_ne _ (p.chord_ne (i := 5) (j := 7) (by decide) 0).symm
    apply sarea_nonneg_of_hull hc0
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (show 0 < sarea (V 5) (V 7) (V 0) from p.cyclic_area_pos 5 (j := 2) (k := 3) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 5) (V 7) (V 1) from p.cyclic_area_pos 5 (j := 2) (k := 4) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 5) (V 7) (V 3) from p.cyclic_area_pos 5 (j := 2) (k := 6) (by decide) (by decide)).le
    · exact (show 0 < sarea (V 5) (V 7) (V 4) from p.cyclic_area_pos 5 (j := 2) (k := 7) (by decide) (by decide)).le
  have hCEP : 0 < sarea (V 2) (V 4) (X 0) := by
    have hs : 0 < sarea (V 2) (V 4) (X 1) := by
      apply lt_of_le_of_ne _ (p.chord_ne (i := 2) (j := 4) (by decide) 1).symm
      apply sarea_nonneg_of_hull p.upper_hull
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (show 0 < sarea (V 2) (V 4) (V 7) from p.cyclic_area_pos 2 (j := 2) (k := 5) (by decide) (by decide)).le
      · rw [sarea_self₁₃]
      · rw [sarea_self₂₃]
      · exact (show 0 < sarea (V 2) (V 4) (V 5) from p.cyclic_area_pos 2 (j := 2) (k := 3) (by decide) (by decide)).le
    exact hc.entry_side h0 (by exact (show 0 < sarea (V 2) (V 4) (V 0) from p.cyclic_area_pos 2 (j := 2) (k := 6) (by decide) (by decide)).le) (by exact (show 0 < sarea (V 2) (V 4) (V 1) from p.cyclic_area_pos 2 (j := 2) (k := 7) (by decide) (by decide)).le) hs
  simp only [AllHold,base,List.forall_mem_cons]
  exact ⟨Bracket.fact_intro (0,2,3) true (p.convex 0 1 2 (by decide) (by decide)),
    Bracket.fact_intro (0,2,8) true (p.convex 0 1 3 (by decide) (by decide)),
    Bracket.fact_intro (0,2,4) true (p.convex 0 1 4 (by decide) (by decide)),
    Bracket.fact_intro (0,2,5) true (p.convex 0 1 5 (by decide) (by decide)),
    Bracket.fact_intro (0,2,9) true (p.convex 0 1 6 (by decide) (by decide)),
    Bracket.fact_intro (0,2,1) true (p.convex 0 1 7 (by decide) (by decide)),
    Bracket.fact_intro (0,3,8) true (p.convex 0 2 3 (by decide) (by decide)),
    Bracket.fact_intro (0,3,4) true (p.convex 0 2 4 (by decide) (by decide)),
    Bracket.fact_intro (0,3,5) true (p.convex 0 2 5 (by decide) (by decide)),
    Bracket.fact_intro (0,3,9) true (p.convex 0 2 6 (by decide) (by decide)),
    Bracket.fact_intro (0,3,1) true (p.convex 0 2 7 (by decide) (by decide)),
    Bracket.fact_intro (0,8,4) true (p.convex 0 3 4 (by decide) (by decide)),
    Bracket.fact_intro (0,8,5) true (p.convex 0 3 5 (by decide) (by decide)),
    Bracket.fact_intro (0,8,9) true (p.convex 0 3 6 (by decide) (by decide)),
    Bracket.fact_intro (0,8,1) true (p.convex 0 3 7 (by decide) (by decide)),
    Bracket.fact_intro (0,4,5) true (p.convex 0 4 5 (by decide) (by decide)),
    Bracket.fact_intro (0,4,9) true (p.convex 0 4 6 (by decide) (by decide)),
    Bracket.fact_intro (0,4,1) true (p.convex 0 4 7 (by decide) (by decide)),
    Bracket.fact_intro (0,5,9) true (p.convex 0 5 6 (by decide) (by decide)),
    Bracket.fact_intro (0,5,1) true (p.convex 0 5 7 (by decide) (by decide)),
    Bracket.fact_intro (0,9,1) true (p.convex 0 6 7 (by decide) (by decide)),
    Bracket.fact_intro (2,3,8) true (p.convex 1 2 3 (by decide) (by decide)),
    Bracket.fact_intro (2,3,4) true (p.convex 1 2 4 (by decide) (by decide)),
    Bracket.fact_intro (2,3,5) true (p.convex 1 2 5 (by decide) (by decide)),
    Bracket.fact_intro (2,3,9) true (p.convex 1 2 6 (by decide) (by decide)),
    Bracket.fact_intro (2,3,1) true (p.convex 1 2 7 (by decide) (by decide)),
    Bracket.fact_intro (2,8,4) true (p.convex 1 3 4 (by decide) (by decide)),
    Bracket.fact_intro (2,8,5) true (p.convex 1 3 5 (by decide) (by decide)),
    Bracket.fact_intro (2,8,9) true (p.convex 1 3 6 (by decide) (by decide)),
    Bracket.fact_intro (2,8,1) true (p.convex 1 3 7 (by decide) (by decide)),
    Bracket.fact_intro (2,4,5) true (p.convex 1 4 5 (by decide) (by decide)),
    Bracket.fact_intro (2,4,9) true (p.convex 1 4 6 (by decide) (by decide)),
    Bracket.fact_intro (2,4,1) true (p.convex 1 4 7 (by decide) (by decide)),
    Bracket.fact_intro (2,5,9) true (p.convex 1 5 6 (by decide) (by decide)),
    Bracket.fact_intro (2,5,1) true (p.convex 1 5 7 (by decide) (by decide)),
    Bracket.fact_intro (2,9,1) true (p.convex 1 6 7 (by decide) (by decide)),
    Bracket.fact_intro (3,8,4) true (p.convex 2 3 4 (by decide) (by decide)),
    Bracket.fact_intro (3,8,5) true (p.convex 2 3 5 (by decide) (by decide)),
    Bracket.fact_intro (3,8,9) true (p.convex 2 3 6 (by decide) (by decide)),
    Bracket.fact_intro (3,8,1) true (p.convex 2 3 7 (by decide) (by decide)),
    Bracket.fact_intro (3,4,5) true (p.convex 2 4 5 (by decide) (by decide)),
    Bracket.fact_intro (3,4,9) true (p.convex 2 4 6 (by decide) (by decide)),
    Bracket.fact_intro (3,4,1) true (p.convex 2 4 7 (by decide) (by decide)),
    Bracket.fact_intro (3,5,9) true (p.convex 2 5 6 (by decide) (by decide)),
    Bracket.fact_intro (3,5,1) true (p.convex 2 5 7 (by decide) (by decide)),
    Bracket.fact_intro (3,9,1) true (p.convex 2 6 7 (by decide) (by decide)),
    Bracket.fact_intro (8,4,5) true (p.convex 3 4 5 (by decide) (by decide)),
    Bracket.fact_intro (8,4,9) true (p.convex 3 4 6 (by decide) (by decide)),
    Bracket.fact_intro (8,4,1) true (p.convex 3 4 7 (by decide) (by decide)),
    Bracket.fact_intro (8,5,9) true (p.convex 3 5 6 (by decide) (by decide)),
    Bracket.fact_intro (8,5,1) true (p.convex 3 5 7 (by decide) (by decide)),
    Bracket.fact_intro (8,9,1) true (p.convex 3 6 7 (by decide) (by decide)),
    Bracket.fact_intro (4,5,9) true (p.convex 4 5 6 (by decide) (by decide)),
    Bracket.fact_intro (4,5,1) true (p.convex 4 5 7 (by decide) (by decide)),
    Bracket.fact_intro (4,9,1) true (p.convex 4 6 7 (by decide) (by decide)),
    Bracket.fact_intro (5,9,1) true (p.convex 5 6 7 (by decide) (by decide)),
    Bracket.fact_intro (0,2,6) true (p.lowerP.2.1),
    Bracket.fact_intro (2,3,6) true (p.lowerP.2.2.1),
    Bracket.fact_intro (3,8,6) true (h0 2),
    Bracket.fact_intro (8,4,6) true (h0 3),
    Bracket.fact_intro (4,5,6) true (h0 4),
    Bracket.fact_intro (5,9,6) true (h0 5),
    Bracket.fact_intro (9,1,6) true (h0 6),
    Bracket.fact_intro (1,0,6) true (p.lowerP.1),
    Bracket.fact_intro (3,1,6) true (p.lowerP.2.2.2),
    Bracket.fact_intro (2,8,6) true (hBRP),
    Bracket.fact_intro (4,0,6) true (hEAP),
    Bracket.fact_intro (0,2,7) true (h1 0),
    Bracket.fact_intro (2,3,7) true (h1 1),
    Bracket.fact_intro (3,8,7) true (h1 2),
    Bracket.fact_intro (8,4,7) true (h1 3),
    Bracket.fact_intro (4,5,7) true (p.upperQ.2.2.1),
    Bracket.fact_intro (5,9,7) true (h1 5),
    Bracket.fact_intro (9,1,7) true (h1 6),
    Bracket.fact_intro (1,0,7) true (h1 7),
    Bracket.fact_intro (1,3,7) true (p.upperQ.1),
    Bracket.fact_intro (3,4,7) true (p.upperQ.2.1),
    Bracket.fact_intro (5,1,7) true (p.upperQ.2.2.2),
    Bracket.fact_intro (2,8,7) true (hBRQ),
    Bracket.fact_intro (4,0,7) true (hEAQ),
    Bracket.fact_intro (4,1,7) true (hEHQ),
    Bracket.fact_intro (5,1,6) true (hFHP),
    Bracket.fact_intro (3,4,6) true (hCEP),
    Bracket.fact_intro (6,7,0) true (lineWord_true.mp ((hc.signs 0).trans (by decide))),
    Bracket.fact_intro (6,7,2) false ((lineWord_false (p.line_ne 1)).mp ((hc.signs 1).trans (by decide))),
    Bracket.fact_intro (6,7,3) false ((lineWord_false (p.line_ne 2)).mp ((hc.signs 2).trans (by decide))),
    Bracket.fact_intro (6,7,8) false ((lineWord_false (p.line_ne 3)).mp ((hc.signs 3).trans (by decide))),
    Bracket.fact_intro (6,7,4) true (lineWord_true.mp ((hc.signs 4).trans (by decide))),
    Bracket.fact_intro (6,7,5) true (lineWord_true.mp ((hc.signs 5).trans (by decide))),
    Bracket.fact_intro (6,7,9) true (lineWord_true.mp ((hc.signs 6).trans (by decide))),
    Bracket.fact_intro (6,7,1) true (lineWord_true.mp ((hc.signs 7).trans (by decide))),List.forall_mem_nil _⟩

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_RE
