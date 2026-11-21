module

public import Heilbronn.Ten.OneCorner.Pentagon.ElementaryRules
import Heilbronn.Ten.OneCorner.SidePairOppositeCentral.InitialGeometry

/-! The four isolated-vertex orientations force the two upper points into an ear. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open SidePairOppositeCentral (anchorSigns)

private theorem isolated {A B C P Q : Point}
    (hBC : 0 < sarea B C P) (hAB : 0 < sarea A B Q)
    (hA : sarea A P Q < 0) (hB : 0 < sarea B P Q) (hC : sarea C P Q < 0) :
    P ∈ convexHull ℝ ({A,B,C} : Set Point) ∧ Q ∈ convexHull ℝ ({A,B,C} : Set Point) := by
  apply EightBoundary.cap_contains_of_crossing_edges (A := B) (B := C) (C := A) (D := B)
    (by simp) (by simp) (by simp) (by simp) hBC hAB
  · rwa [sarea_cycle]
  · rwa [sarea_cycle]
  · rwa [sarea_cycle]
  · rwa [sarea_cycle]

private theorem positive_side {A B C I J T : Point}
    (hT : T ∈ convexHull ℝ ({A,B,C} : Set Point))
    (hA : 0 ≤ sarea I J A) (hB : 0 ≤ sarea I J B) (hC : 0 ≤ sarea I J C)
    (hn : sarea I J T ≠ 0) : 0 < sarea I J T := by
  apply lt_of_le_of_ne _ hn.symm
  apply EightBoundary.sarea_nonneg_of_hull hT
  intro W hW
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hW
  rcases hW with rfl | rfl | rfl <;> assumption

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "H" => ((0,h) : Point)
local notation "C" => ((c,0) : Point)
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

private theorem Core.HD_ne (S : Core h c d f X Y Z P Q) : sarea H D P ≠ 0 ∧ sarea H D Q ≠ 0 :=
  ⟨S.nonzero (i := 1) (j := 3) (k := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   S.nonzero (i := 1) (j := 3) (k := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem Core.CF_ne (S : Core h c d f X Y Z P Q) : sarea C F P ≠ 0 ∧ sarea C F Q ≠ 0 :=
  ⟨S.nonzero (i := 2) (j := 4) (k := 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   S.nonzero (i := 2) (j := 4) (k := 9) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem Core.ear_c (S : Core h c d f X Y Z P Q)
    (hC : 0 < sarea C P Q) (hD : sarea D P Q < 0) :
    sarea H D P < 0 ∧ sarea H D Q < 0 := by
  obtain ⟨hP,hQ⟩ := isolated S.upper_left.2.1 S.upper_right.1 S.upper_order hC hD
  have hp {T : Point} (ht : T ∈ convexHull ℝ ({H,C,D} : Set Point)) (hn : sarea H D T ≠ 0) :
      sarea H D T < 0 := by
    have hh := positive_side (I := D) (J := H) ht (by rw [sarea_self₂₃])
      (by rw [sarea_cycle C D H,sarea_cycle H C D]; exact (anchorSigns S.anchors).hcd.le)
      (by rw [sarea_self₁₃]) (by rwa [sarea_swap₁₂,neg_ne_zero])
    rwa [sarea_swap₁₂,neg_pos] at hh
  exact ⟨hp hP S.HD_ne.1,hp hQ S.HD_ne.2⟩

theorem Core.ear_d (S : Core h c d f X Y Z P Q)
    (hC : sarea C P Q < 0) (hD : 0 < sarea D P Q) (hF : sarea F P Q < 0) :
    sarea C F P < 0 ∧ sarea C F Q < 0 := by
  obtain ⟨hP,hQ⟩ := isolated S.upper_left.2.2.1 S.upper_right.2.1 hC hD hF
  have hp {T : Point} (ht : T ∈ convexHull ℝ ({C,D,F} : Set Point)) (hn : sarea C F T ≠ 0) :
      sarea C F T < 0 := by
    have hh := positive_side (I := F) (J := C) ht (by rw [sarea_self₂₃])
      (by rw [sarea_cycle D F C,sarea_cycle C D F]; exact (anchorSigns S.anchors).cdf.le)
      (by rw [sarea_self₁₃]) (by rwa [sarea_swap₁₂,neg_ne_zero])
    rwa [sarea_swap₁₂,neg_pos] at hh
  exact ⟨hp hP S.CF_ne.1,hp hQ S.CF_ne.2⟩

theorem Core.ear_f (S : Core h c d f X Y Z P Q)
    (hD : sarea D P Q < 0) (hF : 0 < sarea F P Q) :
    0 < sarea H D P ∧ 0 < sarea H D Q := by
  obtain ⟨hP,hQ⟩ := isolated S.upper_left.2.2.2 S.upper_right.2.2.1 hD hF S.upper_order
  have hp {T : Point} (ht : T ∈ convexHull ℝ ({D,F,H} : Set Point)) (hn : sarea H D T ≠ 0) :
      0 < sarea H D T := positive_side ht (by rw [sarea_self₂₃])
    (anchorSigns S.anchors).hdf.le (by rw [sarea_self₁₃]) hn
  exact ⟨hp hP S.HD_ne.1,hp hQ S.HD_ne.2⟩

theorem Core.ear_h (S : Core h c d f X Y Z P Q)
    (hC : 0 < sarea C P Q) (hF : 0 < sarea F P Q) :
    0 < sarea C F P ∧ 0 < sarea C F Q := by
  obtain ⟨hQ,hP⟩ := isolated S.upper_right.1 S.upper_left.2.2.2
    (show sarea F Q P < 0 by rw [sarea_swap₂₃]; exact neg_neg_of_pos hF)
    (show 0 < sarea H Q P by rw [sarea_swap₂₃]; exact neg_pos.mpr S.upper_order)
    (show sarea C Q P < 0 by rw [sarea_swap₂₃]; exact neg_neg_of_pos hC)
  have hp {T : Point} (ht : T ∈ convexHull ℝ ({F,H,C} : Set Point)) (hn : sarea C F T ≠ 0) :
      0 < sarea C F T := positive_side ht (by rw [sarea_self₂₃])
    (by rw [sarea_cycle H C F]; exact (anchorSigns S.anchors).hcf.le) (by rw [sarea_self₁₃]) hn
  exact ⟨hp hP S.CF_ne.1,hp hQ S.CF_ne.2⟩

end
end Heilbronn.Ten.OneCorner.Pentagon
