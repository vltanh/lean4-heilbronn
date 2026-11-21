module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleExclusion
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportCuts

/-! Type II with one left point, three central points and three right points. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

/-- Exclusion of the support cells arising from a nontriangular right hull. -/
def SupportExclusion : Prop :=
  ∀ {F : Frame} {S : RightSupport F} (N : Normal S) (cell : Cell), CellPlacement N cell → False

theorem minTriangleArea_lt_of_support (support : SupportExclusion) {P : Fin 10 → Point}
    (hII : IsTypeIIHalf P) (hcount : typeIICounts P = (1,3,3)) :
    minTriangleArea P < 93 / 2000 := by
  by_contra! hmin
  obtain ⟨F⟩ := frame_exists hII hmin hcount
  rcases right_hull F with ⟨_,T⟩ | ⟨_,⟨S⟩⟩
  · exact right_triangle_exclusion T
  · obtain ⟨N⟩ := support_normal S
    obtain ⟨cell,H⟩ := cell_cases N
    exact support N cell H

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
