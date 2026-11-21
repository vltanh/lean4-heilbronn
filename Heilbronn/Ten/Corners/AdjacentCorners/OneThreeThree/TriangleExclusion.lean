module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleTables.E1
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleTables.E2
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.TriangleTables.E3

/-! The triangular right hull is impossible in the Type II count `(1,3,3)`. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

theorem triangular_exclusion {F : Frame} (T : TriangleRight F) : False := by
  obtain ⟨ec,ne,he,dh,sg,hs⟩ := triangleRoots_complete T
  cases ec
  · exact ne rfl
  · exact (TriangleTables.E1.root dh sg).sound T .one he hs (TriangleTables.E1.checked dh sg)
  · exact (TriangleTables.E2.root dh sg).sound T .two he hs (TriangleTables.E2.checked dh sg)
  · exact (TriangleTables.E3.root dh sg).sound T .three he hs (TriangleTables.E3.checked dh sg)

theorem right_triangle_exclusion {F : Frame} (T : RightTriangle F) : False := by
  obtain ⟨G,hn⟩ := choose_right T
  exact triangular_exclusion hn

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
