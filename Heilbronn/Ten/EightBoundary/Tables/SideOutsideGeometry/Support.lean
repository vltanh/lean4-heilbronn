module

public import Heilbronn.Ten.EightBoundary.Tables.SideOutside
public import Heilbronn.Ten.EightBoundary.Tables.SideLineGeometry
public import Heilbronn.Ten.EightBoundary.TriangleCaps

/-! # The half-plane rule for the outside side-line rows -/

@[expose] public section

namespace Heilbronn.Ten.EightBoundary.Tables.SideOutside

/-- An actual point in triangle CDE is on the positive side of the chord AB if
the three vertices are in its nonnegative half-plane and ABX is noncollinear. -/
theorem positive_of_triangle {A B C D E X : Point} (hX : InTriangle X C D E)
    (hC : 0 ≤ sarea A B C) (hD : 0 ≤ sarea A B D) (hE : 0 ≤ sarea A B E)
    (hnz : sarea A B X ≠ 0) : 0 < sarea A B X := by
  refine positive_of_hull (mem_convexHull_of_inTriangle hX) ?_ hnz
  intro Y hY
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
  rcases hY with rfl | rfl | rfl
  · exact hC
  · exact hD
  · exact hE

end Heilbronn.Ten.EightBoundary.Tables.SideOutside
