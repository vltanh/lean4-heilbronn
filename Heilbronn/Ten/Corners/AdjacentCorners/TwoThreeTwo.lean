module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.LeftTriangle
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo.Quadrilateral.Exclusion

/-!
# The adjacent-corner count (2, 3, 2)

Both left-hull shapes use the same eight actual points. The triangular
case uses the forbidden chamber and one cubic, and the quadrilateral
case uses the sixteen-leaf sign catalogue and eleven fixed cubics.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo

theorem minTriangleArea_lt {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hcount : typeIICounts P = (2, 3, 2)) : minTriangleArea P < 93 / 2000 := by
  by_contra! hmin
  obtain ⟨F⟩ := frame_exists hII hmin hcount
  rcases F.left_shape with triangle | quadrilateral
  · exact F.left_triangle_contradiction triangle
  · exact Quadrilateral.contradiction F quadrilateral

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo
