module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.SupportExclusion

/-! Exclusion of the complete Type II count `(1,3,3)`. -/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.OneThreeThree

theorem minTriangleArea_lt {P : Fin 10 → Point}
    (hII : IsTypeIIHalf P) (hcount : typeIICounts P = (1,3,3)) :
    minTriangleArea P < 93 / 2000 :=
  minTriangleArea_lt_of_support support_exclusion hII hcount

end Heilbronn.Ten.AdjacentCorners.OneThreeThree
