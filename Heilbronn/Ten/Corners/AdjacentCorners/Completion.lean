module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoThreeTwo
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour
public import Heilbronn.Ten.Corners.AdjacentCorners.OneThreeThree.Completion
public import Heilbronn.Ten.Corners.TypeIII

/-! The four adjacent-corner count rows and their exclusions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners

theorem isTypeII_exclusion {P : Fin 10 → Point} (hII : IsTypeII P) :
    minTriangleArea P < Astar := by
  obtain ⟨Q,hPQ,hQ⟩ := shearNormalization hII
  rw [← Normalization.minTriangleArea_of_normalizes hPQ]
  rcases hQ with hIII | hII'
  · exact ThreeCorners.isTypeIII_exclusion hIII
  · by_contra! hmin
    have hf := threshold_lt_Astar.le.trans hmin
    have hcount := typeIICounts_four_rows hII' hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hcount
    rcases hcount with h | h | h | h
    · have hτ : 93073 / 2000000 < Astar := by linarith only [fine_threshold_lt_two_Astar]
      exact (not_lt_of_ge hmin) ((OneTwoFour.minTriangleArea_lt hII' h).trans hτ)
    · exact (not_lt_of_ge hf) (OneThreeThree.minTriangleArea_lt hII' h)
    · exact (not_lt_of_ge hf) (TwoTwoThree.minTriangleArea_lt hII' h)
    · exact (not_lt_of_ge hf) (TwoThreeTwo.minTriangleArea_lt hII' h)

end Heilbronn.Ten.AdjacentCorners
