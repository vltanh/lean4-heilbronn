module

public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedI
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.MixedIII
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.LowerP
public import Heilbronn.Ten.Corners.AdjacentCorners.OneTwoFour.Triangular.TwoUpper

/-!
# Type II occupancy (1,2,4) with four right points
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.OneTwoFour

/-- A supporting quadrilateral at the competitive floor is impossible. -/
theorem support_exclusion {F : Frame} (S : Support F) : False := by
  obtain ⟨N⟩ := support_normal S
  rcases N.physical_mixed with ⟨⟨M⟩⟩ | ⟨⟨M⟩⟩
  · exact MixedI.exclusion M
  · exact MixedIII.exclusion M

/-- The unique fan placement is excluded in all three cuts by EC. -/
theorem triangular_right_exclusion {F : Frame} (T : RightTriangle F) : False := by
  obtain ⟨G, M⟩ := Triangular.right_triangle_placement T
  have p := G.nonzero 2 1 4 (by decide) (by decide) (by decide)
  have q := G.nonzero 2 1 5 (by decide) (by decide) (by decide)
  change sarea G.E G.C G.P ≠ 0 at p
  change sarea G.E G.C G.Q ≠ 0 at q
  rcases p.lt_or_gt with hp | hp
  · exact Triangular.lower_p_exclusion M hp
  rcases q.lt_or_gt with hq | hq
  · exact Triangular.one_upper_exclusion M hp hq
  · exact Triangular.two_upper_exclusion M hp hq

/-- The Type II occupancy (1,2,4) lies below the fine competitive floor. -/
theorem minTriangleArea_lt {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hcount : typeIICounts P = (1, 2, 4)) : minTriangleArea P < 93073 / 2000000 := by
  by_contra! hmin
  obtain ⟨F⟩ := frame_exists hII hmin hcount
  rcases right_hull F with ⟨⟨T⟩⟩ | ⟨⟨S⟩⟩
  · exact triangular_right_exclusion T
  · exact support_exclusion S

end Heilbronn.Ten.AdjacentCorners.OneTwoFour
