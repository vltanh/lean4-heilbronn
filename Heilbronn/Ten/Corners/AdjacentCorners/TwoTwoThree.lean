module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.Exclusion

/-!
# The adjacent-corner count (2, 2, 3)

The three right labels reduce to the second cell of a support triangle.
The eight-point core has six area certificates. Selecting one of the
two central labels gives eighteen further area certificates, exhausting
the count.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Nine.TypeII

/-- The (2, 2, 3) count cannot reach minimum area 93/2000. -/
theorem minTriangleArea_lt {P : Fin 10 → Point} (hII : IsTypeIIHalf P)
    (hcount : typeIICounts P = (2, 2, 3)) : minTriangleArea P < 93 / 2000 := by
  by_contra! hmin
  obtain ⟨b, l, p, r, h⟩ := case_data hII hmin hcount
  obtain ⟨j, k, x, R, S⟩ := exists_right_support h
  have hc := congrArg (fun c : ℕ × ℕ × ℕ => c.2.1) hcount
  change (centralLabels (P 3).1 P).card = 2 at hc
  rw [h.b_eq, show (ptB b).1 = b from rfl] at hc
  obtain ⟨y, hy, hsel⟩ := select_central h S hc
  exact (Complete.Witness.mk b l p r j k x R y h S hy hsel).exclusion

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
