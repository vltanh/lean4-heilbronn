module

public import Heilbronn.Ten.Construction.Areas

/-!
# The ten-point model attains `Astar`

The model lies in the unit square. Every one of its triangles has area at least
`Astar`, and in particular `ADO` has area equal to `Astar`.
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten

open Construction

/-- The ten-point construction lies in the unit square. -/
theorem optimalConfiguration_mem (i : Fin 10) : optimalConfiguration i ∈ unitSquare := by
  fin_cases i <;>
    simp [optimalConfiguration, unitSquare, Matrix.cons_val] <;>
    (repeat' constructor) <;> linarith only [g_pos, g_lt_third, a_pos, a_lt_one]

/-- The least triangle area of the ten-point model is exactly `Astar`. -/
theorem minTriangleArea_optimalConfiguration :
    minTriangleArea optimalConfiguration = Astar := by
  have hADO : sarea (optimalConfiguration 0) (optimalConfiguration 3)
      (optimalConfiguration 8) = 2 * Astar := sarea_activeTriangles 0
  apply le_antisymm
  · calc
      minTriangleArea optimalConfiguration ≤
          triangleArea (optimalConfiguration 0) (optimalConfiguration 3) (optimalConfiguration 8) :=
        minTriangleArea_le_of_lt _ (by decide) (by decide)
      _ = Astar := by
        rw [triangleArea_eq, hADO, abs_of_pos (by linarith [Astar_pos])]
        ring
  · exact le_minTriangleArea (by decide) _ le_area

/-- The ten-point model is a lower-bound witness for the Heilbronn number. -/
theorem Astar_le_heilbronnNumber : Astar ≤ heilbronnNumber 10 := by
  obtain ⟨Q, _, hQ⟩ := exists_maximizer (show 3 ≤ 10 by decide)
  refine le_csSup ⟨minTriangleArea Q, ?_⟩
    ⟨optimalConfiguration, optimalConfiguration_mem, minTriangleArea_optimalConfiguration⟩
  rintro t ⟨P, hP, rfl⟩
  exact hQ P hP

end Heilbronn.Ten
