module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.RowGeometry
public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Tables

/-!
# Connecting the six certified polynomial rows to the geometric cases
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert Cert.Expr Nine.TypeII Nine.CornerFamilies

/-- Additional clearances for rows A through F. -/
def rowTriangles : Fin 6 → List Factor :=
  ![[.triangle true 2 4 6 3, .triangle true 3 6 7 1],
    [.triangle false 0 3 7 1, .triangle false 4 6 7 1, .triangle false 3 6 7 1],
    [.triangle true 4 6 7 1, .triangle false 0 3 7 1, .triangle false 3 6 7 1],
    [.triangle true 0 3 7 1, .triangle false 0 4 7 1, .triangle false 1 4 7 1],
    [.triangle true 0 3 7 1, .triangle true 1 4 7 1, .triangle true 4 6 7 1, .triangle false 0 4 7 1],
    [.triangle true 0 3 7 1, .triangle false 0 4 7 1, .triangle false 4 6 7 1, .triangle false 3 6 7 1]]

def covered (i : Fin 6) : Factor → Bool
  | .affine _ | .bridgeCap | .square _ => true
  | .triangle s a b c f => (commonTriangles ++ rowTriangles i).contains (.triangle s a b c f)

theorem coverage (i : Fin 6) : (rowNames i).all (covered i) = true := by
  fin_cases i <;> decide +kernel

theorem core_row_false {P : Fin 10 → Point} {b l : ℝ} {p : Fin 10} {r : Fin 3 → Fin 10}
    {j k x : Fin 3} {R : Point} (F : CaseData P b l p r) (S : RightSupport P b r j k x R) (i : Fin 6)
    (h : ∀ f ∈ rowTriangles i, 0 ≤ f.expression.eval (coreCoordinates P b l p r j k x)) : False := by
  have affine := affine_factors F S
  apply row_false i _ affine.1
  intro f hf
  have hc := List.all_eq_true.mp (coverage i) f hf
  cases f with
  | affine n => exact affine.2 n
  | bridgeCap =>
    simp only [Factor.expression, eval_minus, eval_k, eval_tri, vertices]
    norm_num
    exact (bridge_area_lt F S).le
  | square n => exact squareFactor_nonneg n _
  | triangle s a b c d =>
    have hh := List.mem_append.mp (List.contains_iff_mem.mp hc)
    exact hh.elim (common_triangles_nonneg F S _) (h _)

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
