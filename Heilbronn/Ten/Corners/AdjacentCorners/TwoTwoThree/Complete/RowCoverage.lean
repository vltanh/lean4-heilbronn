module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Complete.GeometricFactors

/-!
# Coverage of the actual geometric factors in each final row
-/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Cert Cert.Expr

local notation "σ" => ((93 : ℝ) / 1000)

/-- The additional triangle factors of rows 1 through 18. -/
def rowExtras (row : Fin 18) : List Factor :=
  match row.val with
  | 0 => [.triangle true 0 1 5 (149 / 20), .triangle true 1 6 8 1]
  | 1 => [.triangle false 0 7 8 1, .triangle false 5 3 8 3, .triangle false 5 4 8 3,
      .triangle false 6 7 8 1, .triangle true 0 4 8 1, .triangle true 5 6 8 1]
  | 2 => [.triangle false 0 4 8 1, .triangle false 0 7 8 1, .triangle false 1 6 8 1,
      .triangle false 6 7 8 1, .triangle true 1 5 8 1, .triangle true 5 6 8 1]
  | 3 => [.triangle false 0 3 8 1, .triangle false 0 4 8 1, .triangle false 1 5 8 1,
      .triangle false 1 6 8 1, .triangle false 1 7 8 1, .triangle false 5 4 8 3]
  | 4 => [.triangle false 0 3 8 1, .triangle false 0 4 8 1, .triangle false 1 5 8 1,
      .triangle false 1 6 8 1, .triangle false 4 6 7 3, .triangle false 6 7 8 1, .triangle true 1 7 8 1, .triangle true 4 7 8 1]
  | 5 => [.triangle false 0 7 8 1, .triangle false 1 7 8 1, .triangle true 0 3 8 1, .triangle true 3 7 8 1]
  | 6 => [.triangle false 0 4 8 1, .triangle false 0 7 8 1, .triangle false 1 5 8 1,
      .triangle false 4 6 7 3, .triangle false 6 7 8 1, .triangle true 0 1 8 3, .triangle true 0 3 8 1, .triangle true 1 7 8 1, .triangle true 4 7 8 1]
  | 7 => [.triangle false 0 7 8 1, .triangle false 4 7 8 1]
  | 8 => [.triangle false 0 7 8 1, .triangle false 1 6 8 1, .triangle true 0 1 7 (149 / 20),
      .triangle true 0 1 8 3, .triangle true 0 4 5 (149 / 20), .triangle true 0 4 8 1, .triangle true 4 7 8 1, .triangle true 6 7 8 1]
  | 9 => [.triangle false 0 4 8 1, .triangle false 0 7 8 1, .triangle false 1 5 8 1,
      .triangle false 1 6 8 1, .triangle true 0 1 7 (149 / 20), .triangle true 4 7 8 1, .triangle true 6 7 8 1]
  | 10 => [.triangle false 0 4 8 1, .triangle false 0 7 8 1, .triangle false 1 6 8 1,
      .triangle true 1 5 8 1, .triangle true 4 7 8 1, .triangle true 6 7 8 1]
  | 11 => [.triangle false 1 5 8 1, .triangle false 5 3 8 3, .triangle false 5 4 8 3,
      .triangle true 0 4 8 1, .triangle true 0 7 8 1, .triangle true 3 7 8 1, .triangle true 4 7 8 1]
  | 12 => [.triangle false 1 6 8 1, .triangle true 0 1 5 (149 / 20), .triangle true 0 4 5 (149 / 20),
      .triangle true 0 7 8 1, .triangle true 1 5 8 1, .triangle true 3 7 8 1, .triangle true 4 7 8 1]
  | 13 => [.triangle false 1 5 8 1, .triangle false 1 6 8 1, .triangle false 4 7 8 1]
  | 14 => [.triangle false 1 6 8 1, .triangle false 3 7 8 1, .triangle false 4 7 8 1,
      .triangle false 5 6 8 1, .triangle true 0 1 8 3, .triangle true 0 3 8 1, .triangle true 1 5 8 1]
  | 15 => [.triangle false 1 6 8 1, .triangle false 4 7 8 1, .triangle false 5 3 8 3,
      .triangle true 0 1 5 (149 / 20), .triangle true 0 7 8 1, .triangle true 1 5 8 1, .triangle true 3 7 8 1]
  | 16 => [.triangle false 3 7 8 1, .triangle true 0 7 8 1, .triangle true 1 5 8 1, .triangle true 5 6 8 1]
  | 17 => [.triangle false 4 7 8 1, .triangle false 5 3 8 3, .triangle true 0 1 5 (149 / 20),
      .triangle true 0 7 8 1, .triangle true 1 5 8 1, .triangle true 3 7 8 1, .triangle true 5 6 8 1]
  | _ => []

def rowCovered (i : Fin 18) : Factor → Bool
  | .affine n => decide (n = 37 → 11 ≤ i.val)
  | .bridgeCap => true
  | .triangle s a b c q => (commonTriangles ++ rowExtras i).contains (.triangle s a b c q)

theorem coverage (i : Fin 18) : (rowNames i).all (rowCovered i) = true := by
  fin_cases i <;> decide +kernel

theorem Witness.row_contradiction {Q : Fin 10 → Point} (W : Witness Q) (i : Fin 18)
    (h : BoxBounds W (rowBox i)) (g : 11 ≤ i.val → 2 * σ ≤ W.Y.2 - W.X.2)
    (facts : ∀ a ∈ rowExtras i, a.holds W) : False := by
  apply row_false i (W.unitCoordinates (rowBox i)) (W.unit_mem h)
  intro f hf
  have hc := List.all_eq_true.mp (coverage i) f hf
  cases f with
  | affine n => exact W.affine_nonneg h n (fun e => g (of_decide_eq_true hc e))
  | bridgeCap => exact W.bridge_factor (rowBox i)
  | triangle s a b c q =>
    have hm := List.mem_append.mp (List.contains_iff_mem.mp hc)
    have ht := hm.elim (W.common_triangles _) (facts _)
    exact W.eval_tri_nonneg (rowBox i) s a b c q ht

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
