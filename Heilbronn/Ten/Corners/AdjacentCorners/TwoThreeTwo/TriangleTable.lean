module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# The fixed sixteen-term polynomial of the triangular-left branch
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.TriangleTable

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000

def box : Fin 8 → ℚ × ℚ :=
  ![(279 / 1000, 1 / 2), (0, 442 / 1000), (93 / 1000, 314 / 1000),
    (186 / 1000, 628 / 1000), (356 / 1000, 768 / 1000), (372 / 1000, 721 / 1000),
    (170 / 1000, 582 / 1000), (372 / 1000, 721 / 1000)]

def coord (i : Fin 8) : Expr := k (box i).1 + k ((box i).2 - (box i).1) * v i.val

/-- D, C, E, B, P, X and Z. -/
def point : Fin 7 → Expr × Expr :=
  ![(0, 1), (1, 1), (0, coord 1), (coord 0, 0), (coord 2, coord 3),
    (coord 4, coord 5), (coord 6, coord 7)]

def tri (i j m : Fin 7) : Expr := esarea (point i) (point j) (point m)

def affine (i : Fin 16) : Expr :=
  let j : Fin 8 := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j

def triangle (positive : Bool) (i j m : Fin 7) (floor : ℚ) : Expr :=
  (if positive then tri i j m else 0 - tri i j m) - k (floor * threshold)

def quad : Expr := tri 0 4 5 + tri 0 5 1 - k (8 * threshold)

inductive Factor
  | bound (i : Fin 16)
  | signed (positive : Bool) (i j m : Fin 7) (floor : ℚ)
  | quadrilateral

def Factor.expression : Factor → Expr
  | .bound i => affine i
  | .signed dir i j m floor => triangle dir i j m floor
  | .quadrilateral => quad

/-- The nonnegative factors of the printed sixteen-term sum. -/
def names : List Factor :=
  List.ofFn Factor.bound ++
    [.signed false 0 1 4 1, .signed true 3 1 5 1, .signed false 0 1 5 1,
     .signed false 0 5 6 1, .signed true 0 4 6 1, .signed true 1 4 6 1,
     .signed true 4 5 6 1, .signed true 0 2 5 (933 / 125), .signed true 0 4 5 3,
     .signed true 3 1 4 (933 / 125), .signed true 1 4 5 3, .quadrilateral]

def factors : List Expr := names.map Factor.expression

private def products : List (ℤ × List ℕ) :=
  [(15, [4, 11]), (1, [1, 16]), (6, [17]), (5, [5, 17]), (2, [1, 18]), (6, [19]),
   (8, [9, 20]), (2, [21]), (8, [8, 21]), (14, [22]), (7, [6, 23]), (8, [12, 24]),
   (3, [25]), (5, [8, 25]), (8, [13, 26]), (5, [1, 27])]

set_option maxRecDepth 16384 in
theorem contradiction (z : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (h : ∀ f ∈ names, 0 ≤ f.expression.eval z) : False := by
  apply EightBoundary.Tables.row_false factors products (by decide +kernel) z hz
  intro e he
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
  exact h f hf

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.TriangleTable
