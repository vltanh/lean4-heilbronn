module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# The two rational boxes and factors for the quadrilateral-left catalogue
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000

/-- Box selection is the sign of ECZ. Coordinates are b, λ, p, y, x, v, u, t, z, w. -/
def box (above : Bool) : Fin 10 → ℚ × ℚ :=
  if above then
    ![(438 / 1000, 1 / 2), (247 / 1000, 38231 / 125000), (123 / 1000, 196 / 1000),
      (0, 45 / 1000), (401 / 1000, 768 / 1000), (372 / 1000, 721 / 1000),
      (319 / 1000, 675 / 1000), (730 / 1000, 907 / 1000), (215 / 1000, 582 / 1000),
      (372 / 1000, 721 / 1000)]
  else
    ![(372 / 1000, 1 / 2), (24269 / 62500, 753 / 1000), (152 / 1000, 377 / 1000),
      (0, 138 / 1000), (382 / 1000, 768 / 1000), (372 / 1000, 721 / 1000),
      (313 / 1000, 675 / 1000), (730 / 1000, 907 / 1000), (196 / 1000, 582 / 1000),
      (372 / 1000, 721 / 1000)]

def coord (above : Bool) (i : Fin 10) : Expr :=
  k (box above i).1 + k ((box above i).2 - (box above i).1) * v i.val

/-- Points in order D, E, P, B, C, X, Y, Z. -/
def point (above : Bool) : Fin 8 → Expr × Expr :=
  let c := coord above
  ![(0, 1), (0, c 1), (c 2, c 3), (c 0, 0), (1, 1), (c 4, c 5), (c 6, c 7), (c 8, c 9)]

abbrev Triple := Fin 8 × Fin 8 × Fin 8

/-- Convert a negatively oriented triangle to its positive orientation. -/
def oriented (positive : Bool) (a b c : Fin 8) : Triple :=
  if positive then (a, b, c) else (b, a, c)

def tri (above : Bool) (T : Triple) : Expr := esarea (point above T.1) (point above T.2.1) (point above T.2.2)

def affine (above : Bool) (i : ℕ) : Expr :=
  let c := coord above
  if h : i < 20 then
    let j : Fin 10 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then c j - k (box above j).1 else k (box above j).2 - c j
  else if i = 20 then c 7 - c 5 - k (2 * threshold)
  else if i = 21 then c 7 - c 9 - k (2 * threshold)
  else 0

structure Signs where
  epsilon : Bool
  eta : Bool
  xi : Bool
  delta : Bool
  deriving DecidableEq

inductive Factor
  | affine (i : ℕ)
  | triangle (positive : Bool) (a b c : Fin 8)
  | oneInside (positive : Bool) (a b c x : Fin 8)
  | twoInside (positive : Bool) (a b c x y : Fin 8)
  | quadOne (a b c d x : Fin 8)
  | quadTwo (a b c d x y : Fin 8)
  | ear
  | connectors
  | center
  deriving DecidableEq

def Factor.expression (above : Bool) : Factor → Expr
  | .affine i => Quadrilateral.affine above i
  | .triangle s a b c => tri above (oriented s a b c) - k threshold
  | .oneInside s a b c _ => tri above (oriented s a b c) - k (3 * threshold)
  | .twoInside s a b c _ _ => tri above (oriented s a b c) - k (933 / 125 * threshold)
  | .quadOne a b c d _ => tri above (a, b, c) + tri above (a, c, d) - k (449 / 1000)
  | .quadTwo a b c d _ _ => tri above (a, b, c) + tri above (a, c, d) - k (8 * threshold)
  | .ear => 1 - tri above (0, 3, 7) - k (3927 / 500 * threshold)
  | .connectors => tri above (0, 7, 6) + tri above (3, 5, 7) + tri above (4, 6, 5) - k (2427 / 500 * threshold)
  | .center => k (8 * threshold / 5) - tri above (7, 5, 6)

end Heilbronn.Ten.AdjacentCorners.TwoThreeTwo.Quadrilateral
