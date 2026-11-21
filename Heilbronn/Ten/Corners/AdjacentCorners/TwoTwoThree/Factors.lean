module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# Factors of the eight-point core coefficient rows
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000

/-- The coordinate box in order b, lambda, a, k, c, d, p, y, u, v. -/
def box : Fin 10 → ℚ × ℚ :=
  ![(297 / 1000, 458 / 1000), (62 / 1000, 315 / 1000), (576 / 1000, 885 / 1000),
    (0, 19 / 100), (839 / 1000, 1), (164 / 1000, 604 / 1000),
    (99 / 1000, 26 / 100), (247 / 1000, 581 / 1000), (501 / 1000, 889 / 1000),
    (158 / 1000, 71 / 100)]

def shifted (i : Fin 10) : Expr := k ((box i).2 - (box i).1) * v i.val

def coord (i : Fin 10) : Expr := k (box i).1 + shifted i

/-- Actual labels in order D, E, B, H, F, C, P, X. -/
def point : Fin 8 → Expr × Expr :=
  ![(0, 1), (0, coord 1), (coord 0, 0), (coord 2, coord 3), (coord 4, coord 5),
    (1, 1), (coord 6, coord 7), (coord 8, coord 9)]

def tri (i j m : Fin 8) : Expr := esarea (point i) (point j) (point m)

def triFactor (positive : Bool) (i j m : Fin 8) (floor : ℚ) : Expr :=
  (if positive then tri i j m else 0 - tri i j m) - k (floor * threshold)

/-- The 31 affine factors of the core box and the proved clearances. -/
def affineFactor (i : ℕ) : Expr :=
  let s := k threshold
  if h : i < 20 then
    let j : Fin 10 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
  else
    match i with
    | 20 => 1 - coord 1 - s
    | 21 => 1 - s
    | 22 => 1 - coord 3 - s
    | 23 => 1 - coord 5 - s
    | 24 => 1 - coord 7 - s
    | 25 => 1 - coord 9 - s
    | 26 => coord 7 - coord 6 - s
    | 27 => k (836 / 1000) + k (164 / 1000) * coord 0 - coord 2
    | 28 => coord 2 - coord 0 - k (3 * threshold)
    | 29 => coord 4 - coord 0 - k (271 / 500)
    | 30 => coord 8 - coord 0 - k (178 / 1000)
    | _ => 0

def squareCoefficients : Fin 7 → ℚ × (Fin 10 → ℚ) :=
  ![(1, ![1, 5, 2, -3, 0, -8, 1, 5, -5, -4]),
    (2, ![-3, -2, 4, 0, 0, -5, 0, 8, -5, -7]),
    (1, ![-1, 2, 1, 0, 0, -4, 0, 4, 1, -8]),
    (2, ![-2, 5, 0, -3, 0, -8, 1, 0, -8, 2]),
    (1, ![1, 6, 0, 2, 0, -4, 0, 4, 0, -8]),
    (1, ![-1, 0, 2, -1, 0, 7, 0, -4, 0, -8]),
    (0, ![2, 1, 3, -4, 0, -8, 1, 3, 0, -5])]

/-- One of the seven weighted affine squares in row F. -/
def squareFactor (i : Fin 7) : Expr :=
  let a := squareCoefficients i
  let x := (List.ofFn fun j => k (a.2 j) * shifted j).foldl (· + ·) (k a.1)
  x * x

theorem squareFactor_nonneg (i : Fin 7) (z : ℕ → ℝ) :
    0 ≤ (squareFactor i).eval z := by
  unfold squareFactor
  rw [eval_times]
  exact mul_self_nonneg _

/-- Names of the factors in the printed rows. -/
inductive Factor
  | affine (i : ℕ)
  | triangle (positive : Bool) (i j m : Fin 8) (floor : ℚ)
  | bridgeCap
  | square (i : Fin 7)
  deriving DecidableEq

def Factor.expression : Factor → Expr
  | .affine i => affineFactor i
  | .triangle dir i j m floor => triFactor dir i j m floor
  | .bridgeCap => k (5563 / 25000) - tri 1 2 3
  | .square i => squareFactor i

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree
