module

public import Heilbronn.Ten.Corners.AdjacentCorners.TwoTwoThree.Factors

/-!
# Factors of the central-point coefficient rows
-/

@[expose] public section

namespace Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete

open Cert Cert.Expr

/-- The nine rational boxes in the manuscript, in alphabetical order. -/
def box (region : Fin 9) (i : Fin 12) : ℚ × ℚ :=
  match i.val with
  | 1 => (31 / 500, if region = 1 ∨ region = 4 then 221 / 1000 else 63 / 200)
  | 5 => (41 / 250, if region = 0 ∨ region = 1 ∨ region = 4 then 151 / 250 else 6143 / 20000)
  | 8 => (if region = 1 ∨ region = 4 then 369 / 500 else 159 / 250, 889 / 1000)
  | 9 => (7 / 20, 71 / 100)
  | 10 => (if region = 0 then 3 / 25 else 297 / 1000,
        if region = 0 ∨ 7 ≤ region then 857 / 1000 else 667 / 1000)
  | 11 =>
    ((![93 / 500, 433 / 1000, 93 / 500, 91 / 250, 433 / 1000,
        67 / 125, 67 / 125, 67 / 125, 67 / 125] : Fin 9 → ℚ) region,
    (![907 / 1000, 593 / 1000, 593 / 1000, 679 / 1000, 79 / 100,
        679 / 1000, 907 / 1000, 81 / 100, 907 / 1000] : Fin 9 → ℚ) region)
  | j => TwoTwoThree.box (Fin.ofNat 10 j)

def coord (region : Fin 9) (i : Fin 12) : Expr :=
  k (box region i).1 + k ((box region i).2 - (box region i).1) * v i.val

/-- Vertices in the order D, E, B, H, F, C, P, X, Y. -/
def point (region : Fin 9) : Fin 9 → Expr × Expr :=
  let c := coord region
  ![(0, 1), (0, c 1), (c 0, 0), (c 2, c 3), (c 4, c 5), (1, 1),
    (c 6, c 7), (c 8, c 9), (c 10, c 11)]

def tri (region : Fin 9) (i j m : Fin 9) : Expr :=
  esarea (point region i) (point region j) (point region m)

def triFactor (region : Fin 9) (positive : Bool) (i j m : Fin 9) (floor : ℚ) : Expr :=
  (if positive then tri region i j m else 0 - tri region i j m) - k (floor * threshold)

def affineFactor (region : Fin 9) (i : ℕ) : Expr :=
  let s := k threshold
  let c := coord region
  if h : i < 24 then
    let j : Fin 12 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then c j - k (box region j).1 else k (box region j).2 - c j
  else
    match i with
    | 24 => 1 - c 1 - s
    | 25 => 1 - s
    | 26 => 1 - c 3 - s
    | 27 => 1 - c 5 - s
    | 28 => 1 - c 7 - s
    | 29 => 1 - c 9 - s
    | 30 => c 9 - c 5 - k (2 * threshold)
    | 31 => c 7 - c 6 - s
    | 32 => k (836 / 1000) + k (164 / 1000) * c 0 - c 2
    | 33 => c 2 - c 0 - k (3 * threshold)
    | 34 => c 4 - c 0 - k (271 / 500)
    | 35 => c 8 - c 0 - k (178 / 1000)
    | 36 => 1 - c 11 - s
    | 37 => c 11 - c 9 - k (2 * threshold)
    | _ => 0

inductive Factor
  | affine (i : ℕ)
  | triangle (positive : Bool) (i j m : Fin 9) (floor : ℚ)
  | bridgeCap
  deriving DecidableEq

def Factor.expression (region : Fin 9) : Factor → Expr
  | .affine i => affineFactor region i
  | .triangle dir i j m floor => triFactor region dir i j m floor
  | .bridgeCap => k (5563 / 25000) - tri region 1 2 3

end Heilbronn.Ten.AdjacentCorners.TwoTwoThree.Complete
