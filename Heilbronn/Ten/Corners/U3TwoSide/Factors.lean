module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# Polynomial factors for the two/two split

The variables are the coordinates `u,h,z,w,x,a,p,q,v,j,l,m` in the rational
box of U3_TWO_TWO.md. Each coordinate is an affine expression on the
unit cube, so the nine-point checker applies unchanged.
-/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3TwoSide

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000

/-- The closed box from Section 8, in manuscript coordinate order. -/
def box : Fin 12 → ℚ × ℚ :=
  ![(3 / 10, 241 / 500), (3 / 10, 241 / 500), (93 / 1000, 3 / 10),
    (186 / 1000, 907 / 1000), (93 / 1000, 814 / 1000), (93 / 1000, 3 / 10),
    (93 / 1000, 907 / 1000), (1 / 10, 31 / 100), (22 / 25, 1),
    (0, 31 / 100), (69 / 100, 1), (93 / 1000, 907 / 1000)]

def coord (i : Fin 12) : Expr := k (box i).1 + k ((box i).2 - (box i).1) * v i.val

/-- Actual labels `A B C Y Z X P R S` in the row polynomials. -/
def point : Fin 9 → Expr × Expr :=
  ![(0, 0), (0, 1), (1, 1), (coord 0, 1 - coord 1), (coord 2, coord 3),
    (coord 4, 1 - coord 5), (coord 6, coord 7), (coord 8, coord 9), (coord 10, coord 11)]

def triFactor (positive : Bool) (i j m : Fin 9) : Expr :=
  let e := esarea (point i) (point j) (point m)
  if positive then e - k threshold else 0 - e - k threshold

/-- The unconditional affine factors L0 through L46. -/
def affineFactor (i : ℕ) : Expr :=
  let s := k threshold
  if h : i < 24 then
    let j : Fin 12 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
  else
    match i with
    | 24 => coord 0 - coord 1
    | 25 => coord 1 - s - k (69 / 100) * coord 0
    | 26 => 1 - s - coord 0 - coord 1
    | 27 => coord 0 - coord 2 - k (2 * threshold)
    | 28 => coord 1 - coord 5 - k (2 * threshold)
    | 29 => coord 3 - coord 2 + coord 0 + coord 1 - 1 - k (2 * threshold)
    | 30 => coord 0 + coord 1 - coord 5 - coord 4 - k (2 * threshold)
    | 31 => coord 6 - coord 7 - s
    | 32 => coord 8 - coord 9 - s
    | 33 => coord 10 - coord 11 - s
    | 34 => 1 - coord 6 - coord 7
    | 35 => coord 8 + coord 9 - 1
    | 36 => coord 10 + coord 11 - 1
    | 37 => coord 8 - coord 6 - s
    | 38 => coord 11 - coord 9 - s
    | 39 => coord 0 - s
    | 40 => coord 8 - s
    | 41 => coord 10 - s
    | 42 => coord 3 - coord 2 - s
    | 43 => 1 - s - coord 5 - coord 4
    | 44 => coord 1 - s
    | 45 => 1 - s - coord 7
    | 46 => 1 - s - coord 9
    | _ => 0

/-- The two quadratic factors H1 and H2. -/
def quadraticFactor (i : ℕ) : Expr :=
  let s := k threshold
  match i with
  | 1 => coord 7 * (coord 8 - s) - s
  | 2 => coord 7 * (coord 0 - s) - s * coord 1
  | _ => 0

/-- The affine factor valid when the BXS sign is positive. -/
inductive Conditional
  | sWide
  deriving DecidableEq

def conditionalFactor : Conditional → Expr
  | .sWide => coord 10 - k (823 / 1000)

/-- Names of factors appearing in the manuscript's coefficient rows. -/
inductive Factor
  | affine (i : ℕ)
  | quadratic (i : ℕ)
  | conditional (kind : Conditional)
  | triangle (positive : Bool) (i j k : Fin 9)
  deriving DecidableEq

def Factor.expression : Factor → Expr
  | .affine i => affineFactor i
  | .quadratic i => quadraticFactor i
  | .conditional kind => conditionalFactor kind
  | .triangle dir i j k => triFactor dir i j k

end Heilbronn.Ten.Corners.U3TwoSide
