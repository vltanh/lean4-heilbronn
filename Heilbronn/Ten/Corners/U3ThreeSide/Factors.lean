module

public import Heilbronn.Common.CertNotation
public import Heilbronn.Ten.EightBoundary.Tables.Factors

/-!
# Polynomial factors for the three/one split

The variables are the coordinates `u,h,z,w,x,a,p,q,v,j,l,m` in the rational
box of U3_THREE_ONE.md. Each coordinate is an affine expression on the
unit cube, so the nine-point checker applies unchanged.
-/

@[expose] public section

namespace Heilbronn.Ten.Corners.U3ThreeSide

open Cert Cert.Expr

def threshold : ℚ := 93 / 1000

/-- The closed box from Section 8, in manuscript coordinate order. -/
def box : Fin 12 → ℚ × ℚ :=
  ![(279 / 1000, 157 / 250), (279 / 1000, 907 / 2000), (93 / 1000, 221 / 500),
    (93 / 250, 907 / 1000), (149 / 500, 157 / 250), (93 / 1000, 107 / 400),
    (207 / 1000, 407 / 500), (57 / 500, 307 / 1000), (79 / 200, 1),
    (51 / 500, 307 / 1000), (69 / 100, 1), (163 / 1000, 907 / 1000)]

def coord (i : Fin 12) : Expr := k (box i).1 + k ((box i).2 - (box i).1) * v i.val

/-- Actual labels `A B C Y Z X P Q R` in the row polynomials. -/
def point : Fin 9 → Expr × Expr :=
  ![(0, 0), (0, 1), (1, 1), (coord 0, 1 - coord 1), (coord 2, coord 3),
    (coord 4, 1 - coord 5), (coord 6, coord 7), (coord 8, coord 9), (coord 10, coord 11)]

def triFactor (positive : Bool) (i j m : Fin 9) : Expr :=
  let e := esarea (point i) (point j) (point m)
  if positive then e - k threshold else 0 - e - k threshold

/-- The unconditional affine factors L0 through L45. -/
def affineFactor (i : ℕ) : Expr :=
  let s := k threshold
  if h : i < 24 then
    let j : Fin 12 := ⟨i / 2, by omega⟩
    if i % 2 = 0 then coord j - k (box j).1 else k (box j).2 - coord j
  else
    match i with
    | 24 => coord 0 - coord 1
    | 25 => 1 - coord 0 - coord 1 - s
    | 26 => coord 0 - coord 2 - k (2 * threshold)
    | 27 => coord 1 - coord 5 - k (2 * threshold)
    | 28 => coord 3 - coord 2 + coord 0 + coord 1 - 1 - k (2 * threshold)
    | 29 => coord 0 + coord 1 - coord 5 - coord 4 - k (2 * threshold)
    | 30 => coord 6 - coord 7 - s
    | 31 => coord 8 - coord 9 - s
    | 32 => coord 10 - coord 11 - s
    | 33 => coord 8 - coord 6 - k (2 * threshold)
    | 34 => coord 10 + coord 11 - k (287 / 250)
    | 35 => 1 - s
    | 36 => coord 0 - s
    | 37 => coord 1 - s
    | 38 => coord 3 - coord 2 - s
    | 39 => coord 4 - s
    | 40 => 1 - coord 5 - coord 4 - s
    | 41 => coord 6 - s
    | 42 => 1 - coord 7 - s
    | 43 => coord 8 - s
    | 44 => 1 - coord 9 - s
    | 45 => coord 10 - s
    | _ => 0

/-- The five quadratic factors H1 through H5. -/
def quadraticFactor (i : ℕ) : Expr :=
  let s := k threshold
  match i with
  | 1 => coord 7 * (coord 8 - s) - s
  | 2 => coord 9 * (coord 8 - s) - s
  | 3 => coord 7 * (coord 0 - s) - s * coord 1
  | 4 => coord 9 * (coord 0 - s) - s * coord 1
  | 5 => coord 7 * (coord 8 - coord 9) - s * (1 + coord 9)
  | _ => 0

/-- The six affine factors valid under the indicated sign restrictions. -/
inductive Conditional
  | pWide
  | qWide
  | pLow
  | qLow
  | rWide
  | rLow
  deriving DecidableEq

def conditionalFactor : Conditional → Expr
  | .pWide => coord 6 - k (3 * threshold)
  | .qWide => coord 8 - k (69 / 100)
  | .pLow => k (177 / 1000) - coord 7
  | .qLow => k (177 / 1000) - coord 9
  | .rWide => coord 10 - k (823 / 1000)
  | .rLow => 1 - k (3 * threshold) - coord 11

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

end Heilbronn.Ten.Corners.U3ThreeSide
