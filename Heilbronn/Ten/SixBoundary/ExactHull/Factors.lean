module

public import Heilbronn.Ten.SixBoundary.TwoLowerSide.Factors

/-! The rational boxes and their affine coordinates for the exact hull. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.ExactHull

open Cert Cert.Expr

inductive Box
  | central | weakMixed | mixed | narrow
  deriving DecidableEq

def Box.baseline : Box → TwoLowerSide.Box
  | .central => .central
  | .weakMixed | .mixed => .mixed
  | .narrow => .narrow

def Box.rho (B : Box) : ℚ :=
  match B with
  | .weakMixed => 837/1000
  | _ => B.baseline.rho

def Box.lower (B : Box) : List ℚ :=
  match B with
  | .weakMixed => (B.baseline.lower.set 2 (837/1000)).set 5 (837/1000)
  | _ => B.baseline.lower

def Box.upper (B : Box) : List ℚ :=
  B.baseline.upper.take 10 ++ List.replicate 4 (907/1000)

def Box.lo (B : Box) (i : ℕ) : ℚ := B.lower[i]?.getD 0
def Box.hi (B : Box) (i : ℕ) : ℚ := B.upper[i]?.getD 1

/-- Physical coordinates, expressed on the unit cube for the certificate. -/
def coordinate (B : Box) (i : ℕ) : Expr := k (B.lo i) + k (B.hi i - B.lo i) * v i

def boxFactor (B : Box) (i : ℕ) : Expr :=
  if i % 2 = 0 then coordinate B (i/2) - k (B.lo (i/2))
  else k (B.hi (i/2)) - coordinate B (i/2)

/-- The point order is that of `sixConfig`. -/
def point (B : Box) (i : ℕ) : Expr × Expr :=
  match i with
  | 0 => (0, coordinate B 0)
  | 1 => (0, coordinate B 5)
  | 2 => (coordinate B 1, 0)
  | 3 => (coordinate B 2, 0)
  | 4 => (1, coordinate B 3)
  | 5 => (coordinate B 4, 1)
  | 6 => (coordinate B 6, coordinate B 7)
  | 7 => (coordinate B 8, coordinate B 9)
  | 8 => (coordinate B 10, coordinate B 11)
  | 9 => (coordinate B 12, coordinate B 13)
  | _ => (0, 0)

def determinant (B : Box) (i j l : ℕ) : Expr :=
  esarea (point B i) (point B j) (point B l)

abbrev s : ℚ := 93/1000

def signed (pos : Bool) (E : Expr) : Expr := if pos then E else 0 - E

def triangleFactor (B : Box) (i j l : ℕ) (pos : Bool) (cost : ℚ) : Expr :=
  signed pos (determinant B i j l) - k (cost*s)

def quadFactor (B : Box) (i j l m : ℕ) (cost : ℚ) : Expr :=
  determinant B i j l + determinant B i l m - k (cost*s)

def spreadFactor (B : Box) (i j l m x y : ℕ) (alongSecond pos : Bool) : Expr :=
  let gap := if alongSecond then determinant B j x y - determinant B m x y
    else determinant B i x y - determinant B l x y
  quadFactor B i j l m (29/5) + signed pos gap

def separationFactor (B : Box) (axis a b : ℕ) (pos : Bool) : Expr :=
  let span := if axis = 0 then B.hi 5 - B.lo 0 else B.hi 2 - B.lo 1
  signed pos (coordinate B a - coordinate B b) - k (2 * s / span)

def squareFactor (B : Box) (constant : ℚ) (coefficients : List ℚ) : Expr :=
  let F := coefficients.zipIdx.foldl
    (fun E (c,i) => E + k (c * (B.hi i - B.lo i)) * v i) (k constant)
  F * F

theorem squareFactor_nonneg (B : Box) (constant : ℚ) (coefficients : List ℚ)
    (z : ℕ → ℝ) : 0 ≤ (squareFactor B constant coefficients).eval z := by
  simp only [squareFactor,eval_times]
  exact mul_self_nonneg _

end Heilbronn.Ten.SixBoundary.ExactHull
