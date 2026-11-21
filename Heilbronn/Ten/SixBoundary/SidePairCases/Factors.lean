module

public import Heilbronn.Ten.Certificate

/-! Coordinate boxes and nonnegative factors for the two side-pair exclusions. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.SidePairCases

open Cert Cert.Expr

inductive Mode
  | opposite | top

/-- The opposite-cap case uses only the coordinates of Q and S. -/
def Mode.lower : Mode → List ℚ
  | .opposite => [1037/10000,1037/10000,3720/8963,13857/17926,3720/8963,13857/17926,
      0,0,4553559/8963000,930/8963,0,0,930/8963,7762059/8963000]
  | .top => [1037/10000,1037/10000,135501/250000,13857/17926,1037/10000,13857/17926,
      930/8963,930/8963,158751/250000,930/8963,158751/250000,930/8963,1967/10000,7762059/8963000]

def Mode.upper : Mode → List ℚ
  | .opposite => [907/1000,907/1000,628/907,907/1000,907/1000,814/907]
  | .top => [8033/8963,8033/8963,5532323/8033000,8033/8963,8033/8963]

def Mode.lo (B : Mode) (i : ℕ) : ℚ := B.lower[i]?.getD 0
def Mode.hi (B : Mode) (i : ℕ) : ℚ := B.upper[i]?.getD 1

/-- Physical coordinates, expressed on the unit cube for the certificate. -/
def coordinate (B : Mode) (i : ℕ) : Expr := k (B.lo i) + k (B.hi i - B.lo i) * v i

def boxFactor (B : Mode) (i : ℕ) : Expr :=
  if i % 2 = 0 then coordinate B (i/2) - k (B.lo (i/2))
  else k (B.hi (i/2)) - coordinate B (i/2)

/-- The point order is that of `sixConfig`. -/
def point (B : Mode) (i : ℕ) : Expr × Expr :=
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

def determinant (B : Mode) (i j l : ℕ) : Expr :=
  esarea (point B i) (point B j) (point B l)

abbrev s : ℚ := 93/1000

def signed (pos : Bool) (E : Expr) : Expr := if pos then E else 0 - E

def triangleFactor (B : Mode) (i j l : ℕ) (pos : Bool) (cost : ℚ) : Expr :=
  signed pos (determinant B i j l) - k (cost*s)

def quadFactor (B : Mode) (i j l m : ℕ) (cost : ℚ) : Expr :=
  determinant B i j l + determinant B i l m - k (cost*s)

/-- The support cost in the square for a cyclic convex pentagon. -/
def pentagonFactor (B : Mode) (i j l m : ℕ) : Expr :=
  determinant B i l m - k (11*s) * (determinant B i j m - determinant B i j l)

end Heilbronn.Ten.SixBoundary.SidePairCases
