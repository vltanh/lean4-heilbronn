module

public import Heilbronn.Ten.Certificate

/-! Coordinate boxes and factors in the fixed two-lower side-cap rows. -/

@[expose] public section

namespace Heilbronn.Ten.SixBoundary.TwoLowerSide

open Cert Cert.Expr

/-- The central box and the two mixed boxes of the lower support pair. -/
inductive Box
  | central | mixed | narrow
  deriving DecidableEq

def Box.rho : Box → ℚ
  | .central => 897/1000
  | .mixed => 1510413/1780000
  | .narrow => 91977/100000

def Box.lower : Box → List ℚ
  | .central => [1037/10000, 1037/10000, 897/1000, 1037/10000, 1037/10000, 897/1000,
      1026441/8963000, 1026441/8963000, 1026441/8963000, 1026441/8963000,
      930/8963, 930/8963, 930/8963, 930/8963]
  | .mixed => [93/721, 279/1000, 1510413/1780000, 93/721, 279/1000, 1510413/1780000,
      67053/628000, 93/500, 118947/721000, 37851/314000,
      67053/628000, 93/721, 67053/628000, 93/721]
  | .narrow => [3/23, 287/1000, 91977/100000, 3/23, 287/1000, 91977/100000,
      2139/20000, 9/23, 3861/23000, 1209/10000,
      2139/20000, 3/23, 2139/20000, 3/23]

def Box.upper : Box → List ℚ
  | .central => [6143/20000, 6143/20000, 1, 907/1000, 907/1000, 1,
      407/500, 407/500, 407/500, 407/500, 1, 1, 1, 1]
  | .mixed => [6143/20000, 4283/6143, 1, 907/1000, 907/1000, 1,
      1570201/3071500, 1570201/2141500, 407/500, 407/500, 1, 1, 1, 1]
  | .narrow => [6143/20000, 297/500, 1, 907/1000, 907/1000, 1,
      51/125, 68/99, 407/500, 407/500, 1, 1, 1, 1]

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

end Heilbronn.Ten.SixBoundary.TwoLowerSide
