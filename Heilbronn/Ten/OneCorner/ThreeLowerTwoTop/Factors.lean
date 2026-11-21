module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors

/-! Extra triangle-occupancy factors for the exterior top-cap pair. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cert Expr

inductive TopFactor
  | common (f : Factor)
  | top (vertical projected : Bool) (r : ℕ) (inside : List ℕ)

def TopFactor.expr : TopFactor → Expr
  | .common f => f.expr
  | .top vertical projected r ps =>
    let (x,y) := pointExpr r
    let d := coordinateExpr 2
    let f := coordinateExpr 3
    let drop := if vertical then y-d else x-f
    let width := if vertical then k 1-f else k 1-d
    (if projected then width*drop else drop)-k (triangleCost ps.length)

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
