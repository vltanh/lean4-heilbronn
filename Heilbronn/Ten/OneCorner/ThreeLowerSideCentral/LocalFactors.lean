module

public import Heilbronn.Ten.OneCorner.ThreeLowerSideCentral.QuadCost

/-! Occupancy factors specialized to the side-cap and central-point catalogue. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerSideCentral

open Pentagon ThreeLowerSide Cover SignTrace Cert Expr

def factorOK (p q : Location) (tb : List SFact) : SideFactor → Bool
  | .base (.common (.quad labels sg ps)) =>
    quadFourOK tb labels sg ps || areaQuadOK tb labels sg ps
  | .base (.common (.ear e)) => earOK tb e
  | f => f.ok p q tb

theorem factor_nonnegative {h c d f : ℝ} {X Y Z P Q : Point} {p q : Location}
    (S : Frame h c d f X Y Z P Q p q) (huv : Y.2 ≤ Y.1)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) tb)
    {factor : SideFactor} (hf : factorOK p q tb factor = true) :
    0 ≤ factor.expr.eval (unitCoordinates (coordinates h c d f X Y Z P Q)) := by
  cases factor with
  | side slack r => exact S.factor_nonnegative huv ht hf
  | base f =>
    cases f with
    | top v projected r ps => exact S.factor_nonnegative huv ht hf
    | common f =>
      cases f
      case quad q sg ps =>
        simp only [factorOK,Bool.or_eq_true] at hf
        rcases hf with h | h
        · exact quad_four_checked S.lower ht h
        · exact S.lower.quad_checked ht h
      case ear e => exact S.lower.ear_checked ht (S.lower.box_affine huv).1 hf
      all_goals exact S.factor_nonnegative huv ht hf

end Heilbronn.Ten.OneCorner.ThreeLowerSideCentral
