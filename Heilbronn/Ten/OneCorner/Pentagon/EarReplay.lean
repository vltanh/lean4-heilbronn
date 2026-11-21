module

public import Heilbronn.Ten.OneCorner.Pentagon.EarFactors
public import Heilbronn.Ten.OneCorner.Pentagon.FactorGeometry

/-! Checking the actual interior witnesses for each affine ear factor. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace Cert.Expr

def EarSlack.anchorTriple : EarSlack → Bracket
  | .HDF1_dmax | .HDF_fmin | .HDF_dmax => (1,3,4)
  | .CDF1_fmax | .CDF_dmin | .CDF_fmax => (2,3,4)
  | .HCD_dmin => (1,2,3)
  | .HCF_fmin => (1,2,4)

def EarSlack.single : EarSlack → Bool
  | .HDF1_dmax | .CDF1_fmax => true
  | _ => false

def earOK (tb : List SFact) (e : EarSlack) : Bool :=
  let t := e.anchorTriple
  if e.single then triangleInside tb t true 8 || triangleInside tb t true 9
  else triangleInside tb t true 8 && triangleInside tb t true 9

private theorem ccw_checked {p : ℕ → Point} {tb : List SFact} {t : Bracket} {i : ℕ}
    (ht : AllHold (SFact.Holds p) tb) (hc : triangleInside tb t true i = true) :
    InTriangle (p i) (p t.1) (p t.2.1) (p t.2.2) := by
  simp only [triangleInside,Bool.and_eq_true] at hc
  exact ⟨hasSign_sound ht hc.1.1,hasSign_sound ht hc.1.2,hasSign_sound ht hc.2⟩

theorem LowerCore.ear_checked {h c d f : ℝ} {X Y Z P Q : Point} (S : LowerCore h c d f X Y Z P Q)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) tb)
    (hb : Box (coordinates h c d f X Y Z P Q)) {e : EarSlack}
    (hc : earOK tb e = true) : 0 ≤ (Factor.expr (.ear e)).eval (unitCoordinates (coordinates h c d f X Y Z P Q)) := by
  apply S.ear_nonnegative hb
  cases e <;> simp only [earOK,EarSlack.anchorTriple,EarSlack.single,Bool.false_eq_true,ite_true,ite_false,
    Bool.and_eq_true,Bool.or_eq_true] at hc
  all_goals exact hc.imp (ccw_checked ht) (ccw_checked ht)

theorem Core.ear_checked {h c d f : ℝ} {X Y Z P Q : Point} (S : Core h c d f X Y Z P Q)
    {tb : List SFact} (ht : AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) tb)
    (hb : Box (coordinates h c d f X Y Z P Q)) {e : EarSlack}
    (hc : earOK tb e = true) : 0 ≤ (Factor.expr (.ear e)).eval (unitCoordinates (coordinates h c d f X Y Z P Q)) :=
  S.lowerCore.ear_checked ht hb hc

end Heilbronn.Ten.OneCorner.Pentagon
