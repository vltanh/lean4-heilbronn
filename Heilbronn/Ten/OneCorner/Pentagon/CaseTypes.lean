module

public import Heilbronn.Ten.OneCorner.Pentagon.Factors
public import Heilbronn.Ten.SignTrace.Interpolation

/-! Labels for the orientation splits, deductions and non-polynomial closures. -/

@[expose] public section

namespace Heilbronn.Ten.OneCorner.Pentagon

open SignTrace

abbrev Split := {t : Bracket //
  t.1 < 10 ∧ t.2.1 < 10 ∧ t.2.2 < 10 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

inductive Implication
  | ray | beyond | containD | containF | ear | lower | cluster | inner | cutD | cutF
  deriving DecidableEq

inductive Derivation
  | implication (target : Bracket) (positive : Bool) (rule : Implication)
  | mesh (labels : MeshLabels) (orientation : Bool)
  | via (rule : Interpolation)

inductive GeometricClosure
  | clustered (hull : Bracket) (center : ℕ) (sector : Bracket) (inner : ℕ × ℕ)
  | four (hull : Bracket) (inner : QuadLabels)
  | cap (hull : Bracket) (inner : ℕ × ℕ)

end Heilbronn.Ten.OneCorner.Pentagon
