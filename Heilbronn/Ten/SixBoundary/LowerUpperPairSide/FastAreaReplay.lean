module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.OneCorner.TopTriple.FastPolynomials

/-! The same determinant ledger with integer comparisons in its polynomial steps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay

open Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause references)
open OneCorner.LowerCentralSidePair (Endpoint areaVars)
open OneCorner.TopTriple (fastScalarCut fastScalarCut_eq)

def checkStep (tb : List SFact) (rs : List Clause) (known : List Endpoint) (s : Step) : Bool :=
  match s with
  | .support .. => s.check tb rs known
  | .regular r =>
    match r.rule with
    | .barycentric _ => r.check tb rs known
    | .polynomial j =>
      match references known r.premises, rs[j]? with
      | some fs, some c => c.all (fun p => fastScalarCut p fs r.bound)
      | _, _ => false

theorem checkStep_eq (tb : List SFact) (rs : List Clause) (known : List Endpoint) (s : Step) :
    checkStep tb rs known s = s.check tb rs known := by
  rcases s with r | r
  · rcases hr : r.rule with j | b
    · cases hf : references known r.premises <;> cases hc : rs[j]? <;>
        simp [checkStep,hr,AreaReplay.Step.check,UpperPairSidePair.ScalarTrace.Step.check,hf,hc,fastScalarCut_eq]
    · simp only [checkStep,hr,AreaReplay.Step.check]
  · rfl

def replayFast (tb : List SFact) (rs : List Clause) (known : List Endpoint) :
    List Step → Option (List Endpoint)
  | [] => some known
  | s::ss => if checkStep tb rs known s then replayFast tb rs (s.bound::known) ss else none

theorem replayFast_eq (tb : List SFact) (rs : List Clause) (known : List Endpoint) (steps : List Step) :
    replayFast tb rs known steps = replay tb rs known steps := by
  induction steps generalizing known with
  | nil => rfl
  | cons s ss ih => simp [replayFast,replay,checkStep_eq,ih]

theorem replayFast_sound {tb : List SFact} {rs : List Clause} {known out : List Endpoint}
    {steps : List Step} {V : ℕ → Point} (ht : AllHold (SFact.Holds V) tb)
    (hx : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hr : ∀ c ∈ rs, c.Holds (areaVars V)) (hb : ∀ e ∈ known, e.Holds (areaVars V))
    (h : replayFast tb rs known steps = some out) : ∀ e ∈ out, e.Holds (areaVars V) := by
  rw [replayFast_eq] at h
  exact replay_sound ht hx hr hb h

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
