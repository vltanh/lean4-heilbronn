module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.PentagonRelations
public import Heilbronn.Ten.OneCorner.LowerCentralSidePair.SupportSteps

/-! Scalar updates with the dedicated three-area support inequality rule. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay

open Cover SignTrace
open UpperPairSidePair.ScalarTrace (Clause references references_sound)
open OneCorner.LowerCentralSidePair (Endpoint SupportStep areaVars scalarBox scalarBox_sound)

inductive Step where
  | regular (step : UpperPairSidePair.ScalarTrace.Step)
  | support (relation : ℕ) (test : SupportStep) (premises : List ℕ) (bound : Endpoint)

def Step.bound : Step → Endpoint
  | .regular step => step.bound
  | .support _ _ _ e => e

def Step.check (tb : List SFact) (rs : List Clause) (known : List Endpoint) : Step → Bool
  | .regular step => step.check tb rs known
  | .support i r ids e =>
    match references known ids with
    | none => false
    | some fs => rs[i]? == some [r.polynomial] && r.endpoint (scalarBox fs) e

theorem Step.sound {tb : List SFact} {rs : List Clause} {known : List Endpoint}
    {s : Step} {V : ℕ → Point} (ht : AllHold (SFact.Holds V) tb)
    (hx : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hr : ∀ c ∈ rs, c.Holds (areaVars V)) (hk : ∀ b ∈ known, b.Holds (areaVars V))
    (h : s.check tb rs known = true) : s.bound.Holds (areaVars V) := by
  cases s with
  | regular step => exact UpperPairSidePair.ScalarTrace.Step.sound ht hx hr hk h
  | support i r ids e =>
    cases hc : references known ids with
    | none => simp [Step.check,hc] at h
    | some fs =>
      simp only [Step.check,hc,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨p,hp,hn⟩ := hr _ (List.mem_of_getElem? h.1)
      have he : p = r.polynomial := List.mem_singleton.mp hp
      rw [he] at hn
      have hb := scalarBox_sound hx (fun f hf => hk f (references_sound hc f hf))
      exact SupportStep.endpoint_sound hb (fun i => (hx i).1) hn h.2

def replay (tb : List SFact) (rs : List Clause) (known : List Endpoint) : List Step → Option (List Endpoint)
  | [] => some known
  | s::ss => if s.check tb rs known then replay tb rs (s.bound::known) ss else none

theorem replay_sound {tb : List SFact} {rs : List Clause} {known out : List Endpoint}
    {steps : List Step} {V : ℕ → Point} (ht : AllHold (SFact.Holds V) tb)
    (hx : ∀ i, 0 ≤ areaVars V i ∧ areaVars V i ≤ 1)
    (hr : ∀ c ∈ rs, c.Holds (areaVars V)) (hb : ∀ e ∈ known, e.Holds (areaVars V))
    (h : replay tb rs known steps = some out) : ∀ e ∈ out, e.Holds (areaVars V) := by
  induction steps generalizing known with
  | nil =>
    have he : known = out := Option.some.inj h
    rw [← he]
    exact hb
  | cons s ss ih =>
    simp only [replay] at h
    split_ifs at h with hs
    apply ih ?_ h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Step.sound ht hx hr hb hs
    · exact hb f hf

end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
