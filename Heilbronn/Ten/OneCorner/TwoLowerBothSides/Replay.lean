module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Capacity
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Mesh
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.InitialSigns

/-! The checked combination of Plücker, mesh, and capacity deductions. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Pentagon (meshFacts)
open TwoLowerSideTop (coordinates physicalPoint)
open Cover SignTrace

def stepFacts (m : Model) (tb : List SFact) : Step → Option (List SFact)
  | .plucker p f =>
    if p.infer tb == some f then some [f] else none
  | .mesh l sg =>
    if meshOK tb l sg then some (meshFacts l sg) else none
  | .capacity c =>
    if capacityOK m tb c then some [c.target] else none

def replay (m : Model) (tb : List SFact) : List Step → Option (List SFact)
  | [] => some tb
  | s::ss => do
    let fs ← stepFacts m tb s
    replay m (fs ++ tb) ss

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem Core.step_sound (S : Core h c d f Y Z P Q R m) {tb fs : List SFact} {s : Step}
    (ht : AllHold (SFact.Holds V) tb) (hc : stepFacts m tb s = some fs) :
    AllHold (SFact.Holds V) fs := by
  cases s with
  | plucker p f =>
    simp only [stepFacts,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨h,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact Plucker.infer_sound ht (beq_iff_eq.mp h)
  | mesh l sg =>
    simp only [stepFacts,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨h,rfl⟩ := hc
    exact S.mesh_facts ht h
  | capacity c =>
    simp only [stepFacts,Option.ite_none_right_eq_some,Option.some.injEq] at hc
    obtain ⟨h,rfl⟩ := hc
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact S.capacity_sound ht h

theorem Core.replay_sound (S : Core h c d f Y Z P Q R m) {tb done : List SFact} {steps : List Step}
    (ht : AllHold (SFact.Holds V) tb) (hc : replay m tb steps = some done) :
    AllHold (SFact.Holds V) done := by
  induction steps generalizing tb with
  | nil =>
    change some tb = some done at hc
    obtain rfl := Option.some.inj hc
    exact ht
  | cons s ss ih =>
    unfold replay at hc
    cases h : stepFacts m tb s with
    | none => simp [h] at hc
    | some fs =>
      simp only [h] at hc
      exact ih ((S.step_sound ht h).append ht) hc

end

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
