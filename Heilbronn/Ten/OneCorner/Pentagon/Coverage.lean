module

public import Heilbronn.Ten.OneCorner.Pentagon.CaseData
public import Heilbronn.Ten.OneCorner.Pentagon.LineRoots

/-! The 33 binary splits assign every configuration to a literal leaf. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.Pentagon

open Cover SignTrace

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 42) && pathFacts tag == some fs

set_option maxRecDepth 8192 in
theorem rootTrees_checked : ∀ root : Fin 9, checkTree caseSpec (rootSigns root) (rootTree root) = true := by
  decide +kernel

/-- Once the geometry proves each terminal leaf, the checked orientation tree needs no
further case hypotheses. -/
theorem Core.excluded_of_leaves {h c d f : ℝ} {X Y Z P Q : Point} (S : Core h c d f X Y Z P Q)
    (leaves : ∀ leaf fs, leaf < 42 → pathFacts leaf = some fs →
      AllHold (SFact.Holds (physicalPoint (coordinates h c d f X Y Z P Q))) fs → False) : False := by
  let V := physicalPoint (coordinates h c d f X Y Z P Q)
  obtain ⟨root,hroot⟩ := S.exists_root
  have b {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ caseSpec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [caseSpec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := caseSpec) (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [caseSpec] at he) ?_ ?_ hroot (rootTrees_checked root)
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs tag hf ht
    simp only [caseSpec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact leaves tag fs ht.1 ht.2 hf

end Heilbronn.Ten.OneCorner.Pentagon
