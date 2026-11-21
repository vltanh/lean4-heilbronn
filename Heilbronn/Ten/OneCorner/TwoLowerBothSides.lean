module

public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.Replay
public import Heilbronn.Ten.OneCorner.TwoLowerBothSides.LocalFactors

/-! The C1 placement with two lower points, a central point, and both side caps. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerBothSides

open Cover SignTrace
open Pentagon (Split)
open TwoLowerSideTop (coordinates physicalPoint)

def caseSpec (m : Model) : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 22 ∧ modelAt tag = m) && pathFacts tag == some fs

set_option maxRecDepth 16384 in
theorem rootTrees_checked (m : Model) : checkTree (caseSpec m) [] (rootTree m) = true := by
  cases m <;> decide +kernel

def terminalOK (l : ℕ) (tb : List SFact) : Bool :=
  match meshClosure l with
  | some (labels,sg) => meshConflictOK tb labels sg
  | none =>
    (updates l).all (updateOK (modelAt l) tb) &&
    enlargeOK (modelAt l) (updates l) (boundsAt l) &&
    (factorsAt l).all (factorOK (modelAt l) tb)

def leafOK (l : ℕ) : Bool :=
  match pathFacts l with
  | none => false
  | some path =>
    let m := modelAt l
    match replay m (initial m ++ path) (trace l) with
    | none => false
    | some tb => terminalOK l tb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem leaf_checked (l : Fin 22) : leafOK l.val = true := by
  fin_cases l <;> decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Model}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

private theorem Core.leaf_false (S : Core h c d f Y Z P Q R m) (l : ℕ) (path : List SFact)
    (hl : l < 22) (hm : modelAt l = m) (hp : pathFacts l = some path)
    (hs : AllHold (SFact.Holds V) path) : False := by
  have hc := leaf_checked ⟨l,hl⟩
  change leafOK l = true at hc
  simp only [leafOK,hp,hm] at hc
  cases hr : replay m (initial m ++ path) (trace l) with
  | none => simp [hr] at hc
  | some tb =>
    simp only [hr] at hc
    have hfinal := S.replay_sound (S.initial_signs.append hs) hr
    rcases hg : meshClosure l with _ | ⟨labels,sg⟩
    · have h := hc
      simp only [terminalOK,hg,hm,Bool.and_eq_true] at h
      have hb := S.enlarged_box hfinal h.1.1 h.1.2 (boundsAt_tail l)
      apply polynomial_false l hb _ hg hl
      intro f hf
      rw [hm]
      exact S.factor_nonnegative hb (widthAt l) hfinal (List.all_eq_true.mp h.2 f hf)
    · simp only [terminalOK,hg] at hc
      exact S.mesh_conflict hfinal hc

theorem Core.excluded (S : Core h c d f Y Z P Q R m) : False := by
  let spec := caseSpec m
  have b {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ spec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [spec,caseSpec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := spec) (Holds := SFact.Holds V) (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [spec,caseSpec] at he) ?_ ?_ (by simp [AllHold]) (rootTrees_checked m)
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.toLowerFrame.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs tag hf ht
    simp only [spec,caseSpec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact S.leaf_false tag fs ht.1.1 ht.1.2 ht.2 hf

end

theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hlow : 1 < cellCount h c d f X .lower) (hr : 0 < cellCount h c d f X .right)
    (hl : 0 < cellCount h c d f X .left) (hc : 0 < cellCount h c d f X .central) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨h,c,d,f,Y,Z,P,Q,R,m,S⟩ := exists_core ha hs hm hlow hr hl hc
  exact S.excluded

end Heilbronn.Ten.OneCorner.TwoLowerBothSides
