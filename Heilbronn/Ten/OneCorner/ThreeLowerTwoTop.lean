module

public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.CaseData
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Replay
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.LocalFactors
public import Heilbronn.Ten.OneCorner.ThreeLowerTwoTop.Setting

/-! Exclusion of the three-lower, two-top count in the one-corner family. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.ThreeLowerTwoTop

open Pentagon Cover SignTrace

def caseSpec : Spec SFact Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs tag => decide (tag < 12) && pathFacts tag == some fs

set_option maxRecDepth 8192 in
theorem rootTrees_checked :
    ∀ i : Fin 4, checkTree caseSpec (rootSigns (topRoots i)) (rootTrees i) = true := by
  decide +kernel

def leafOK (leaf : ℕ) : Bool :=
  match pathFacts leaf with
  | none => false
  | some path =>
    let start := topBaseSigns ++ path
    let steps := trace leaf
    let last := finalSigns start steps
    (contexts start steps).all (fun u => derivationOK u.1 u.2) &&
      match geometricClosure leaf, polynomialFactors leaf with
      | some g, none => geometricOK last g
      | none, some factors => factors.all (factorOK last)
      | _, _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem leaf_checked (leaf : Fin 12) : leafOK leaf.val = true := by
  fin_cases leaf <;> decide +kernel

private theorem roots_of_separation :
    ∀ root : Fin 9, rootWord root 2 ≠ rootWord root 3 → ∃ i : Fin 4, topRoots i = root := by
  decide +kernel

section
variable {h c d f : ℝ} {X Y Z P Q : Point}
local notation "coords" => coordinates h c d f X Y Z P Q
local notation "V" => physicalPoint coords
local notation "D" => ((1,d) : Point)
local notation "F" => ((f,1) : Point)

theorem TopCore.exists_root (S : TopCore h c d f X Y Z P Q) :
    ∃ root : Fin 4, AllHold (SFact.Holds V) (rootSigns (topRoots root)) := by
  have hsep := S.separates
  have pos : 0 < sarea P Q D ∨ 0 < sarea P Q F := by
    rw [sarea_cycle D P Q,sarea_cycle F P Q]
    by_contra! hh
    exact hsep.not_ge (mul_nonneg_of_nonpos_of_nonpos hh.1 hh.2)
  obtain ⟨root,hroot⟩ := S.lower.exists_root (Or.inr pos)
  have hD : OrientHolds (rootWord root 2) (sarea D P Q) := by
    apply Bracket.fact_sound (P := V) (3,8,9) (rootWord root 2)
    exact hroot _ (List.mem_ofFn.mpr ⟨2,rfl⟩)
  have hF : OrientHolds (rootWord root 3) (sarea F P Q) := by
    apply Bracket.fact_sound (P := V) (4,8,9) (rootWord root 3)
    exact hroot _ (List.mem_ofFn.mpr ⟨3,rfl⟩)
  have hne : rootWord root 2 ≠ rootWord root 3 := by
    intro he
    rw [he] at hD
    by_cases hb : rootWord root 3 = true
    · simp only [hb, OrientHolds] at hD hF
      exact hsep.not_ge (mul_nonneg hD.le hF.le)
    · have hb' : rootWord root 3 = false := Bool.eq_false_of_not_eq_true hb
      simp only [hb', OrientHolds] at hD hF
      exact hsep.not_ge (mul_nonneg_of_nonpos_of_nonpos hD.le hF.le)
  obtain ⟨i,rfl⟩ := roots_of_separation root hne
  exact ⟨i,hroot⟩

private theorem TopCore.leaf_false (S : TopCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1)
    (leaf : ℕ) (path : List SFact) (hl : leaf < 12) (he : pathFacts leaf = some path)
    (hp : AllHold (SFact.Holds V) path) : False := by
  have hv := leaf_checked ⟨leaf,hl⟩
  change leafOK leaf = true at hv
  simp only [leafOK,he,Bool.and_eq_true,List.all_eq_true] at hv
  have hb := (S.lower.box_affine huv).1
  have hbase := S.base_signs huv
  have hVia : (contexts (topBaseSigns ++ path) (trace leaf)).all
      (fun p => p.2.checkVia p.1) = true := by
    rw [List.all_eq_true]
    intro p hp
    have h := hv.1 p hp
    obtain ⟨p,d⟩ := p
    cases d <;> first | rfl | exact h
  have hlast := replay_sound (hbase.append hp) hVia (fun p hp => derivation_sound S.lower (hv.1 p hp))
  rcases hg : geometricClosure leaf with _ | g <;> rcases hf : polynomialFactors leaf with _ | fs <;>
    simp only [hg,hf,Bool.false_eq_true, and_false] at hv
  · exact polynomial_false hb hf (fun f hmem => LowerCore.local_factor S.lower huv hlast
      (List.all_eq_true.mp hv.2 f hmem))
  · exact S.lower.geometric_false huv hlast hv.2

theorem TopCore.excluded (S : TopCore h c d f X Y Z P Q) (huv : Y.2 ≤ Y.1) : False := by
  obtain ⟨i,hroot⟩ := S.exists_root
  have b {fs : List SFact} (t : Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ caseSpec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [caseSpec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := caseSpec) (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [caseSpec] at he) ?_ ?_ hroot (rootTrees_checked i)
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.lower.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs tag hf ht
    simp only [caseSpec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact S.leaf_false huv tag fs ht.1 ht.2 hf

end

/-- Three lower points and two points in the top cap force a smaller triangle. -/
theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point}
    (ha : C1Anchors h c d f) (hs : ∀ i, X i ∈ unitSquare)
    (hl : cellCount h c d f X .lower = 3) (ht : cellCount h c d f X .top = 2) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨_,_,_,_,_,_,_,_,_,S,huv⟩ := exists_top_core ha hs hm hl ht
  exact S.excluded huv

end Heilbronn.Ten.OneCorner.ThreeLowerTwoTop
