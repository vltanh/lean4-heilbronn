module

public import Heilbronn.Ten.OneCorner.LowerCentralSidePairTop.CubicData

/-! A lower point, a central point, a right-side pair, and a top point. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralSidePairTop

open Cover SignTrace
open CentralPairThreeCaps (Combination)
open LowerCentralThreeCaps (containsBox_sound)
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

def spec : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 35) && path id == fs

set_option maxRecDepth 32768 in
theorem tree_checked : checkTree spec [] tree = true := by decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem Core.leaf_false (S : Core h c d f Y Z P Q R) (i : Fin 35)
    (hf : AllHold (SFact.Holds V) (path i.val)) : False := by
  fin_cases i
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmmmmmm_checked) terminalRRTmmmmmmmmmmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmmp_checked) terminalRRTmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmpm_checked) terminalRRTmmmmmmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmmmmpp_checked) terminalRRTmmmmmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmmp_checked
    exact S.cluster_false ht terminalRRTmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmmp_checked
    exact S.mesh_end_false ht terminalRRTmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmmp_checked) terminalRRTmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmm_checked) terminalRRTmmmmmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmmm_checked) terminalRRTmmmmmmpmmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmmpmmm_checked) terminalRRTmmmmmmpmmmpmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmmpmmp_checked) terminalRRTmmmmmmpmmmpmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmmpmp_checked) terminalRRTmmmmmmpmmmpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmmpp_checked) terminalRRTmmmmmmpmmmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmmp_checked) terminalRRTmmmmmmpmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpmp_checked) terminalRRTmmmmmmpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpmmmpp_checked) terminalRRTmmmmmmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmmp_checked
    exact S.cluster_false ht terminalRRTmmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpmp_checked
    exact S.mesh_end_false ht terminalRRTmmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmmpp_checked) terminalRRTmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmpmmm_checked) terminalRRTmmmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmpmmp_checked) terminalRRTmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmpmp_checked) terminalRRTmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmppm_checked) terminalRRTmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmmppp_checked) terminalRRTmmmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmmp_checked) terminalRRTmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmmp_checked) terminalRRTmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmmp_checked) terminalRRTmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTmp_checked
    have hb := S.run_sound ht S.base_box updatesRRTmp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTmp_checked hb)
      (S.factors_nonnegative ht factorsRRTmp_checked) terminalRRTmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTpm_checked
    have hb := S.run_sound ht S.base_box updatesRRTpm_checked
    exact Combination.false_of_check (containsBox_sound outerRRTpm_checked hb)
      (S.factors_nonnegative ht factorsRRTpm_checked) terminalRRTpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRRTpp_checked
    have hb := S.run_sound ht S.base_box updatesRRTpp_checked
    exact Combination.false_of_check (containsBox_sound outerRRTpp_checked hb)
      (S.factors_nonnegative ht factorsRRTpp_checked) terminalRRTpp_checked


theorem Core.excluded (S : Core h c d f Y Z P Q R) : False := by
  have b {fs : List SFact} (t : Pentagon.Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ spec.branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [spec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := spec) (Holds := SFact.Holds V)
    (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [spec] at he) ?_ ?_ (by simp [AllHold]) tree_checked
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.domain.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs id hf ht
    simp only [spec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact S.leaf_false ⟨id,ht.1⟩ (ht.2.symm ▸ hf)

end

theorem minTriangleArea_lt_of_right {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hlo : 0 < cellCount h c d f X .lower)
    (hc : 0 < cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .right)
    (hr : 0 < cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core ha hs hm hlo hc hp hr
  exact S.excluded

theorem minTriangleArea_lt_of_left {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hlo : 0 < cellCount h c d f X .lower)
    (hc : 0 < cellCount h c d f X .central) (hp : 2 ≤ cellCount h c d f X .left)
    (hr : 0 < cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  rw [← minTriangleArea_transpose h c d f X]
  exact minTriangleArea_lt_of_right (X := transpose ∘ X) (anchors_transpose ha)
    (fun i => unitSquare_transpose (hs i))
    ((cellCount_transpose h c d f X .lower).symm ▸ hlo)
    ((cellCount_transpose h c d f X .central).symm ▸ hc)
    ((cellCount_transpose h c d f X .left).symm ▸ hp)
    ((cellCount_transpose h c d f X .top).symm ▸ hr)

end Heilbronn.Ten.OneCorner.LowerCentralSidePairTop
