module

public import Heilbronn.Ten.OneCorner.LowerCentralThreeCaps.CubicData

/-! A lower point, a central point, and one point in each exterior cap. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.LowerCentralThreeCaps

open Cover SignTrace
open CentralPairThreeCaps (Combination)
open TwoLowerSideTop (coordinates physicalPoint)
open Nine.SixBoundary (transpose)

def spec : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 38) && path id == fs

set_option maxRecDepth 32768 in
theorem tree_checked : checkTree spec [] tree = true := by decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem Core.leaf_false (S : Core h c d f Y Z P Q R) (i : Fin 38)
    (hf : AllHold (SFact.Holds V) (path i.val)) : False := by
  fin_cases i
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmm_checked) terminalRTLmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmpm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmpm_checked) terminalRTLmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppmmm_checked) terminalRTLmmmmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmmpmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppmmpmm_checked) terminalRTLmmmmppmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmmpmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppmmpmp_checked) terminalRTLmmmmppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmmppm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppmmppm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppmmppm_checked) terminalRTLmmmmppmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmmppp_checked
    exact S.shared_central_false ht terminalRTLmmmmppmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppmp_checked) terminalRTLmmmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmmppp_checked) terminalRTLmmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmpm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmpm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmpm_checked) terminalRTLmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmmm_checked) terminalRTLmmmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmmp_checked) terminalRTLmmmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmpmmmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmpmmmmm_checked) terminalRTLmmmppmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmpmmmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmpmmmmp_checked) terminalRTLmmmppmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmpmmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmpmmmp_checked) terminalRTLmmmppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmpmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmpmmp_checked) terminalRTLmmmppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmpmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmpmp_checked) terminalRTLmmmppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmppmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmppmmm_checked) terminalRTLmmmppmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmppmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmppmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmppmmp_checked) terminalRTLmmmppmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmppmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmppmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmppmp_checked) terminalRTLmmmppmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppmppp_checked) terminalRTLmmmppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmmppp_checked) terminalRTLmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmm_checked) terminalRTLmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpm_checked) terminalRTLmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmppm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmppm_checked) terminalRTLmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppmmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppmmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppmmm_checked) terminalRTLmmpmpppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppmmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppmmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppmmp_checked) terminalRTLmmpmpppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppmpm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppmpm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppmpm_checked) terminalRTLmmpmpppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppmppm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppmppm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppmppm_checked) terminalRTLmmpmpppmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppmppp_checked) terminalRTLmmpmpppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmpmpppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmpmpppp_checked) terminalRTLmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmppmm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmppmm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmppmm_checked) terminalRTLmmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmppmpm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmppmpm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmppmpm_checked) terminalRTLmmppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmppmppm_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmppmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmppmppm_checked hb)
      (S.factors_nonnegative ht factorsRTLmmppmppm_checked) terminalRTLmmppmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmppmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmppmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmppmppp_checked) terminalRTLmmppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmmppp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTLmmppp_checked) terminalRTLmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLmp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLmp_checked hb)
      (S.factors_nonnegative ht factorsRTLmp_checked) terminalRTLmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTLp_checked
    have hb := S.run_sound ht S.physical_box updatesRTLp_checked
    exact Combination.false_of_check (containsBox_sound outerRTLp_checked hb)
      (S.factors_nonnegative ht factorsRTLp_checked) terminalRTLp_checked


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

theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hlo : 0 < cellCount h c d f X .lower)
    (hc : 0 < cellCount h c d f X .central) (hp : 0 < cellCount h c d f X .right)
    (hq : 0 < cellCount h c d f X .top) (hr : 0 < cellCount h c d f X .left) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  rcases le_total c h with ho | ho
  · obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered ha ho hs hm hlo hc hp hq hr
    exact S.excluded
  · have hm' : (93/2000 : ℝ) ≤ minTriangleArea (config c h f d (transpose ∘ X)) := by
      rwa [minTriangleArea_transpose h c d f X]
    obtain ⟨Y,Z,P,Q,R,S⟩ := exists_core_ordered (X := transpose ∘ X) (anchors_transpose ha) ho
      (fun i => unitSquare_transpose (hs i)) hm'
      ((cellCount_transpose h c d f X .lower).symm ▸ hlo)
      ((cellCount_transpose h c d f X .central).symm ▸ hc)
      ((cellCount_transpose h c d f X .left).symm ▸ hr)
      ((cellCount_transpose h c d f X .top).symm ▸ hq)
      ((cellCount_transpose h c d f X .right).symm ▸ hp)
    exact S.excluded

end Heilbronn.Ten.OneCorner.LowerCentralThreeCaps
