module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.CubicData
public import Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop.SignData

/-! The one-corner case with two lower points, a central point, and two top-cap points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop

open Cover SignTrace
open CentralPairThreeCaps (Combination)
open LowerCentralThreeCaps (containsBox_sound)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerThreeTop (boxConflict_false)

def tree : Fin 3 → Cover.Tree Pentagon.Split
  | 0 => treeUTT
  | 1 => treeTUT
  | _ => treeTTU

def spec (m : Fin 3) : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 375) && decide (leafMode id = m) && path id == fs

set_option maxRecDepth 65536 in
theorem tree_checked (m : Fin 3) : checkTree (spec m) [] (tree m) = true := by
  fin_cases m <;> decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 3}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem Core.leaf_false (S : Core h c d f Y Z P Q R m) (i : Fin 375)
    (hm : leafMode i.val = m) (hf : AllHold (SFact.Holds V) (path i.val)) : False := by
  subst m
  fin_cases i
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmmmmm_checked) terminalUTTmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmmmp_checked) terminalUTTmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmpmmmm_checked
    exact S.cluster_false ht terminalUTTmmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmmpmmmp_checked) terminalUTTmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmmpmmp_checked) terminalUTTmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmmpmp_checked) terminalUTTmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmmpp_checked
    exact S.cluster_false ht terminalUTTmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmpmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmmpmm_checked) terminalUTTmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmpmp_checked) terminalUTTmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmppmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmppmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmmppmm_checked) terminalUTTmmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmmppmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmmppmp_checked) terminalUTTmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmmppp_checked
    exact S.cluster_false ht terminalUTTmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmpmm_checked) terminalUTTmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmpmpmmmm_checked) terminalUTTmpmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmpmmmp_checked
    exact S.area_conflict_false ht terminalUTTmpmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmpmpmmp_checked) terminalUTTmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmpmpmp_checked) terminalUTTmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpmpp_checked
    exact S.cluster_false ht terminalUTTmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmppm_checked hb)
      (S.factors_nonnegative ht factorsUTTmppm_checked) terminalUTTmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpppmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpppmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTmpppmmm_checked) terminalUTTmpppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpppmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpppmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmpppmmp_checked) terminalUTTmpppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpppmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTmpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTmpppmp_checked hb)
      (S.factors_nonnegative ht factorsUTTmpppmp_checked) terminalUTTmpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTmpppp_checked
    exact S.cluster_false ht terminalUTTmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmm_checked) terminalUTTpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmmmmmm_checked) terminalUTTpmmmpmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmmmmmp_checked) terminalUTTpmmmpmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmmmmp_checked) terminalUTTpmmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmmmp_checked) terminalUTTpmmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmmp_checked) terminalUTTpmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmmp_checked) terminalUTTpmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpmp_checked) terminalUTTpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmmpp_checked) terminalUTTpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmmmmm_checked) terminalUTTpmmpmmmmmmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmmmmp_checked) terminalUTTpmmpmmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmmmp_checked) terminalUTTpmmpmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmmpm_checked) terminalUTTpmmpmmmmmmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmmpp_checked) terminalUTTpmmpmmmmmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmmp_checked) terminalUTTpmmpmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmmp_checked) terminalUTTpmmpmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmmm_checked) terminalUTTpmmpmmmmmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmmp_checked) terminalUTTpmmpmmmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmpm_checked) terminalUTTpmmpmmmmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmppm_checked) terminalUTTpmmpmmmmmmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmpppm_checked) terminalUTTpmmpmmmmmmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpmpppp_checked) terminalUTTpmmpmmmmmmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmmpp_checked) terminalUTTpmmpmmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmpm_checked) terminalUTTpmmpmmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmppm_checked) terminalUTTpmmpmmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmmppp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmmppp_checked) terminalUTTpmmpmmmmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmmp_checked) terminalUTTpmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpmmmmm_checked) terminalUTTpmmpmmmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpmmmmp_checked) terminalUTTpmmpmmmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpmmmp_checked) terminalUTTpmmpmmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpmmp_checked) terminalUTTpmmpmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpmp_checked) terminalUTTpmmpmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmmpp_checked) terminalUTTpmmpmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmmp_checked) terminalUTTpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmmp_checked) terminalUTTpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpmp_checked) terminalUTTpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmmpp_checked) terminalUTTpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmmmmm_checked
    exact S.cluster_false ht terminalUTTpmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmmmmp_checked) terminalUTTpmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmmmp_checked) terminalUTTpmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmmp_checked) terminalUTTpmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmpmmm_checked) terminalUTTpmpmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmpmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmpmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmpmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmpmmpm_checked) terminalUTTpmpmmpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmpmmpp_checked) terminalUTTpmpmmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmmpmp_checked) terminalUTTpmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmmpp_checked
    exact S.cluster_false ht terminalUTTpmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmmm_checked) terminalUTTpmpmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmmpmmm_checked) terminalUTTpmpmpmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmmpmmp_checked) terminalUTTpmpmpmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmmpmp_checked) terminalUTTpmpmpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmmpp_checked) terminalUTTpmpmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmmp_checked) terminalUTTpmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpmp_checked) terminalUTTpmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmpmpp_checked) terminalUTTpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmmm_checked) terminalUTTpmppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmmp_checked) terminalUTTpmppmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmpmmm_checked) terminalUTTpmppmmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmpmmp_checked) terminalUTTpmppmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmpmp_checked) terminalUTTpmppmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmmpp_checked) terminalUTTpmppmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmmp_checked) terminalUTTpmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmmp_checked) terminalUTTpmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmpm_checked
    exact S.cluster_false ht terminalUTTpmppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppmpp_checked) terminalUTTpmppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpmppp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpmppp_checked hb)
      (S.factors_nonnegative ht factorsUTTpmppp_checked) terminalUTTpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmm_checked) terminalUTTppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmmmmmm_checked) terminalUTTppmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmmmmmp_checked) terminalUTTppmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmmmmp_checked) terminalUTTppmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmmmp_checked) terminalUTTppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmmp_checked) terminalUTTppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpmp_checked) terminalUTTppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmmpp_checked) terminalUTTppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmmmmmm_checked) terminalUTTppmpmmmmmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmmmmmp_checked) terminalUTTppmpmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmmmmp_checked) terminalUTTppmpmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmmmp_checked) terminalUTTppmpmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmmp_checked) terminalUTTppmpmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmmp_checked) terminalUTTppmpmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmpmmm_checked) terminalUTTppmpmmmmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmpmmp_checked) terminalUTTppmpmmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmpmp_checked) terminalUTTppmpmmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmmpp_checked) terminalUTTppmpmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmpmm_checked) terminalUTTppmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmpmp_checked) terminalUTTppmpmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmmpp_checked) terminalUTTppmpmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmmp_checked) terminalUTTppmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmmp_checked) terminalUTTppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmpm_checked) terminalUTTppmpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmmpp_checked) terminalUTTppmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpmp_checked) terminalUTTppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppmpp_checked) terminalUTTppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmmmmmm_checked) terminalUTTpppmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmmmmmp_checked) terminalUTTpppmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmmmmp_checked) terminalUTTpppmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmmmp_checked) terminalUTTpppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmmp_checked) terminalUTTpppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmmmmm_checked) terminalUTTpppmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmmmmp_checked) terminalUTTpppmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmmmp_checked) terminalUTTpppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmmpm_checked) terminalUTTpppmmpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmmpp_checked) terminalUTTpppmmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpmp_checked) terminalUTTpppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmmpp_checked) terminalUTTpppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmmmmmm_checked) terminalUTTpppmpmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmmmmmp_checked) terminalUTTpppmpmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmmmmp_checked) terminalUTTpppmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmmmp_checked) terminalUTTpppmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmmp_checked) terminalUTTpppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmmp_checked) terminalUTTpppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpmp_checked) terminalUTTpppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTpppmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTpppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTpppmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTpppmpp_checked) terminalUTTpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmmmmm_checked) terminalUTTppppmmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmmmmp_checked) terminalUTTppppmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmmmp_checked) terminalUTTppppmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmmp_checked) terminalUTTppppmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmpm_checked) terminalUTTppppmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmmpp_checked) terminalUTTppppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmmp_checked) terminalUTTppppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmmp_checked) terminalUTTppppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmmp_checked) terminalUTTppppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppmp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppmp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppmp_checked) terminalUTTppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTTppppp_checked
    have hb := S.run_sound ht S.base_box updatesUTTppppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTTppppp_checked hb)
      (S.factors_nonnegative ht factorsUTTppppp_checked) terminalUTTppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTmmm_checked) terminalTUTmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTmmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTmmpmmmmmm_checked) terminalTUTmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTmmpmmmmmp_checked) terminalTUTmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTmmpmmmmp_checked) terminalTUTmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTmmpmmmp_checked) terminalTUTmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmmp_checked
    exact S.cluster_false ht terminalTUTmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpmp_checked
    exact S.cluster_false ht terminalTUTmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmmpp_checked
    exact S.cluster_false ht terminalTUTmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmpmm_checked hb)
      (S.factors_nonnegative ht factorsTUTmpmm_checked) terminalTUTmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmpmp_checked
    exact S.cluster_false ht terminalTUTmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmppmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTmppmm_checked hb)
      (S.factors_nonnegative ht factorsTUTmppmm_checked) terminalTUTmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmppmp_checked
    exact S.cluster_false ht terminalTUTmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTmppp_checked
    exact S.cluster_false ht terminalTUTmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmm_checked) terminalTUTpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmpmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmpmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmpmmmmmmm_checked) terminalTUTpmmpmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmpmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmpmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmpmmmmmmp_checked) terminalTUTpmmpmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmpmmmmmp_checked) terminalTUTpmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmpmmmmp_checked) terminalTUTpmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmmp_checked
    exact pluckerConflict_false ht terminalTUTpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmmp_checked
    exact S.cluster_false ht terminalTUTpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpmp_checked
    exact S.cluster_false ht terminalTUTpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmmpp_checked) terminalTUTpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmpm_checked hb)
      (S.factors_nonnegative ht factorsTUTpmpm_checked) terminalTUTpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmppmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmppmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTpmppmmmmm_checked) terminalTUTpmppmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmppmmmmp_checked) terminalTUTpmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppmmmp_checked
    exact pluckerConflict_false ht terminalTUTpmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppmmp_checked
    exact S.cluster_false ht terminalTUTpmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppmp_checked
    exact S.cluster_false ht terminalTUTpmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpmppp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpmppp_checked hb)
      (S.factors_nonnegative ht factorsTUTpmppp_checked) terminalTUTpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmmm_checked) terminalTUTppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmmp_checked) terminalTUTppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmmmmmm_checked) terminalTUTppmpmmmmmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmmmmmp_checked) terminalTUTppmpmmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmmmmp_checked) terminalTUTppmpmmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmmmp_checked) terminalTUTppmpmmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmmp_checked) terminalTUTppmpmmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmmp_checked) terminalTUTppmpmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmmmmm_checked) terminalTUTppmpmmmmmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmmmmp_checked) terminalTUTppmpmmmmmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmmmp_checked) terminalTUTppmpmmmmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmmp_checked) terminalTUTppmpmmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmpmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmpmm_checked) terminalTUTppmpmmmmmmpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmpmpm_checked) terminalTUTppmpmmmmmmpmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmpmpp_checked) terminalTUTppmpmmmmmmpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpmpp_checked) terminalTUTppmpmmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmppm_checked) terminalTUTppmpmmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmpppm_checked) terminalTUTppmpmmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmppppm_checked) terminalTUTppmpmmmmmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmmppppp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmmppppp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmmppppp_checked) terminalTUTppmpmmmmmmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpmmm_checked) terminalTUTppmpmmmmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpmmp_checked) terminalTUTppmpmmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpmpm_checked) terminalTUTppmpmmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpmpp_checked) terminalTUTppmpmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmppm_checked) terminalTUTppmpmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpppm_checked) terminalTUTppmpmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmppppm_checked) terminalTUTppmpmmmmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpppppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpppppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpppppm_checked) terminalTUTppmpmmmmmpppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmmpppppp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmmpppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmmpppppp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmmpppppp_checked) terminalTUTppmpmmmmmpppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmmp_checked) terminalTUTppmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmmp_checked) terminalTUTppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmmp_checked) terminalTUTppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpmp_checked) terminalTUTppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppmpp_checked) terminalTUTppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTpppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpppmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTpppmmm_checked) terminalTUTpppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpppmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpppmmp_checked) terminalTUTpppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTpppmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTpppmp_checked hb)
      (S.factors_nonnegative ht factorsTUTpppmp_checked) terminalTUTpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmmmm_checked) terminalTUTppppmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmmmp_checked) terminalTUTppppmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmmpm_checked) terminalTUTppppmmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmmpp_checked) terminalTUTppppmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmpmm_checked) terminalTUTppppmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmpmpm_checked) terminalTUTppppmmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmpmpp_checked) terminalTUTppppmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmppm_checked) terminalTUTppppmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmpppm_checked
    exact S.cluster_false ht terminalTUTppppmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmmpppp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmmpppp_checked) terminalTUTppppmmmmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmmp_checked) terminalTUTppppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmmp_checked) terminalTUTppppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmmp_checked) terminalTUTppppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppmp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppmp_checked) terminalTUTppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTUTppppp_checked
    have hb := S.run_sound ht S.base_box updatesTUTppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTUTppppp_checked hb)
      (S.factors_nonnegative ht factorsTUTppppp_checked) terminalTUTppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmmm_checked) terminalTTUmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmmp_checked) terminalTTUmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmmm_checked) terminalTTUmmpmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmmp_checked) terminalTTUmmpmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpmm_checked) terminalTTUmmpmmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpmpmmm_checked) terminalTTUmmpmmmmmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpmpmmp_checked) terminalTTUmmpmmmmmmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpmpmp_checked) terminalTTUmmpmmmmmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpmpp_checked) terminalTTUmmpmmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmppm_checked) terminalTTUmmpmmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpppm_checked) terminalTTUmmpmmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmmpppp_checked) terminalTTUmmpmmmmmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmpm_checked) terminalTTUmmpmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmppm_checked) terminalTTUmmpmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmpppm_checked) terminalTTUmmpmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmppppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmppppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmppppmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmppppmm_checked) terminalTTUmmpmmmmmppppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmppppmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmppppmp_checked) terminalTTUmmpmmmmmppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmpppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmpppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmpppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmpppppm_checked) terminalTTUmmpmmmmmpppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmppppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmppppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmppppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmppppppm_checked) terminalTTUmmpmmmmmppppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmpppppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmpppppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmpppppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmpppppppm_checked) terminalTTUmmpmmmmmpppppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmmpppppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmmpppppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmmpppppppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmmpppppppp_checked) terminalTTUmmpmmmmmpppppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpmm_checked) terminalTTUmmpmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpmpm_checked) terminalTTUmmpmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpmppm_checked) terminalTTUmmpmmmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpmpppm_checked) terminalTTUmmpmmmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpmpppp_checked) terminalTTUmmpmmmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmmpp_checked) terminalTTUmmpmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmmp_checked) terminalTTUmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmpmmm_checked) terminalTTUmmpmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmpmmp_checked) terminalTTUmmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmpmp_checked) terminalTTUmmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmmpp_checked) terminalTTUmmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpmp_checked) terminalTTUmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmmpp_checked) terminalTTUmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmm_checked) terminalTTUmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmmm_checked) terminalTTUmpmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmmpmm_checked) terminalTTUmpmmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmmpmpm_checked) terminalTTUmpmmpmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmmpmpp_checked) terminalTTUmpmmpmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmmpp_checked) terminalTTUmpmmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpmp_checked) terminalTTUmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmmpp_checked) terminalTTUmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmpmmm_checked) terminalTTUmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmpmmp_checked) terminalTTUmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpmpmp_checked) terminalTTUmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpmpp_checked
    exact S.cluster_false ht terminalTTUmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmmmm_checked) terminalTTUmppmmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmmmp_checked) terminalTTUmppmmmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmmpm_checked) terminalTTUmppmmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmmpp_checked) terminalTTUmppmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmpm_checked) terminalTTUmppmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmppm_checked) terminalTTUmppmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmpppm_checked
    exact S.cluster_false ht terminalTTUmppmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmppppm_checked) terminalTTUmppmmmmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmmppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmmppppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmmppppp_checked) terminalTTUmppmmmmmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmpmm_checked) terminalTTUmppmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmpmpm_checked) terminalTTUmppmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmpmppm_checked
    exact S.cluster_false ht terminalTTUmppmmmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmpmppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmpmppp_checked) terminalTTUmppmmmmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmmpp_checked) terminalTTUmppmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmmp_checked) terminalTTUmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmpmmm_checked) terminalTTUmppmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmpmmp_checked) terminalTTUmppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmpmp_checked) terminalTTUmppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmmpp_checked) terminalTTUmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTUmppmp_checked) terminalTTUmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpppm_checked
    exact S.cluster_false ht terminalTTUmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUmpppp_checked) terminalTTUmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmm_checked) terminalTTUpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmpmmmmm_checked) terminalTTUpmmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmpmmmmp_checked) terminalTTUpmmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpmmmp_checked
    exact S.area_conflict_false ht terminalTTUpmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmpmmp_checked) terminalTTUpmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmpmp_checked) terminalTTUpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmmpp_checked) terminalTTUpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmpmm_checked) terminalTTUpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmpmp_checked) terminalTTUpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmppmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmppmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmppmmmmm_checked) terminalTTUpmmppmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmppmmmmp_checked) terminalTTUpmmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppmmmp_checked
    exact S.area_conflict_false ht terminalTTUpmmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmppmmp_checked) terminalTTUpmmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmppmp_checked) terminalTTUpmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmmppp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmmppp_checked) terminalTTUpmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpmm_checked) terminalTTUpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmpmmmm_checked
    exact S.cluster_false ht terminalTTUpmpmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpmpmmmp_checked) terminalTTUpmpmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpmpmmp_checked) terminalTTUpmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpmpmp_checked) terminalTTUpmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpmpp_checked) terminalTTUpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmppmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpmppmm_checked) terminalTTUpmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmppmp_checked) terminalTTUpmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpppmmmm_checked
    exact S.cluster_false ht terminalTTUpmpppmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpppmmmp_checked) terminalTTUpmpppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpppmmp_checked) terminalTTUpmpppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpppmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpppmp_checked) terminalTTUpmpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUpmpppp_checked) terminalTTUpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmmm_checked) terminalTTUppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmmpmmm_checked) terminalTTUppmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmmpmmp_checked) terminalTTUppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmmpmp_checked) terminalTTUppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmmpp_checked) terminalTTUppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmm_checked) terminalTTUppmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmpmm_checked) terminalTTUppmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmpmp_checked) terminalTTUppmpmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmppm_checked) terminalTTUppmpmmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmpppm_checked) terminalTTUppmpmmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmmpppp_checked) terminalTTUppmpmmmmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmpmm_checked) terminalTTUppmpmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmpmp_checked) terminalTTUppmpmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmppm_checked) terminalTTUppmpmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmpppm_checked) terminalTTUppmpmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmppppm_checked) terminalTTUppmpmmmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmpppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmpppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmpppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmpppppm_checked) terminalTTUppmpmmmmpppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmppppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmppppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmppppppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmppppppm_checked) terminalTTUppmpmmmmppppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmmppppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmmppppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmmppppppp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmmppppppp_checked) terminalTTUppmpmmmmppppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmpm_checked) terminalTTUppmpmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmmpp_checked) terminalTTUppmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmpmm_checked) terminalTTUppmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmpmp_checked) terminalTTUppmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmmpp_checked) terminalTTUppmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpmp_checked) terminalTTUppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppmpp_checked) terminalTTUppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmm_checked) terminalTTUpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmmm_checked) terminalTTUpppmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmmpm_checked) terminalTTUpppmpmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmmppm_checked
    exact S.cluster_false ht terminalTTUpppmpmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmmppp_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmmppp_checked) terminalTTUpppmpmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmpmm_checked) terminalTTUpppmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmpmp_checked) terminalTTUpppmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmmpp_checked) terminalTTUpppmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpmp_checked) terminalTTUpppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUpppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUpppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUpppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUpppmpp_checked) terminalTTUpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmmm_checked) terminalTTUppppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmmpm_checked) terminalTTUppppmmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmmpp_checked) terminalTTUppppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmpmm_checked) terminalTTUppppmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmpmpm_checked) terminalTTUppppmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmpmpp_checked) terminalTTUppppmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmppm_checked) terminalTTUppppmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmpppm_checked
    exact S.cluster_false ht terminalTTUppppmmmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmmpppp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmmpppp_checked) terminalTTUppppmmmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmmp_checked) terminalTTUppppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmpmm_checked) terminalTTUppppmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmpmp_checked) terminalTTUppppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmmpp_checked) terminalTTUppppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmpm_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmpm_checked) terminalTTUppppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppmpp_checked) terminalTTUppppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTUppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTUppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTUppppp_checked hb)
      (S.factors_nonnegative ht factorsTTUppppp_checked) terminalTTUppppp_checked


theorem Core.excluded (S : Core h c d f Y Z P Q R m) : False := by
  have b {fs : List SFact} (t : Pentagon.Split) (sg : Bool) (hs : OrientHolds sg (t.val.eval V)) :
      ∃ br ∈ (spec m).branches fs t, AllHold (SFact.Holds V) br := by
    refine ⟨[t.val.fact sg],by cases sg <;> simp [spec],?_⟩
    intro p hp
    obtain rfl : p = t.val.fact sg := List.mem_singleton.mp hp
    exact Bracket.fact_intro t.val sg hs
  apply checkTree_sound (σ := spec m) (Holds := SFact.Holds V)
    (z := fun _ => (0 : ℝ)) (fun _ => ⟨le_rfl,zero_le_one⟩)
    (fun _ _ _ he => by simp [spec] at he) ?_ ?_ (by simp [AllHold]) (tree_checked m)
  · intro fs t _
    obtain ⟨hi,hj,hk,hij,hjk,hik⟩ := t.property
    rcases lt_or_gt_of_ne (S.domain.nonzero hi hj hk hij hjk hik) with h | h
    · exact b t false h
    · exact b t true h
  · intro fs id hf ht
    simp only [spec,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
    exact S.leaf_false ⟨id,ht.1.1⟩ ht.1.2 (ht.2.symm ▸ hf)

end

theorem minTriangleArea_lt {h c d f : ℝ} {X : Fin 5 → Point} (ha : C1Anchors h c d f)
    (hs : ∀ i, X i ∈ unitSquare) (hl : 2 ≤ cellCount h c d f X .lower)
    (hc : 0 < cellCount h c d f X .central) (ht : 2 ≤ cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨h',c',d',f',Y,Z,P,Q,R,m,S⟩ := exists_core ha hs hm hl hc ht
  exact S.excluded

end Heilbronn.Ten.OneCorner.TwoLowerCentralTwoTop
