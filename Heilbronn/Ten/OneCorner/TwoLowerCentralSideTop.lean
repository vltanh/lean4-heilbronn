module

public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.CubicData
public import Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop.SignData

/-! The one-corner case with two lower points and one point each in the center, top, and one side. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop

open Cover SignTrace
open CentralPairThreeCaps (Combination)
open LowerCentralThreeCaps (containsBox_sound)
open TwoLowerSideTop (coordinates physicalPoint)
open TwoLowerCentralTwoTop (pluckerConflict_false)

def tree : Fin 6 → Cover.Tree Pentagon.Split
  | 0 => treeURT
  | 1 => treeRUT
  | 2 => treeRTU
  | 3 => treeUTL
  | 4 => treeTUL
  | _ => treeTLU

def spec (m : Fin 6) : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 211) && decide (leafMode id = m) && path id == fs

set_option maxRecDepth 65536 in
theorem tree_checked (m : Fin 6) : checkTree (spec m) [] (tree m) = true := by
  fin_cases m <;> decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point} {m : Fin 6}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem Core.leaf_false (S : Core h c d f Y Z P Q R m) (i : Fin 211)
    (hm : leafMode i.val = m) (hf : AllHold (SFact.Holds V) (path i.val)) : False := by
  subst m
  fin_cases i
  · have ht := S.replay (S.initial_signs.append hf) traceURT_checked
    have hb := S.run_sound ht S.base_box updatesURT_checked
    exact Combination.false_of_check (containsBox_sound outerURT_checked hb)
      (S.factors_nonnegative ht factorsURT_checked) terminalURT_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmm_checked) terminalRUTmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmm_checked) terminalRUTmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpmm_checked) terminalRUTmmpmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmpm_checked
    exact S.central_endpoint_false ht terminalRUTmmpmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpmppm_checked) terminalRUTmmpmmmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpmpppm_checked) terminalRUTmmpmmmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmppppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpmppppm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpmppppm_checked) terminalRUTmmpmmmmpmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpmppppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpmppppp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpmppppp_checked) terminalRUTmmpmmmmpmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmmpp_checked) terminalRUTmmpmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmmp_checked) terminalRUTmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmmmm_checked) terminalRUTmmpmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmmmp_checked) terminalRUTmmpmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmmp_checked) terminalRUTmmpmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmpmm_checked) terminalRUTmmpmmpmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmpmpm_checked
    exact S.central_endpoint_false ht terminalRUTmmpmmpmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmpmppm_checked) terminalRUTmmpmmpmmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmpmppp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmpmppp_checked) terminalRUTmmpmmpmmmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmmpp_checked) terminalRUTmmpmmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmmp_checked) terminalRUTmmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpmp_checked) terminalRUTmmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmmmm_checked) terminalRUTmmpmmppmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmmmpm_checked
    exact S.central_endpoint_false ht terminalRUTmmpmmppmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmmmppm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmmmppm_checked) terminalRUTmmpmmppmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmmmppp_checked) terminalRUTmmpmmppmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmmp_checked) terminalRUTmmpmmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmpm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmpm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmpm_checked) terminalRUTmmpmmppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmppmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmppmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmppmpp_checked) terminalRUTmmpmmppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpppmm_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpppmm_checked) terminalRUTmmpmmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpppmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpppmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpppmp_checked) terminalRUTmmpmmpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmmpppp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmmpppp_checked) terminalRUTmmpmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpmp_checked) terminalRUTmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTmmpp_checked) terminalRUTmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTmp_checked hb)
      (S.factors_nonnegative ht factorsRUTmp_checked) terminalRUTmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmm_checked
    exact S.cluster_false ht terminalRUTpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmpmm_checked) terminalRUTpmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmpmp_checked) terminalRUTpmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmppmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmppmmm_checked) terminalRUTpmmmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmppmmpm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmppmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmppmmpm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmppmmpm_checked) terminalRUTpmmmppmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmppmmpp_checked) terminalRUTpmmmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmppmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmppmp_checked) terminalRUTpmmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmmppp_checked) terminalRUTpmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmm_checked
    exact S.cluster_false ht terminalRUTpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmpm_checked) terminalRUTpmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmppm_checked) terminalRUTpmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmpppmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmpppmm_checked) terminalRUTpmmpmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmpppmpm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmpppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmpppmpm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmpppmpm_checked) terminalRUTpmmpmpppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmpppmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmpppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmpppmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmpppmpp_checked) terminalRUTpmmpmpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpmpppp_checked) terminalRUTpmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmmpp_checked) terminalRUTpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmm_checked) terminalRUTpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpmmmmm_checked) terminalRUTpmpmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpmmmmp_checked) terminalRUTpmpmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpmmmp_checked) terminalRUTpmpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpmmp_checked) terminalRUTpmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpmp_checked) terminalRUTpmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmppmmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmppmmm_checked) terminalRUTpmpmmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmppmmpm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmppmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmppmmpm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmppmmpm_checked) terminalRUTpmpmmppmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmppmmpp_checked) terminalRUTpmpmmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmppmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmppmp_checked) terminalRUTpmpmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpppmm_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpppmm_checked) terminalRUTpmpmmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpppmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpppmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpppmp_checked) terminalRUTpmpmmpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmmpppp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmmpppp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmmpppp_checked) terminalRUTpmpmmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpmp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpmp_checked) terminalRUTpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpmpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpmpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpmpp_checked) terminalRUTpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRUTpp_checked
    have hb := S.run_sound ht S.base_box updatesRUTpp_checked
    exact Combination.false_of_check (containsBox_sound outerRUTpp_checked hb)
      (S.factors_nonnegative ht factorsRUTpp_checked) terminalRUTpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmm_checked) terminalRTUmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmm_checked) terminalRTUmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmpmm_checked) terminalRTUmmpmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmpmpmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmpmpmm_checked) terminalRTUmmpmmmpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmpmpmp_checked) terminalRTUmmpmmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmpmpp_checked) terminalRTUmmpmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmmpp_checked) terminalRTUmmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmm_checked) terminalRTUmmpmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpmm_checked) terminalRTUmmpmmpmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpmpmmm_checked) terminalRTUmmpmmpmmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpmpmmp_checked) terminalRTUmmpmmpmmmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpmpmp_checked) terminalRTUmmpmmpmmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpmpp_checked) terminalRTUmmpmmpmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmmpp_checked) terminalRTUmmpmmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmmp_checked) terminalRTUmmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmpmp_checked) terminalRTUmmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmppmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmppmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmppmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmppmmmm_checked) terminalRTUmmpmmppmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmppmmmp_checked) terminalRTUmmpmmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmppmmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmppmmp_checked) terminalRTUmmpmmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmppmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmppmp_checked) terminalRTUmmpmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmmppp_checked) terminalRTUmmpmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpmp_checked) terminalRTUmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUmmpp_checked) terminalRTUmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUmp_checked hb)
      (S.factors_nonnegative ht factorsRTUmp_checked) terminalRTUmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmm_checked) terminalRTUpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmm_checked) terminalRTUpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmmmm_checked) terminalRTUpmpmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmmmpm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmmmpm_checked) terminalRTUpmpmmpmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmmmppm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmmmppm_checked) terminalRTUpmpmmpmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmmmppp_checked) terminalRTUpmpmmpmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmmp_checked) terminalRTUpmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmpmp_checked) terminalRTUpmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmppmmm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmppmmm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmppmmm_checked) terminalRTUpmpmmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmppmmpm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmppmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmppmmpm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmppmmpm_checked) terminalRTUpmpmmppmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmppmmpp_checked) terminalRTUpmpmmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmppmp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmppmp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmppmp_checked) terminalRTUpmpmmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmmppp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmmppp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmmppp_checked) terminalRTUpmpmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmpm_checked
    exact S.cluster_false ht terminalRTUpmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmppm_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmppm_checked) terminalRTUpmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpmppp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpmppp_checked) terminalRTUpmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpmpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpmpp_checked hb)
      (S.factors_nonnegative ht factorsRTUpmpp_checked) terminalRTUpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceRTUpp_checked
    have hb := S.run_sound ht S.base_box updatesRTUpp_checked
    exact Combination.false_of_check (containsBox_sound outerRTUpp_checked hb)
      (S.factors_nonnegative ht factorsRTUpp_checked) terminalRTUpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmm_checked) terminalUTLmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmm_checked) terminalUTLmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmmmm_checked) terminalUTLmpmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmmmpm_checked) terminalUTLmpmmpmmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmmmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmmmppm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmmmppm_checked) terminalUTLmpmmpmmmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmmmppp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmmmppp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmmmppp_checked) terminalUTLmpmmpmmmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmmp_checked) terminalUTLmpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmmp_checked) terminalUTLmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmm_checked) terminalUTLmpmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpmm_checked) terminalUTLmpmmpmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpmpm_checked) terminalUTLmpmmpmpmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpmppmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpmppmm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpmppmm_checked) terminalUTLmpmmpmpmmpmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpmppmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpmppmp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpmppmp_checked) terminalUTLmpmmpmpmmpmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpmppp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpmppp_checked) terminalUTLmpmmpmpmmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmmpp_checked) terminalUTLmpmmpmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpmp_checked) terminalUTLmpmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmppm_checked) terminalUTLmpmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpppm_checked) terminalUTLmpmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpmpppp_checked) terminalUTLmpmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmmpp_checked) terminalUTLmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpmp_checked) terminalUTLmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLmpp_checked) terminalUTLmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmmm_checked
    exact pluckerConflict_false ht terminalUTLpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmmpm_checked hb)
      (S.factors_nonnegative ht factorsUTLpmmpm_checked) terminalUTLpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLpmmpp_checked) terminalUTLpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmpmm_checked hb)
      (S.factors_nonnegative ht factorsUTLpmpmm_checked) terminalUTLpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpmpmm_checked
    exact S.cluster_false ht terminalUTLpmpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmpmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmpmpmpm_checked hb)
      (S.factors_nonnegative ht factorsUTLpmpmpmpm_checked) terminalUTLpmpmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLpmpmpmpp_checked) terminalUTLpmpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLpmpmpp_checked) terminalUTLpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLpmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLpmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLpmpp_checked) terminalUTLpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmm_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmm_checked) terminalUTLppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmm_checked
    exact S.cluster_false ht terminalUTLppmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmpmmm_checked) terminalUTLppmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpmmpmm_checked
    exact S.cluster_false ht terminalUTLppmmpmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmpmmpmp_checked) terminalUTLppmmpmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmpmmpp_checked) terminalUTLppmmpmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmpmp_checked) terminalUTLppmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmppm_checked) terminalUTLppmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmpppm_checked) terminalUTLppmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmppppm_checked
    exact S.cluster_false ht terminalUTLppmmpmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpmppppp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpmppppp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpmppppp_checked) terminalUTLppmmpmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmmpp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmmpp_checked) terminalUTLppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppmp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppmp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppmp_checked hb)
      (S.factors_nonnegative ht factorsUTLppmp_checked) terminalUTLppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceUTLppp_checked
    have hb := S.run_sound ht S.base_box updatesUTLppp_checked
    exact Combination.false_of_check (containsBox_sound outerUTLppp_checked hb)
      (S.factors_nonnegative ht factorsUTLppp_checked) terminalUTLppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmm_checked hb)
      (S.factors_nonnegative ht factorsTULmm_checked) terminalTULmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmm_checked) terminalTULmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmmm_checked) terminalTULmpmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmmpmmmm_checked) terminalTULmpmmpmmmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmmpmmmp_checked) terminalTULmpmmpmmmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmmpmmp_checked) terminalTULmpmmpmmmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmmpmp_checked) terminalTULmpmmpmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmmpp_checked
    exact S.central_endpoint_false ht terminalTULmpmmpmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmmp_checked) terminalTULmpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmmp_checked) terminalTULmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmm_checked) terminalTULmpmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmpmm_checked) terminalTULmpmmpmpmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmpmpmmm_checked) terminalTULmpmmpmpmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmpmpmmp_checked) terminalTULmpmmpmpmmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmpmpmp_checked) terminalTULmpmmpmpmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpmpp_checked
    exact S.central_endpoint_false ht terminalTULmpmmpmpmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmmpp_checked) terminalTULmpmmpmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmpm_checked) terminalTULmpmmpmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmppm_checked) terminalTULmpmmpmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpmppp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpmppp_checked) terminalTULmpmmpmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmppm_checked) terminalTULmpmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpppmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpppmm_checked) terminalTULmpmmpmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpppmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpppmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpppmpmm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpppmpmm_checked) terminalTULmpmmpmpppmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpppmpmp_checked) terminalTULmpmmpmpppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpppmpp_checked
    exact S.central_endpoint_false ht terminalTULmpmmpmpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpmpppp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpmpppp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpmpppp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpmpppp_checked) terminalTULmpmmpmpppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmppm_checked) terminalTULmpmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpppm_checked) terminalTULmpmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmppppm_checked) terminalTULmpmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpppppm_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpppppm_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpppppm_checked) terminalTULmpmmpppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmmpppppp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmmpppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmmpppppp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmmpppppp_checked) terminalTULmpmmpppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpmp_checked hb)
      (S.factors_nonnegative ht factorsTULmpmp_checked) terminalTULmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULmpp_checked hb)
      (S.factors_nonnegative ht factorsTULmpp_checked) terminalTULmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULpmm_checked
    have hb := S.run_sound ht S.base_box updatesTULpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULpmm_checked hb)
      (S.factors_nonnegative ht factorsTULpmm_checked) terminalTULpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTULpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULpmpmm_checked hb)
      (S.factors_nonnegative ht factorsTULpmpmm_checked) terminalTULpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULpmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTULpmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTULpmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTULpmpmpm_checked) terminalTULpmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTULpmpmpp_checked) terminalTULpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULpmpp_checked hb)
      (S.factors_nonnegative ht factorsTULpmpp_checked) terminalTULpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmm_checked) terminalTULppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmm_checked
    exact S.cluster_false ht terminalTULppmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpmmm_checked) terminalTULppmmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpmmpm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpmmpm_checked) terminalTULppmmpmpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpmmpp_checked) terminalTULppmmpmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpmp_checked) terminalTULppmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmppm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmppm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmppm_checked) terminalTULppmmpmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpppm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpppm_checked) terminalTULppmmpmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmppppm_checked
    exact S.cluster_false ht terminalTULppmmpmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpppppmm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpppppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpppppmm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpppppmm_checked) terminalTULppmmpmpppppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpmpppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpmpppppmp_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpmpppppmp_checked) terminalTULppmmpmpppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpmpppppp_checked
    exact S.central_endpoint_false ht terminalTULppmmpmpppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmppm_checked
    exact S.cluster_false ht terminalTULppmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmpppm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmpppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmpppm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmpppm_checked) terminalTULppmmpppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmppppm_checked hb)
      (S.factors_nonnegative ht factorsTULppmmppppm_checked) terminalTULppmmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmmppppp_checked
    have hb := S.run_sound ht S.base_box updatesTULppmmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmmppppp_checked hb)
      (S.factors_nonnegative ht factorsTULppmmppppp_checked) terminalTULppmmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmpm_checked
    have hb := S.run_sound ht S.base_box updatesTULppmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmpm_checked hb)
      (S.factors_nonnegative ht factorsTULppmpm_checked) terminalTULppmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTULppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppmpp_checked hb)
      (S.factors_nonnegative ht factorsTULppmpp_checked) terminalTULppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTULppp_checked
    have hb := S.run_sound ht S.base_box updatesTULppp_checked
    exact Combination.false_of_check (containsBox_sound outerTULppp_checked hb)
      (S.factors_nonnegative ht factorsTULppp_checked) terminalTULppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTLU_checked
    have hb := S.run_sound ht S.base_box updatesTLU_checked
    exact Combination.false_of_check (containsBox_sound outerTLU_checked hb)
      (S.factors_nonnegative ht factorsTLU_checked) terminalTLU_checked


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
    (hc : 0 < cellCount h c d f X .central) (ht : 0 < cellCount h c d f X .top) {right : Bool}
    (hr : 0 < cellCount h c d f X (sideCell right)) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨h',c',d',f',Y,Z,P,Q,R,m,S⟩ := exists_core ha hs hm hl hc ht hr
  exact S.excluded

end Heilbronn.Ten.OneCorner.TwoLowerCentralSideTop
