module

public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.CubicData
public import Heilbronn.Ten.OneCorner.TwoLowerThreeTop.SignData

/-! The one-corner case with two lower points and three top-cap points. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TwoLowerThreeTop

open Cover SignTrace
open CentralPairThreeCaps (Combination)
open LowerCentralThreeCaps (containsBox_sound)
open TwoLowerSideTop (coordinates physicalPoint)

def spec : Spec SFact Pentagon.Split where
  atoms := fun _ => []
  branches := fun _ t => [[t.val.fact false],[t.val.fact true]]
  closedOK := fun fs id => decide (id < 203) && path id == fs

set_option maxRecDepth 65536 in
theorem tree_checked : checkTree spec [] tree = true := by decide +kernel

section
variable {h c d f : ℝ} {Y Z P Q R : Point}
local notation "V" => physicalPoint (coordinates h c d f Y Z P Q R)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem Core.leaf_false (S : Core h c d f Y Z P Q R) (i : Fin 203)
    (hf : AllHold (SFact.Holds V) (path i.val)) : False := by
  fin_cases i
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmmm_checked) terminalTTTmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmmp_checked) terminalTTTmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmm_checked) terminalTTTmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmmpmmpmmmmmmm_checked) terminalTTTmmpmmpmmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmmmmmpmm_checked) terminalTTTmmpmmpmmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmmmmmpmp_checked) terminalTTTmmpmmpmmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmmmpp_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmmpmmpmmmmmmpp_checked) terminalTTTmmpmmpmmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmmmmp_checked) terminalTTTmmpmmpmmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmmmp_checked) terminalTTTmmpmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmmp_checked) terminalTTTmmpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmmp_checked) terminalTTTmmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpmp_checked) terminalTTTmmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmmpp_checked) terminalTTTmmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmpmm_checked) terminalTTTmmpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmpmp_checked) terminalTTTmmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppmmmmm_checked) terminalTTTmmpmppmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppmmmmp_checked) terminalTTTmmpmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppmmmp_checked) terminalTTTmmpmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppmmp_checked) terminalTTTmmpmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppmp_checked) terminalTTTmmpmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpmppp_checked) terminalTTTmmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmm_checked) terminalTTTmmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmmmm_checked) terminalTTTmmppmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmmmpmm_checked) terminalTTTmmppmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmmmpmp_checked) terminalTTTmmppmpmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmmmpp_checked) terminalTTTmmppmpmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmmp_checked) terminalTTTmmppmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmmp_checked) terminalTTTmmppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmmp_checked) terminalTTTmmppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpmp_checked) terminalTTTmmppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppmpp_checked) terminalTTTmmppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpppmmm_checked) terminalTTTmmpppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpppmmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpppmmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpppmmpmmm_checked) terminalTTTmmpppmmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpppmmpmmp_checked) terminalTTTmmpppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpppmmpmp_checked) terminalTTTmmpppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmmpp_checked
    exact S.cluster_false ht terminalTTTmmpppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmpppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmpppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmpppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmpppmp_checked) terminalTTTmmpppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmmmm_checked) terminalTTTmmppppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmmmpmm_checked) terminalTTTmmppppmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmmmpmp_checked) terminalTTTmmppppmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmmmpp_checked) terminalTTTmmppppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmmp_checked) terminalTTTmmppppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmmp_checked) terminalTTTmmppppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmmp_checked) terminalTTTmmppppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppmp_checked) terminalTTTmmppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmmppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmmppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmmppppp_checked hb)
      (S.factors_nonnegative ht factorsTTTmmppppp_checked) terminalTTTmmppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmm_checked) terminalTTTmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmpmmpmmmmmm_checked) terminalTTTmpmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmmmmmpmm_checked) terminalTTTmpmmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmmmmmpmp_checked) terminalTTTmpmmpmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmmmpp_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmpmmpmmmmmpp_checked) terminalTTTmpmmpmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmmmmp_checked) terminalTTTmpmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmmmp_checked) terminalTTTmpmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmmp_checked) terminalTTTmpmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpmp_checked) terminalTTTmpmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmmpp_checked) terminalTTTmpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmpm_checked) terminalTTTmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmpmppmmmmmm_checked) terminalTTTmpmppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmmmmmpmm_checked) terminalTTTmpmppmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmmmmmpmp_checked) terminalTTTmpmppmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmmmpp_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmpmppmmmmmpp_checked) terminalTTTmpmppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmmmmp_checked) terminalTTTmpmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmmmp_checked) terminalTTTmpmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmmp_checked) terminalTTTmpmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppmp_checked) terminalTTTmpmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpmppp_checked) terminalTTTmpmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmm_checked) terminalTTTmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmppmmpmmmmmm_checked) terminalTTTmppmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmmmmpmm_checked) terminalTTTmppmmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmmmmpmpm_checked) terminalTTTmppmmpmmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmmmmpmpp_checked) terminalTTTmppmmpmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmmpp_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmppmmpmmmmmpp_checked) terminalTTTmppmmpmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmmmp_checked) terminalTTTmppmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmmp_checked) terminalTTTmppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmmp_checked) terminalTTTmppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpmp_checked) terminalTTTmppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmmpp_checked) terminalTTTmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmpmm_checked) terminalTTTmppmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmpmpmmm_checked) terminalTTTmppmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmpmpmmp_checked) terminalTTTmppmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmpmpmp_checked) terminalTTTmppmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmpmpp_checked
    exact S.cluster_false ht terminalTTTmppmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmppmppmmmmmm_checked) terminalTTTmppmppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmmmmmpmm_checked) terminalTTTmppmppmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmmmmmpmp_checked) terminalTTTmppmppmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmmmpp_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTmppmppmmmmmpp_checked) terminalTTTmppmppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmmmmp_checked) terminalTTTmppmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmmmp_checked) terminalTTTmppmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmmp_checked) terminalTTTmppmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppmp_checked) terminalTTTmppmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppmppp_checked) terminalTTTmppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmm_checked) terminalTTTmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmpmmmm_checked) terminalTTTmpppmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmpmmmp_checked) terminalTTTmpppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmpmmp_checked) terminalTTTmpppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmpmp_checked) terminalTTTmpppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppmpp_checked) terminalTTTmpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppppmmm_checked) terminalTTTmppppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppppmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppppmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppppmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmppppmmpmm_checked) terminalTTTmppppmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppppmmpmp_checked) terminalTTTmppppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppppmmpp_checked) terminalTTTmppppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmppppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmppppmp_checked) terminalTTTmppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppppmmm_checked) terminalTTTmpppppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppppmmp_checked) terminalTTTmpppppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppppmp_checked) terminalTTTmpppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTmpppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTmpppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTmpppppp_checked hb)
      (S.factors_nonnegative ht factorsTTTmpppppp_checked) terminalTTTmpppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmmmm_checked
    exact S.cluster_false ht terminalTTTpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmmmp_checked) terminalTTTpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmmpm_checked
    exact S.cluster_false ht terminalTTTpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmmpp_checked) terminalTTTpmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmmm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTpmpmmmm_checked) terminalTTTpmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmmmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmmmpm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmmmpm_checked) terminalTTTpmpmmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmmmpp_checked) terminalTTTpmpmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmpm_checked
    exact boxConflict_false (S.run_sound ht S.base_box updatesTTTpmpmmpm_checked) terminalTTTpmpmmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmppm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmmppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmmppm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmmppm_checked) terminalTTTpmpmmppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmmppp_checked) terminalTTTpmpmmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmpmm_checked) terminalTTTpmpmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmpmp_checked) terminalTTTpmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpmpp_checked) terminalTTTpmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmm_checked) terminalTTTpmppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmmm_checked) terminalTTTpmppmmpmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmmpmm_checked) terminalTTTpmppmmpmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmmpmpm_checked) terminalTTTpmppmmpmmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmmpmpp_checked) terminalTTTpmppmmpmmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmmpp_checked) terminalTTTpmppmmpmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmmp_checked) terminalTTTpmppmmpmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmmp_checked) terminalTTTpmppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmmp_checked) terminalTTTpmppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpmp_checked) terminalTTTpmppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmmpp_checked) terminalTTTpmppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmpmmmm_checked
    exact S.cluster_false ht terminalTTTpmppmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmpmmmp_checked) terminalTTTpmppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmpmmp_checked) terminalTTTpmppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmpmp_checked) terminalTTTpmppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmmmm_checked) terminalTTTpmppmppmmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmmmpmm_checked) terminalTTTpmppmppmmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmmmpmp_checked) terminalTTTpmppmppmmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmmmpp_checked) terminalTTTpmppmppmmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmmp_checked) terminalTTTpmppmppmmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmmp_checked) terminalTTTpmppmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmmp_checked) terminalTTTpmppmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppmp_checked) terminalTTTpmppmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppmppp_checked) terminalTTTpmppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmm_checked) terminalTTTpmpppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmpmmmm_checked) terminalTTTpmpppmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmpmmmp_checked) terminalTTTpmpppmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmpmmp_checked) terminalTTTpmpppmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmpmp_checked) terminalTTTpmpppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppmpp_checked) terminalTTTpmpppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmppppm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmppppm_checked) terminalTTTpmppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppppmmm_checked) terminalTTTpmpppppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppppmmp_checked) terminalTTTpmpppppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppppmp_checked) terminalTTTpmpppppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpmpppppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpmpppppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpmpppppp_checked hb)
      (S.factors_nonnegative ht factorsTTTpmpppppp_checked) terminalTTTpmpppppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppm_checked
    have hb := S.run_sound ht S.base_box updatesTTTppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppm_checked hb)
      (S.factors_nonnegative ht factorsTTTppm_checked) terminalTTTppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmm_checked) terminalTTTpppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmmm_checked) terminalTTTpppmmpmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmmpmm_checked) terminalTTTpppmmpmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmmpmpm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmmpmpm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmmpmpm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmmpmpm_checked) terminalTTTpppmmpmmmmpmpm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmmpmpp_checked) terminalTTTpppmmpmmmmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmmpp_checked) terminalTTTpppmmpmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmmp_checked) terminalTTTpppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmmp_checked) terminalTTTpppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpmp_checked) terminalTTTpppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmmpp_checked) terminalTTTpppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmpmm_checked) terminalTTTpppmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmpmpmmm_checked) terminalTTTpppmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmpmpmmp_checked) terminalTTTpppmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmpmpmp_checked
    exact S.cluster_false ht terminalTTTpppmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmpmpp_checked
    exact S.cluster_false ht terminalTTTpppmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmmmm_checked) terminalTTTpppmppmmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmmmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmmmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmmmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmmmpmm_checked) terminalTTTpppmppmmmmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmmmpmp_checked) terminalTTTpppmppmmmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmmmpp_checked) terminalTTTpppmppmmmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmmp_checked) terminalTTTpppmppmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmmp_checked) terminalTTTpppmppmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppmp_checked) terminalTTTpppmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppmppp_checked) terminalTTTpppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmm_checked) terminalTTTppppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmpmmmm_checked) terminalTTTppppmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmpmmmp_checked) terminalTTTppppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmpmmp_checked) terminalTTTppppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmpmp_checked) terminalTTTppppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmmpp_checked) terminalTTTppppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmpmm_checked) terminalTTTppppmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmpmp_checked) terminalTTTppppmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTppppmpp_checked) terminalTTTppppmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmm_checked) terminalTTTpppppmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmpmmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmpmmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmpmmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmpmmmm_checked) terminalTTTpppppmmpmmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmpmmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmpmmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmpmmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmpmmmp_checked) terminalTTTpppppmmpmmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmpmmp_checked) terminalTTTpppppmmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmpmp_checked) terminalTTTpppppmmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmmpp_checked) terminalTTTpppppmmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmpmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmpmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmpmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmpmm_checked) terminalTTTpppppmpmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmpmpmmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmpmpmmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmpmpmmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmpmpmmm_checked) terminalTTTpppppmpmpmmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmpmpmmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmpmpmmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmpmpmmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmpmpmmp_checked) terminalTTTpppppmpmpmmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmpmpmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmpmpmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmpmpmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmpmpmp_checked) terminalTTTpppppmpmpmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmpmpp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmpmpp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmpmpp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmpmpp_checked) terminalTTTpppppmpmpp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmppmm_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmppmm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmppmm_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmppmm_checked) terminalTTTpppppmppmm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmppmp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmppmp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmppmp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmppmp_checked) terminalTTTpppppmppmp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTpppppmppp_checked
    have hb := S.run_sound ht S.base_box updatesTTTpppppmppp_checked
    exact Combination.false_of_check (containsBox_sound outerTTTpppppmppp_checked hb)
      (S.factors_nonnegative ht factorsTTTpppppmppp_checked) terminalTTTpppppmppp_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppppm_checked
    have hb := S.run_sound ht S.base_box updatesTTTppppppm_checked
    exact Combination.false_of_check (containsBox_sound outerTTTppppppm_checked hb)
      (S.factors_nonnegative ht factorsTTTppppppm_checked) terminalTTTppppppm_checked
  · have ht := S.replay (S.initial_signs.append hf) traceTTTppppppp_checked
    exact S.convex_top_false ht terminalTTTppppppp_checked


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
    (hs : ∀ i, X i ∈ unitSquare) (hl : 2 ≤ cellCount h c d f X .lower)
    (ht : 3 ≤ cellCount h c d f X .top) :
    minTriangleArea (config h c d f X) < 93/2000 := by
  by_contra! hm
  obtain ⟨h',c',d',f',Y,Z,P,Q,R,S⟩ := exists_core ha hs hm hl ht
  exact S.excluded

end Heilbronn.Ten.OneCorner.TwoLowerThreeTop
