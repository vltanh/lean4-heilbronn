module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part2

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmppppppStage0Area26_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (312,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area27_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (324,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area28_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (336,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area29_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (348,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area30_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (360,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area31_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (372,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area32_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (384,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area33_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (396,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area34_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (408,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area35_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (420,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area36_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (432,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area37_checked :
    mmmm_node_rmmppppppStage0.area.checkSlice .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records (444,10) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Area_checked :
    mmmm_node_rmmppppppStage0.area.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 10)] mmmm_node_rmmppppppStage0Records_eq (by decide +kernel) mmmm_node_rmmppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppppStage0Area0_checked, mmmm_node_rmmppppppStage0Area1_checked, mmmm_node_rmmppppppStage0Area2_checked, mmmm_node_rmmppppppStage0Area3_checked, mmmm_node_rmmppppppStage0Area4_checked, mmmm_node_rmmppppppStage0Area5_checked, mmmm_node_rmmppppppStage0Area6_checked, mmmm_node_rmmppppppStage0Area7_checked, mmmm_node_rmmppppppStage0Area8_checked, mmmm_node_rmmppppppStage0Area9_checked, mmmm_node_rmmppppppStage0Area10_checked, mmmm_node_rmmppppppStage0Area11_checked, mmmm_node_rmmppppppStage0Area12_checked, mmmm_node_rmmppppppStage0Area13_checked, mmmm_node_rmmppppppStage0Area14_checked, mmmm_node_rmmppppppStage0Area15_checked, mmmm_node_rmmppppppStage0Area16_checked, mmmm_node_rmmppppppStage0Area17_checked, mmmm_node_rmmppppppStage0Area18_checked, mmmm_node_rmmppppppStage0Area19_checked, mmmm_node_rmmppppppStage0Area20_checked, mmmm_node_rmmppppppStage0Area21_checked, mmmm_node_rmmppppppStage0Area22_checked, mmmm_node_rmmppppppStage0Area23_checked, mmmm_node_rmmppppppStage0Area24_checked, mmmm_node_rmmppppppStage0Area25_checked, mmmm_node_rmmppppppStage0Area26_checked, mmmm_node_rmmppppppStage0Area27_checked, mmmm_node_rmmppppppStage0Area28_checked, mmmm_node_rmmppppppStage0Area29_checked, mmmm_node_rmmppppppStage0Area30_checked, mmmm_node_rmmppppppStage0Area31_checked, mmmm_node_rmmppppppStage0Area32_checked, mmmm_node_rmmppppppStage0Area33_checked, mmmm_node_rmmppppppStage0Area34_checked, mmmm_node_rmmppppppStage0Area35_checked, mmmm_node_rmmppppppStage0Area36_checked, mmmm_node_rmmppppppStage0Area37_checked]

theorem mmmm_node_rmmppppppStage0Factors0_checked :
    (listSlice mmmm_node_rmmppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Factors1_checked :
    (listSlice mmmm_node_rmmppppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Factors2_checked :
    (listSlice mmmm_node_rmmppppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Factors3_checked :
    (listSlice mmmm_node_rmmppppppStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Factors_checked : mmmm_node_rmmppppppStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppppStage0Factors0_checked, mmmm_node_rmmppppppStage0Factors1_checked, mmmm_node_rmmppppppStage0Factors2_checked, mmmm_node_rmmppppppStage0Factors3_checked]

end Heilbronn.Ten.OneCorner.TopTriple
