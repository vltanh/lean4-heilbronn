module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmmmParts.Part3

/-! Checked leaf rmmmmpmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmmmStage0Area43_checked :
    mmmm_node_rmmmmpmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records (516,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Area44_checked :
    mmmm_node_rmmmmpmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records (528,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Area45_checked :
    mmmm_node_rmmmmpmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records (540,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Area46_checked :
    mmmm_node_rmmmmpmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records (552,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Area47_checked :
    mmmm_node_rmmmmpmmmmStage0.area.checkSlice .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records (564,9) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Area_checked :
    mmmm_node_rmmmmpmmmmStage0.area.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 9)] mmmm_node_rmmmmpmmmmStage0Records_eq (by decide +kernel) mmmm_node_rmmmmpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmmStage0Area0_checked, mmmm_node_rmmmmpmmmmStage0Area1_checked, mmmm_node_rmmmmpmmmmStage0Area2_checked, mmmm_node_rmmmmpmmmmStage0Area3_checked, mmmm_node_rmmmmpmmmmStage0Area4_checked, mmmm_node_rmmmmpmmmmStage0Area5_checked, mmmm_node_rmmmmpmmmmStage0Area6_checked, mmmm_node_rmmmmpmmmmStage0Area7_checked, mmmm_node_rmmmmpmmmmStage0Area8_checked, mmmm_node_rmmmmpmmmmStage0Area9_checked, mmmm_node_rmmmmpmmmmStage0Area10_checked, mmmm_node_rmmmmpmmmmStage0Area11_checked, mmmm_node_rmmmmpmmmmStage0Area12_checked, mmmm_node_rmmmmpmmmmStage0Area13_checked, mmmm_node_rmmmmpmmmmStage0Area14_checked, mmmm_node_rmmmmpmmmmStage0Area15_checked, mmmm_node_rmmmmpmmmmStage0Area16_checked, mmmm_node_rmmmmpmmmmStage0Area17_checked, mmmm_node_rmmmmpmmmmStage0Area18_checked, mmmm_node_rmmmmpmmmmStage0Area19_checked, mmmm_node_rmmmmpmmmmStage0Area20_checked, mmmm_node_rmmmmpmmmmStage0Area21_checked, mmmm_node_rmmmmpmmmmStage0Area22_checked, mmmm_node_rmmmmpmmmmStage0Area23_checked, mmmm_node_rmmmmpmmmmStage0Area24_checked, mmmm_node_rmmmmpmmmmStage0Area25_checked, mmmm_node_rmmmmpmmmmStage0Area26_checked, mmmm_node_rmmmmpmmmmStage0Area27_checked, mmmm_node_rmmmmpmmmmStage0Area28_checked, mmmm_node_rmmmmpmmmmStage0Area29_checked, mmmm_node_rmmmmpmmmmStage0Area30_checked, mmmm_node_rmmmmpmmmmStage0Area31_checked, mmmm_node_rmmmmpmmmmStage0Area32_checked, mmmm_node_rmmmmpmmmmStage0Area33_checked, mmmm_node_rmmmmpmmmmStage0Area34_checked, mmmm_node_rmmmmpmmmmStage0Area35_checked, mmmm_node_rmmmmpmmmmStage0Area36_checked, mmmm_node_rmmmmpmmmmStage0Area37_checked, mmmm_node_rmmmmpmmmmStage0Area38_checked, mmmm_node_rmmmmpmmmmStage0Area39_checked, mmmm_node_rmmmmpmmmmStage0Area40_checked, mmmm_node_rmmmmpmmmmStage0Area41_checked, mmmm_node_rmmmmpmmmmStage0Area42_checked, mmmm_node_rmmmmpmmmmStage0Area43_checked, mmmm_node_rmmmmpmmmmStage0Area44_checked, mmmm_node_rmmmmpmmmmStage0Area45_checked, mmmm_node_rmmmmpmmmmStage0Area46_checked, mmmm_node_rmmmmpmmmmStage0Area47_checked]

theorem mmmm_node_rmmmmpmmmmStage0Factors0_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors1_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors2_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors3_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors4_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors5_checked :
    (listSlice mmmm_node_rmmmmpmmmmStage0.coordinate.factors (40,4)).all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Factors_checked : mmmm_node_rmmmmpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmpmmmmStage0Factors0_checked, mmmm_node_rmmmmpmmmmStage0Factors1_checked, mmmm_node_rmmmmpmmmmStage0Factors2_checked, mmmm_node_rmmmmpmmmmStage0Factors3_checked, mmmm_node_rmmmmpmmmmStage0Factors4_checked, mmmm_node_rmmmmpmmmmStage0Factors5_checked]

def mmmm_node_rmmmmpmmmmStage0CutData1 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox1 : Box := [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (81883) 200000), (mkRat (593539) 1000000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (99063) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0CutData1 = some mmmm_node_rmmmmpmmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData2 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox2 : Box := [((mkRat (398689) 500000), (mkRat (455773) 500000)), ((mkRat (81883) 200000), (mkRat (271089) 500000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (457557) 500000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
end Heilbronn.Ten.OneCorner.TopTriple
