module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmmmParts.Part6

/-! Checked leaf rmmmmpmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmmmStage0Cut14_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox13 mmmm_node_rmmmmpmmmmStage0CutData14 = some mmmm_node_rmmmmpmmmmStage0CutBox14 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData15 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 70).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox15 : Box := [((mkRat (426187) 500000), (mkRat (35821) 40000)), ((mkRat (409541) 1000000), (mkRat (427959) 1000000)), ((mkRat (21731) 100000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (109107) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (79981) 250000), (mkRat (385801) 1000000)), ((mkRat (125623) 250000), (mkRat (579721) 1000000)), ((mkRat (489997) 500000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (27511) 31250), (mkRat (221359) 250000)), ((mkRat (177327) 250000), (mkRat (725851) 1000000)), ((mkRat (21971) 40000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut15_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox14 mmmm_node_rmmmmpmmmmStage0CutData15 = some mmmm_node_rmmmmpmmmmStage0CutBox15 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData16 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 75).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox16 : Box := [((mkRat (426187) 500000), (mkRat (35669) 40000)), ((mkRat (409541) 1000000), (mkRat (427959) 1000000)), ((mkRat (21731) 100000), (mkRat (225577) 1000000)), ((mkRat (103849) 1000000), (mkRat (109107) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (79981) 250000), (mkRat (385801) 1000000)), ((mkRat (125623) 250000), (mkRat (579721) 1000000)), ((mkRat (495267) 500000), 1), ((mkRat (991733) 1000000), 1), ((mkRat (27511) 31250), (mkRat (221359) 250000)), ((mkRat (177327) 250000), (mkRat (725851) 1000000)), ((mkRat (21971) 40000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut16_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox15 mmmm_node_rmmmmpmmmmStage0CutData16 = some mmmm_node_rmmmmpmmmmStage0CutBox16 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData17 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 80).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox17 : Box := [((mkRat (426187) 500000), (mkRat (215017) 250000)), ((mkRat (409541) 1000000), (mkRat (427959) 1000000)), ((mkRat (21731) 100000), (mkRat (111279) 500000)), ((mkRat (103849) 1000000), (mkRat (109107) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18569) 50000), (mkRat (385801) 1000000)), ((mkRat (125623) 250000), (mkRat (130501) 250000)), ((mkRat (495267) 500000), 1), ((mkRat (991733) 1000000), 1), ((mkRat (27511) 31250), (mkRat (221359) 250000)), ((mkRat (177327) 250000), (mkRat (725851) 1000000)), ((mkRat (21971) 40000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut17_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox16 mmmm_node_rmmmmpmmmmStage0CutData17 = some mmmm_node_rmmmmpmmmmStage0CutBox17 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData18 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 85).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox18 : Box := [((mkRat (426187) 500000), (mkRat (215017) 250000)), ((mkRat (409541) 1000000), (mkRat (427959) 1000000)), ((mkRat (21731) 100000), (mkRat (111279) 500000)), ((mkRat (103849) 1000000), (mkRat (109107) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (18569) 50000), (mkRat (75119) 200000)), ((mkRat (125623) 250000), (mkRat (130501) 250000)), ((mkRat (249671) 250000), 1), ((mkRat (15543) 15625), 1), ((mkRat (27511) 31250), (mkRat (44059) 50000)), ((mkRat (177327) 250000), (mkRat (725851) 1000000)), ((mkRat (21971) 40000), (mkRat (36201) 62500)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut18_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox17 mmmm_node_rmmmmpmmmmStage0CutData18 = some mmmm_node_rmmmmpmmmmStage0CutBox18 := by
  decide +kernel

theorem mmmm_node_rmmmmpmmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0.coordinate.updates = some mmmm_node_rmmmmpmmmmStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmmmpmmmmStage0CutData1 ++ (mmmm_node_rmmmmpmmmmStage0CutData2 ++ (mmmm_node_rmmmmpmmmmStage0CutData3 ++ (mmmm_node_rmmmmpmmmmStage0CutData4 ++ (mmmm_node_rmmmmpmmmmStage0CutData5 ++ (mmmm_node_rmmmmpmmmmStage0CutData6 ++ (mmmm_node_rmmmmpmmmmStage0CutData7 ++ (mmmm_node_rmmmmpmmmmStage0CutData8 ++ (mmmm_node_rmmmmpmmmmStage0CutData9 ++ (mmmm_node_rmmmmpmmmmStage0CutData10 ++ (mmmm_node_rmmmmpmmmmStage0CutData11 ++ (mmmm_node_rmmmmpmmmmStage0CutData12 ++ (mmmm_node_rmmmmpmmmmStage0CutData13 ++ (mmmm_node_rmmmmpmmmmStage0CutData14 ++ (mmmm_node_rmmmmpmmmmStage0CutData15 ++ (mmmm_node_rmmmmpmmmmStage0CutData16 ++ (mmmm_node_rmmmmpmmmmStage0CutData17 ++ (mmmm_node_rmmmmpmmmmStage0CutData18))))))))))))))))))
  have hUpdates : chunks = mmmm_node_rmmmmpmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmmmpmmmmStage0CutBox18 = mmmm_node_rmmmmpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0Input updates = some mmmm_node_rmmmmpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut11_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut12_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut13_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut14_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut15_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut16_checked (fastRefineBox_compose mmmm_node_rmmmmpmmmmStage0Cut17_checked (mmmm_node_rmmmmpmmmmStage0Cut18_checked)))))))))))))))))))

theorem mmmm_node_rmmmmpmmmmStage0Coordinate_checked :
    mmmm_node_rmmmmpmmmmStage0.coordinate.check .mmmm mmmm_node_rmmmmpmmmmStage0Input mmmm_node_rmmmmpmmmmStage0Facts4 mmmm_node_rmmmmpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmmmpmmmmStage0Factors_checked mmmm_node_rmmmmpmmmmStage0Cuts_checked

theorem mmmm_node_rmmmmpmmmmStage0_checked : mmmm_node_rmmmmpmmmmStage0.check .mmmm mmmm_node_rmmmmpmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmmmpmmmmStage0Signs_checked mmmm_node_rmmmmpmmmmStage0Area_checked (mmmm_node_rmmmmpmmmmStage0Records_eq ▸ mmmm_node_rmmmmpmmmmStage0Coordinate_checked)

theorem mmmm_node_rmmmmpmmmmEnd_checked : mmmm_node_rmmmmpmmmmEnd.check .mmmm [((mkRat (387871) 500000), (mkRat (455773) 500000)), ((mkRat (409321) 1000000), (mkRat (395909) 500000)), ((mkRat (7339) 62500), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (106833) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (176249) 1000000), (mkRat (18443) 40000)), ((mkRat (151639) 500000), (mkRat (690053) 1000000)), ((mkRat (222089) 250000), 1), ((mkRat (890271) 1000000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts mmmm_node_rmmmmpmmmmStage0_checked
  decide +kernel

def mmmm_node_rmmmmpmmmm : Branch :=
  .coordinateEnd mmmm_node_rmmmmpmmmmEnd

end Heilbronn.Ten.OneCorner.TopTriple
