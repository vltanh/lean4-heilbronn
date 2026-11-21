module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part5

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppppppStage0CutData13 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rmmppppppStage0CutBox13 : Box := [((mkRat (408881) 1000000), (mkRat (528543) 1000000)), ((mkRat (109451) 200000), (mkRat (894997) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (315783) 1000000), (mkRat (486181) 1000000)), ((mkRat (90101) 250000), (mkRat (262017) 500000)), ((mkRat (11869) 12500), 1), ((mkRat (945043) 1000000), 1), ((mkRat (417617) 500000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (78613) 100000)), ((mkRat (463141) 1000000), (mkRat (510401) 1000000)), ((mkRat (93593) 125000), (mkRat (197381) 250000))]
theorem mmmm_node_rmmppppppStage0Cut13_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox12 mmmm_node_rmmppppppStage0CutData13 = some mmmm_node_rmmppppppStage0CutBox13 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData14 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rmmppppppStage0CutBox14 : Box := [((mkRat (408881) 1000000), (mkRat (482131) 1000000)), ((mkRat (109451) 200000), (mkRat (894997) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347407) 1000000), (mkRat (4561) 10000)), ((mkRat (97857) 250000), (mkRat (262017) 500000)), ((mkRat (11869) 12500), 1), ((mkRat (945043) 1000000), 1), ((mkRat (417617) 500000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (78613) 100000)), ((mkRat (463141) 1000000), (mkRat (510401) 1000000)), ((mkRat (750199) 1000000), (mkRat (197381) 250000))]
theorem mmmm_node_rmmppppppStage0Cut14_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox13 mmmm_node_rmmppppppStage0CutData14 = some mmmm_node_rmmppppppStage0CutBox14 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData15 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 70).take 5
def mmmm_node_rmmppppppStage0CutBox15 : Box := [((mkRat (408881) 1000000), (mkRat (482131) 1000000)), ((mkRat (578031) 1000000), (mkRat (894997) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347407) 1000000), (mkRat (4561) 10000)), ((mkRat (97857) 250000), (mkRat (262017) 500000)), ((mkRat (482771) 500000), 1), ((mkRat (945043) 1000000), 1), ((mkRat (209189) 250000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (78613) 100000)), ((mkRat (463141) 1000000), (mkRat (61491) 125000)), ((mkRat (762319) 1000000), (mkRat (197381) 250000))]
theorem mmmm_node_rmmppppppStage0Cut15_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox14 mmmm_node_rmmppppppStage0CutData15 = some mmmm_node_rmmppppppStage0CutBox15 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData16 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 75).take 4
def mmmm_node_rmmppppppStage0CutBox16 : Box := [((mkRat (408881) 1000000), (mkRat (482131) 1000000)), ((mkRat (578031) 1000000), (mkRat (894997) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347407) 1000000), (mkRat (4561) 10000)), ((mkRat (97857) 250000), (mkRat (31353) 62500)), ((mkRat (482771) 500000), 1), ((mkRat (945043) 1000000), 1), ((mkRat (851961) 1000000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (773721) 1000000)), ((mkRat (463141) 1000000), (mkRat (61491) 125000)), ((mkRat (762319) 1000000), (mkRat (197381) 250000))]
theorem mmmm_node_rmmppppppStage0Cut16_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox15 mmmm_node_rmmppppppStage0CutData16 = some mmmm_node_rmmppppppStage0CutBox16 := by
  decide +kernel

theorem mmmm_node_rmmppppppStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0.coordinate.updates = some mmmm_node_rmmppppppStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmppppppStage0CutData1 ++ (mmmm_node_rmmppppppStage0CutData2 ++ (mmmm_node_rmmppppppStage0CutData3 ++ (mmmm_node_rmmppppppStage0CutData4 ++ (mmmm_node_rmmppppppStage0CutData5 ++ (mmmm_node_rmmppppppStage0CutData6 ++ (mmmm_node_rmmppppppStage0CutData7 ++ (mmmm_node_rmmppppppStage0CutData8 ++ (mmmm_node_rmmppppppStage0CutData9 ++ (mmmm_node_rmmppppppStage0CutData10 ++ (mmmm_node_rmmppppppStage0CutData11 ++ (mmmm_node_rmmppppppStage0CutData12 ++ (mmmm_node_rmmppppppStage0CutData13 ++ (mmmm_node_rmmppppppStage0CutData14 ++ (mmmm_node_rmmppppppStage0CutData15 ++ (mmmm_node_rmmppppppStage0CutData16))))))))))))))))
  have hUpdates : chunks = mmmm_node_rmmppppppStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmppppppStage0CutBox16 = mmmm_node_rmmppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0Input updates = some mmmm_node_rmmppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut11_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut12_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut13_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut14_checked (fastRefineBox_compose mmmm_node_rmmppppppStage0Cut15_checked (mmmm_node_rmmppppppStage0Cut16_checked)))))))))))))))))

theorem mmmm_node_rmmppppppStage0Coordinate_checked :
    mmmm_node_rmmppppppStage0.coordinate.check .mmmm mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0Facts4 mmmm_node_rmmppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmppppppStage0Factors_checked mmmm_node_rmmppppppStage0Cuts_checked

theorem mmmm_node_rmmppppppStage0_checked : mmmm_node_rmmppppppStage0.check .mmmm mmmm_node_rmmppppppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmppppppStage0Signs_checked mmmm_node_rmmppppppStage0Area_checked (mmmm_node_rmmppppppStage0Records_eq ▸ mmmm_node_rmmppppppStage0Coordinate_checked)

def mmmm_node_rmmppppppEndInput : Box := [((mkRat (408881) 1000000), (mkRat (482131) 1000000)), ((mkRat (578031) 1000000), (mkRat (894997) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347407) 1000000), (mkRat (4561) 10000)), ((mkRat (97857) 250000), (mkRat (31353) 62500)), ((mkRat (482771) 500000), 1), ((mkRat (945043) 1000000), 1), ((mkRat (851961) 1000000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (773721) 1000000)), ((mkRat (463141) 1000000), (mkRat (61491) 125000)), ((mkRat (762319) 1000000), (mkRat (197381) 250000))]

def mmmm_node_rmmppppppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))))

def mmmm_node_rmmppppppEndSignData1 : List SignStep := (mmmm_node_rmmppppppEnd.signs.drop 0).take 8
end Heilbronn.Ten.OneCorner.TopTriple
