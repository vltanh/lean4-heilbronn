module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part3

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppppppStage0CutData1 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmppppppStage0CutBox1 : Box := [((mkRat (408881) 1000000), (mkRat (177303) 250000)), ((mkRat (242171) 500000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (201261) 1000000)), ((mkRat (131131) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmppppppStage0Cut1_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0Input mmmm_node_rmmppppppStage0CutData1 = some mmmm_node_rmmppppppStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData2 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmppppppStage0CutBox2 : Box := [((mkRat (408881) 1000000), (mkRat (571383) 1000000)), ((mkRat (242171) 500000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (201261) 1000000)), ((mkRat (131131) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (503007) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (90369) 100000), 1), ((mkRat (450213) 500000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmppppppStage0Cut2_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox1 mmmm_node_rmmppppppStage0CutData2 = some mmmm_node_rmmppppppStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData3 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmppppppStage0CutBox3 : Box := [((mkRat (408881) 1000000), (mkRat (283679) 500000)), ((mkRat (242171) 500000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (201261) 1000000)), ((mkRat (131131) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (503007) 1000000)), ((mkRat (333979) 1000000), (mkRat (282219) 500000)), ((mkRat (90369) 100000), 1), ((mkRat (450213) 500000), 1), ((mkRat (779831) 1000000), (mkRat (448237) 500000)), ((mkRat (347927) 500000), (mkRat (16329) 20000)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmppppppStage0Cut3_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox2 mmmm_node_rmmppppppStage0CutData3 = some mmmm_node_rmmppppppStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData4 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmppppppStage0CutBox4 : Box := [((mkRat (408881) 1000000), (mkRat (283679) 500000)), ((mkRat (242171) 500000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (201261) 1000000)), ((mkRat (131131) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (503007) 1000000)), ((mkRat (333979) 1000000), (mkRat (282219) 500000)), ((mkRat (90369) 100000), 1), ((mkRat (450213) 500000), 1), ((mkRat (779831) 1000000), (mkRat (448237) 500000)), ((mkRat (347927) 500000), (mkRat (808831) 1000000)), ((mkRat (411327) 1000000), (mkRat (264417) 500000)), ((mkRat (139171) 200000), (mkRat (101411) 125000))]
theorem mmmm_node_rmmppppppStage0Cut4_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox3 mmmm_node_rmmppppppStage0CutData4 = some mmmm_node_rmmppppppStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData5 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmppppppStage0CutBox5 : Box := [((mkRat (408881) 1000000), (mkRat (283679) 500000)), ((mkRat (242171) 500000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (201261) 1000000)), ((mkRat (131131) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (17937) 62500), (mkRat (503007) 1000000)), ((mkRat (2171) 6250), (mkRat (282219) 500000)), ((mkRat (90369) 100000), 1), ((mkRat (450213) 500000), 1), ((mkRat (395377) 500000), (mkRat (448237) 500000)), ((mkRat (347927) 500000), (mkRat (808831) 1000000)), ((mkRat (411327) 1000000), (mkRat (264417) 500000)), ((mkRat (352033) 500000), (mkRat (101411) 125000))]
theorem mmmm_node_rmmppppppStage0Cut5_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox4 mmmm_node_rmmppppppStage0CutData5 = some mmmm_node_rmmppppppStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData6 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmppppppStage0CutBox6 : Box := [((mkRat (408881) 1000000), (mkRat (283679) 500000)), ((mkRat (242171) 500000), (mkRat (181567) 200000)), ((mkRat (101687) 1000000), (mkRat (169939) 1000000)), ((mkRat (163917) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (17937) 62500), (mkRat (503007) 1000000)), ((mkRat (2171) 6250), (mkRat (272999) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (450213) 500000), 1), ((mkRat (395377) 500000), (mkRat (448237) 500000)), ((mkRat (347927) 500000), (mkRat (808831) 1000000)), ((mkRat (411327) 1000000), (mkRat (264417) 500000)), ((mkRat (352033) 500000), (mkRat (101411) 125000))]
theorem mmmm_node_rmmppppppStage0Cut6_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox5 mmmm_node_rmmppppppStage0CutData6 = some mmmm_node_rmmppppppStage0CutBox6 := by
  decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
