module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part4

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppppppStage0CutData7 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmppppppStage0CutBox7 : Box := [((mkRat (408881) 1000000), (mkRat (552339) 1000000)), ((mkRat (242171) 500000), (mkRat (452087) 500000)), ((mkRat (101687) 1000000), (mkRat (169939) 1000000)), ((mkRat (163917) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (17937) 62500), (mkRat (503007) 1000000)), ((mkRat (2171) 6250), (mkRat (272999) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (232937) 250000), 1), ((mkRat (813009) 1000000), (mkRat (448237) 500000)), ((mkRat (359577) 500000), (mkRat (808831) 1000000)), ((mkRat (411327) 1000000), (mkRat (264417) 500000)), ((mkRat (352033) 500000), (mkRat (101411) 125000))]
theorem mmmm_node_rmmppppppStage0Cut7_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox6 mmmm_node_rmmppppppStage0CutData7 = some mmmm_node_rmmppppppStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData8 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmppppppStage0CutBox8 : Box := [((mkRat (408881) 1000000), (mkRat (552339) 1000000)), ((mkRat (242171) 500000), (mkRat (452087) 500000)), ((mkRat (101687) 1000000), (mkRat (169939) 1000000)), ((mkRat (163917) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (17937) 62500), (mkRat (486181) 1000000)), ((mkRat (2171) 6250), (mkRat (272999) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (232937) 250000), 1), ((mkRat (813009) 1000000), (mkRat (448237) 500000)), ((mkRat (359577) 500000), (mkRat (198967) 250000)), ((mkRat (443083) 1000000), (mkRat (264417) 500000)), ((mkRat (143831) 200000), (mkRat (200049) 250000))]
theorem mmmm_node_rmmppppppStage0Cut8_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox7 mmmm_node_rmmppppppStage0CutData8 = some mmmm_node_rmmppppppStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData9 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmppppppStage0CutBox9 : Box := [((mkRat (408881) 1000000), (mkRat (528543) 1000000)), ((mkRat (510961) 1000000), (mkRat (452087) 500000)), ((mkRat (101687) 1000000), (mkRat (169939) 1000000)), ((mkRat (163917) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (315783) 1000000), (mkRat (486181) 1000000)), ((mkRat (90101) 250000), (mkRat (272999) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (232937) 250000), 1), ((mkRat (813009) 1000000), (mkRat (448237) 500000)), ((mkRat (359577) 500000), (mkRat (198967) 250000)), ((mkRat (443083) 1000000), (mkRat (264417) 500000)), ((mkRat (366777) 500000), (mkRat (200049) 250000))]
theorem mmmm_node_rmmppppppStage0Cut9_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox8 mmmm_node_rmmppppppStage0CutData9 = some mmmm_node_rmmppppppStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData10 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmppppppStage0CutBox10 : Box := [((mkRat (408881) 1000000), (mkRat (528543) 1000000)), ((mkRat (109451) 200000), (mkRat (452087) 500000)), ((mkRat (101687) 1000000), (mkRat (169939) 1000000)), ((mkRat (163917) 1000000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (315783) 1000000), (mkRat (486181) 1000000)), ((mkRat (90101) 250000), (mkRat (262017) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (232937) 250000), 1), ((mkRat (817387) 1000000), (mkRat (448237) 500000)), ((mkRat (359577) 500000), (mkRat (198967) 250000)), ((mkRat (443083) 1000000), (mkRat (510401) 1000000)), ((mkRat (11523) 15625), (mkRat (200049) 250000))]
theorem mmmm_node_rmmppppppStage0Cut10_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox9 mmmm_node_rmmppppppStage0CutData10 = some mmmm_node_rmmppppppStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData11 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmppppppStage0CutBox11 : Box := [((mkRat (408881) 1000000), (mkRat (528543) 1000000)), ((mkRat (109451) 200000), (mkRat (903621) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (315783) 1000000), (mkRat (486181) 1000000)), ((mkRat (90101) 250000), (mkRat (262017) 500000)), ((mkRat (234119) 250000), 1), ((mkRat (232937) 250000), 1), ((mkRat (817387) 1000000), (mkRat (448237) 500000)), ((mkRat (359577) 500000), (mkRat (198967) 250000)), ((mkRat (443083) 1000000), (mkRat (510401) 1000000)), ((mkRat (11523) 15625), (mkRat (200049) 250000))]
theorem mmmm_node_rmmppppppStage0Cut11_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox10 mmmm_node_rmmppppppStage0CutData11 = some mmmm_node_rmmppppppStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmppppppStage0CutData12 : List Cut := (mmmm_node_rmmppppppStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmppppppStage0CutBox12 : Box := [((mkRat (408881) 1000000), (mkRat (528543) 1000000)), ((mkRat (109451) 200000), (mkRat (903621) 1000000)), ((mkRat (12857) 125000), (mkRat (157813) 1000000)), ((mkRat (35191) 200000), (mkRat (45287) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (315783) 1000000), (mkRat (486181) 1000000)), ((mkRat (90101) 250000), (mkRat (262017) 500000)), ((mkRat (11869) 12500), 1), ((mkRat (945043) 1000000), 1), ((mkRat (417617) 500000), (mkRat (448169) 500000)), ((mkRat (11396) 15625), (mkRat (198967) 250000)), ((mkRat (443083) 1000000), (mkRat (510401) 1000000)), ((mkRat (11523) 15625), (mkRat (200049) 250000))]
theorem mmmm_node_rmmppppppStage0Cut12_checked : fastRefineBox (mmmm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmppppppStage0CutBox11 mmmm_node_rmmppppppStage0CutData12 = some mmmm_node_rmmppppppStage0CutBox12 := by
  decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
