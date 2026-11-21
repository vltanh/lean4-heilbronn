module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmmmParts.Part4

/-! Checked leaf rmmmmpmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox1 mmmm_node_rmmmmpmmmmStage0CutData2 = some mmmm_node_rmmmmpmmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData3 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox3 : Box := [((mkRat (398689) 500000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (271089) 500000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (60583) 250000), (mkRat (89249) 200000)), ((mkRat (391367) 1000000), (mkRat (690053) 1000000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (24489) 31250)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox2 mmmm_node_rmmmmpmmmmStage0CutData3 = some mmmm_node_rmmmmpmmmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData4 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox4 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (271089) 500000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (71977) 250000), (mkRat (432509) 1000000)), ((mkRat (391367) 1000000), (mkRat (154687) 250000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (75529) 100000)), ((mkRat (235419) 500000), (mkRat (128087) 200000)), ((mkRat (574387) 1000000), (mkRat (18507) 25000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut4_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox3 mmmm_node_rmmmmpmmmmStage0CutData4 = some mmmm_node_rmmmmpmmmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData5 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox5 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (271089) 500000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (71977) 250000), (mkRat (432509) 1000000)), ((mkRat (391367) 1000000), (mkRat (154687) 250000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (75529) 100000)), ((mkRat (522647) 1000000), (mkRat (626827) 1000000)), ((mkRat (293889) 500000), (mkRat (360627) 500000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut5_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox4 mmmm_node_rmmmmpmmmmStage0CutData5 = some mmmm_node_rmmmmpmmmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData6 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox6 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (271089) 500000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (432509) 1000000)), ((mkRat (448337) 1000000), (mkRat (154687) 250000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (32751) 40000), (mkRat (894627) 1000000)), ((mkRat (76841) 125000), (mkRat (748487) 1000000)), ((mkRat (522647) 1000000), (mkRat (626827) 1000000)), ((mkRat (293889) 500000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut6_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox5 mmmm_node_rmmmmpmmmmStage0CutData6 = some mmmm_node_rmmmmpmmmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData7 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox7 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (46727) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (432509) 1000000)), ((mkRat (448337) 1000000), (mkRat (308873) 500000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (83491) 100000), (mkRat (894627) 1000000)), ((mkRat (615633) 1000000), (mkRat (748487) 1000000)), ((mkRat (270311) 500000), (mkRat (626827) 1000000)), ((mkRat (293889) 500000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut7_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox6 mmmm_node_rmmmmpmmmmStage0CutData7 = some mmmm_node_rmmmmpmmmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData8 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox8 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (117451) 1000000), (mkRat (227153) 1000000)), ((mkRat (51011) 500000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (432509) 1000000)), ((mkRat (448337) 1000000), (mkRat (610361) 1000000)), ((mkRat (457557) 500000), 1), ((mkRat (445149) 500000), 1), ((mkRat (174667) 200000), (mkRat (894627) 1000000)), ((mkRat (679221) 1000000), (mkRat (748487) 1000000)), ((mkRat (270721) 500000), (mkRat (626827) 1000000)), ((mkRat (293889) 500000), (mkRat (712039) 1000000))]
end Heilbronn.Ten.OneCorner.TopTriple
