module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmmmpmmmmParts.Part5

/-! Checked leaf rmmmmpmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

theorem mmmm_node_rmmmmpmmmmStage0Cut8_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox7 mmmm_node_rmmmmpmmmmStage0CutData8 = some mmmm_node_rmmmmpmmmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData9 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox9 : Box := [((mkRat (819179) 1000000), (mkRat (22771) 25000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (23529) 125000), (mkRat (227153) 1000000)), ((mkRat (102103) 1000000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (432509) 1000000)), ((mkRat (448337) 1000000), (mkRat (610361) 1000000)), ((mkRat (458153) 500000), 1), ((mkRat (181709) 200000), 1), ((mkRat (174667) 200000), (mkRat (894627) 1000000)), ((mkRat (679221) 1000000), (mkRat (748487) 1000000)), ((mkRat (270721) 500000), (mkRat (626827) 1000000)), ((mkRat (148099) 250000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut9_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox8 mmmm_node_rmmmmpmmmmStage0CutData9 = some mmmm_node_rmmmmpmmmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData10 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox10 : Box := [((mkRat (819179) 1000000), (mkRat (900843) 1000000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (23529) 125000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (397961) 1000000)), ((mkRat (448337) 1000000), (mkRat (610361) 1000000)), ((mkRat (957027) 1000000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (174667) 200000), (mkRat (894627) 1000000)), ((mkRat (679221) 1000000), (mkRat (748487) 1000000)), ((mkRat (270721) 500000), (mkRat (626827) 1000000)), ((mkRat (148099) 250000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut10_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox9 mmmm_node_rmmmmpmmmmStage0CutData10 = some mmmm_node_rmmmmpmmmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData11 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox11 : Box := [((mkRat (413841) 500000), (mkRat (900843) 1000000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (23529) 125000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (397961) 1000000)), ((mkRat (448337) 1000000), (mkRat (610361) 1000000)), ((mkRat (489997) 500000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (174667) 200000), (mkRat (221359) 250000)), ((mkRat (679221) 1000000), (mkRat (748487) 1000000)), ((mkRat (270721) 500000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut11_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox10 mmmm_node_rmmmmpmmmmStage0CutData11 = some mmmm_node_rmmmmpmmmmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData12 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox12 : Box := [((mkRat (413841) 500000), (mkRat (35821) 40000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (23529) 125000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39027) 125000), (mkRat (397961) 1000000)), ((mkRat (125623) 250000), (mkRat (593827) 1000000)), ((mkRat (489997) 500000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (174667) 200000), (mkRat (221359) 250000)), ((mkRat (679221) 1000000), (mkRat (725851) 1000000)), ((mkRat (270721) 500000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (712039) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut12_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox11 mmmm_node_rmmmmpmmmmStage0CutData12 = some mmmm_node_rmmmmpmmmmStage0CutBox12 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData13 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox13 : Box := [((mkRat (83363) 100000), (mkRat (35821) 40000)), ((mkRat (81883) 200000), (mkRat (49407) 100000)), ((mkRat (23529) 125000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (130469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (79981) 250000), (mkRat (397961) 1000000)), ((mkRat (125623) 250000), (mkRat (593827) 1000000)), ((mkRat (489997) 500000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (174667) 200000), (mkRat (221359) 250000)), ((mkRat (679839) 1000000), (mkRat (725851) 1000000)), ((mkRat (547901) 1000000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
theorem mmmm_node_rmmmmpmmmmStage0Cut13_checked : fastRefineBox (mmmm_node_rmmmmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmmmpmmmmStage0CutBox12 mmmm_node_rmmmmpmmmmStage0CutData13 = some mmmm_node_rmmmmpmmmmStage0CutBox13 := by
  decide +kernel

def mmmm_node_rmmmmpmmmmStage0CutData14 : List Cut := (mmmm_node_rmmmmpmmmmStage0.coordinate.updates.drop 65).take 5
def mmmm_node_rmmmmpmmmmStage0CutBox14 : Box := [((mkRat (83363) 100000), (mkRat (35821) 40000)), ((mkRat (81883) 200000), (mkRat (427959) 1000000)), ((mkRat (23529) 125000), (mkRat (227083) 1000000)), ((mkRat (102103) 1000000), (mkRat (109107) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (79981) 250000), (mkRat (397961) 1000000)), ((mkRat (125623) 250000), (mkRat (579721) 1000000)), ((mkRat (489997) 500000), 1), ((mkRat (961149) 1000000), 1), ((mkRat (27511) 31250), (mkRat (221359) 250000)), ((mkRat (177327) 250000), (mkRat (725851) 1000000)), ((mkRat (547901) 1000000), (mkRat (594289) 1000000)), ((mkRat (658601) 1000000), (mkRat (686737) 1000000))]
end Heilbronn.Ten.OneCorner.TopTriple
