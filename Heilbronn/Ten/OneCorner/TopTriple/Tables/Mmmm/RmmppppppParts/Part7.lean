module

public import Heilbronn.Ten.OneCorner.TopTriple.Tables.Mmmm.RmmppppppParts.Part6

/-! Checked leaf rmmpppppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppppppEndFacts1 : List SFact := mmmm_node_rmmppppppEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppppEndFacts0
theorem mmmm_node_rmmppppppEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts0 mmmm_node_rmmppppppEndSignData1 = some mmmm_node_rmmppppppEndFacts1 := by
  decide +kernel

def mmmm_node_rmmppppppEndSignData2 : List SignStep := (mmmm_node_rmmppppppEnd.signs.drop 8).take 8
def mmmm_node_rmmppppppEndFacts2 : List SFact := mmmm_node_rmmppppppEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppppEndFacts1
theorem mmmm_node_rmmppppppEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts1 mmmm_node_rmmppppppEndSignData2 = some mmmm_node_rmmppppppEndFacts2 := by
  decide +kernel

def mmmm_node_rmmppppppEndSignData3 : List SignStep := (mmmm_node_rmmppppppEnd.signs.drop 16).take 8
def mmmm_node_rmmppppppEndFacts3 : List SFact := mmmm_node_rmmppppppEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppppEndFacts2
theorem mmmm_node_rmmppppppEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts2 mmmm_node_rmmppppppEndSignData3 = some mmmm_node_rmmppppppEndFacts3 := by
  decide +kernel

def mmmm_node_rmmppppppEndSignData4 : List SignStep := (mmmm_node_rmmppppppEnd.signs.drop 24).take 7
def mmmm_node_rmmppppppEndFacts4 : List SFact := mmmm_node_rmmppppppEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppppEndFacts3
theorem mmmm_node_rmmppppppEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts3 mmmm_node_rmmppppppEndSignData4 = some mmmm_node_rmmppppppEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts0 mmmm_node_rmmppppppEnd.signs = some mmmm_node_rmmppppppEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts0 (mmmm_node_rmmppppppEndSignData1 ++ (mmmm_node_rmmppppppEndSignData2 ++ (mmmm_node_rmmppppppEndSignData3 ++ (mmmm_node_rmmppppppEndSignData4)))) = some mmmm_node_rmmppppppEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmppppppEndSigns1_checked, mmmm_node_rmmppppppEndSigns2_checked, mmmm_node_rmmppppppEndSigns3_checked, mmmm_node_rmmppppppEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmppppppEndSeeds0_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds1_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds2_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds3_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds4_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppppEndSeeds5_checked :
    (listSlice mmmm_node_rmmppppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppppEndInput mmmm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
