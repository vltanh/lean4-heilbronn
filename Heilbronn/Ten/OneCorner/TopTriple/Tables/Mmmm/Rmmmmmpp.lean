module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmmpp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmmppEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-365103558919) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-339548469203) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-95138239419) 250000000000)),
    .box (0, 4, 6) false ((mkRat (48444437879) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-597118401603) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-102405719657) 250000000000)),
    .box (0, 8, 9) true ((mkRat (17961810007) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-324195223271) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-154875326143) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-700692651) 5000000000)),
    .box (1, 3, 9) true ((mkRat (-192988281) 25000000000)),
    .box (1, 7, 8) false ((mkRat (-1433942991) 12500000000)),
    .box (1, 7, 9) false ((mkRat (-1137195321) 62500000000)),
    .box (2, 4, 6) true ((mkRat (27093273593) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-192245924829) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-715586399) 125000000000)),
    .box (2, 6, 7) false ((mkRat (-386076890749) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-3480927839) 15625000000)),
    .box (2, 6, 9) false ((mkRat (-71919867473) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (242938413) 25000000000)),
    .box (2, 8, 9) true ((mkRat (1087421949) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-46361998531) 500000000000)),
    .box (3, 6, 9) false ((mkRat (21234618993) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-15834869081) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-27678627549) 1000000000000)),
    .box (6, 7, 8) false ((mkRat (-30204561569) 500000000000)),
    .box (6, 7, 9) false ((mkRat (35160880209) 1000000000000))],
   .cluster 3 7 1 6 8 9⟩

def mmmm_node_rmmmmmppEndInput : Box := [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))]

def mmmm_node_rmmmmmppEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))

def mmmm_node_rmmmmmppEndSignData1 : List SignStep := (mmmm_node_rmmmmmppEnd.signs.drop 0).take 8
def mmmm_node_rmmmmmppEndFacts1 : List SFact := mmmm_node_rmmmmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmppEndFacts0
theorem mmmm_node_rmmmmmppEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts0 mmmm_node_rmmmmmppEndSignData1 = some mmmm_node_rmmmmmppEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmmppEndSignData2 : List SignStep := (mmmm_node_rmmmmmppEnd.signs.drop 8).take 8
def mmmm_node_rmmmmmppEndFacts2 : List SFact := mmmm_node_rmmmmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmppEndFacts1
theorem mmmm_node_rmmmmmppEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts1 mmmm_node_rmmmmmppEndSignData2 = some mmmm_node_rmmmmmppEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmmppEndSignData3 : List SignStep := (mmmm_node_rmmmmmppEnd.signs.drop 16).take 8
def mmmm_node_rmmmmmppEndFacts3 : List SFact := mmmm_node_rmmmmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmppEndFacts2
theorem mmmm_node_rmmmmmppEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts2 mmmm_node_rmmmmmppEndSignData3 = some mmmm_node_rmmmmmppEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmmppEndSignData4 : List SignStep := (mmmm_node_rmmmmmppEnd.signs.drop 24).take 3
def mmmm_node_rmmmmmppEndFacts4 : List SFact := mmmm_node_rmmmmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmppEndFacts3
theorem mmmm_node_rmmmmmppEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts3 mmmm_node_rmmmmmppEndSignData4 = some mmmm_node_rmmmmmppEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmmppEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts0 mmmm_node_rmmmmmppEnd.signs = some mmmm_node_rmmmmmppEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmmppEndInput mmmm_node_rmmmmmppEndFacts0 (mmmm_node_rmmmmmppEndSignData1 ++ (mmmm_node_rmmmmmppEndSignData2 ++ (mmmm_node_rmmmmmppEndSignData3 ++ (mmmm_node_rmmmmmppEndSignData4)))) = some mmmm_node_rmmmmmppEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmmppEndSigns1_checked, mmmm_node_rmmmmmppEndSigns2_checked, mmmm_node_rmmmmmppEndSigns3_checked, mmmm_node_rmmmmmppEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmmppEnd_checked : mmmm_node_rmmmmmppEnd.check .mmmm mmmm_node_rmmmmmppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rmmmmmppEndSigns_checked
  decide +kernel

def mmmm_node_rmmmmmpp : Branch :=
  .geometry mmmm_node_rmmmmmppEnd

theorem mmmm_node_rmmmmmpp_checked : mmmm_node_rmmmmmpp.check .mmmm [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  change mmmm_node_rmmmmmppEnd.check .mmmm mmmm_node_rmmmmmppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true
  rw [mmmm_node_rmmmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
