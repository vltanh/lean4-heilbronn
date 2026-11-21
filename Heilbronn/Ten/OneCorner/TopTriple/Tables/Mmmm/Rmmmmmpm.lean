module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmmpm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmmpmEnd : AreaLeaf :=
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
    .box (6, 7, 9) false ((mkRat (35160880209) 1000000000000)),
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), false)⟩ 4 1 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true,
    .capacity ⟨(1, 4, 8), [6], 9, ((1, 8, 9), false)⟩ false ((mkRat (129467201599) 250000000000)),
    .capacity ⟨(1, 6, 9), [], 8, ((6, 8, 9), false)⟩ false ((mkRat (65093704131) 250000000000))],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (955134558919) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (95138239419) 250000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.floor (4, 6, 7) true, ((mkRat (62024961813) 500000000000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .box, ((mkRat (453849) 500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (182059360353) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (28354889569) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (210864545757) 250000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (19881889567) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179511) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (40281729867) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (412194677979) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [29, 22, 6], ⟨areaIndex (0, 3, 8), false, ((mkRat (538297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [23, 3, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (94069) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [32, 25, 4], ⟨areaIndex (0, 6, 9), false, ((mkRat (450221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [24, 10, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (310049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [15, 2, 19, 1, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (213217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 37, 22, 2, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (185437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [20, 37, 23, 2, 34], ⟨areaIndex (0, 3, 9), true, ((mkRat (83529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 9⟩), [20, 21, 17, 23, 34], ⟨areaIndex (3, 6, 9), true, ((mkRat (351) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [20, 0, 12, 2, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (216223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [40, 4, 16, 2, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (23941) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [35, 32, 20, 5, 2], ⟨areaIndex (4, 8, 9), false, ((mkRat (12937) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [11, 8, 14, 5, 46], ⟨areaIndex (0, 1, 8), true, ((mkRat (437161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [43, 8, 42, 26, 38], ⟨areaIndex (3, 8, 9), true, ((mkRat (3421) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [21, 0, 13, 2, 9, 4, 30], ⟨areaIndex (1, 3, 6), true, ((mkRat (1501) 6250))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [49, 6, 21, 47, 13, 41, 33], ⟨areaIndex (0, 6, 8), true, ((mkRat (225549) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 6 7), [33, 38, 49, 7, 13, 42, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (3953) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [47, 20, 14, 2, 8, 44, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (343437) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [50, 20, 26, 2, 8, 45, 35], ⟨areaIndex (0, 6, 9), true, ((mkRat (86071) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [44, 27, 18, 14, 39, 48, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (38633) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [52, 2, 31], ⟨areaIndex (0, 3, 8), true, ((mkRat (455113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 4, 53], ⟨areaIndex (0, 4, 9), true, ((mkRat (132571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [29, 22, 6, 55, 2, 34], ⟨areaIndex (3, 4, 8), false, ((mkRat (15153) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [31, 54, 8, 56, 2, 57], ⟨areaIndex (3, 4, 9), false, ((mkRat (46329) 500000))⟩⟩]⟩, .interval 20 58⟩

def mmmm_node_rmmmmmpmEndInput : Box := [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))]

def mmmm_node_rmmmmmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))

def mmmm_node_rmmmmmpmEndSignData1 : List SignStep := (mmmm_node_rmmmmmpmEnd.signs.drop 0).take 8
def mmmm_node_rmmmmmpmEndFacts1 : List SFact := mmmm_node_rmmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmpmEndFacts0
theorem mmmm_node_rmmmmmpmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts0 mmmm_node_rmmmmmpmEndSignData1 = some mmmm_node_rmmmmmpmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmmpmEndSignData2 : List SignStep := (mmmm_node_rmmmmmpmEnd.signs.drop 8).take 8
def mmmm_node_rmmmmmpmEndFacts2 : List SFact := mmmm_node_rmmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmpmEndFacts1
theorem mmmm_node_rmmmmmpmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts1 mmmm_node_rmmmmmpmEndSignData2 = some mmmm_node_rmmmmmpmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmmpmEndSignData3 : List SignStep := (mmmm_node_rmmmmmpmEnd.signs.drop 16).take 8
def mmmm_node_rmmmmmpmEndFacts3 : List SFact := mmmm_node_rmmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmpmEndFacts2
theorem mmmm_node_rmmmmmpmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts2 mmmm_node_rmmmmmpmEndSignData3 = some mmmm_node_rmmmmmpmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmmpmEndSignData4 : List SignStep := (mmmm_node_rmmmmmpmEnd.signs.drop 24).take 7
def mmmm_node_rmmmmmpmEndFacts4 : List SFact := mmmm_node_rmmmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmmpmEndFacts3
theorem mmmm_node_rmmmmmpmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts3 mmmm_node_rmmmmmpmEndSignData4 = some mmmm_node_rmmmmmpmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts0 mmmm_node_rmmmmmpmEnd.signs = some mmmm_node_rmmmmmpmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts0 (mmmm_node_rmmmmmpmEndSignData1 ++ (mmmm_node_rmmmmmpmEndSignData2 ++ (mmmm_node_rmmmmmpmEndSignData3 ++ (mmmm_node_rmmmmmpmEndSignData4)))) = some mmmm_node_rmmmmmpmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmmpmEndSigns1_checked, mmmm_node_rmmmmmpmEndSigns2_checked, mmmm_node_rmmmmmpmEndSigns3_checked, mmmm_node_rmmmmmpmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmmpmEndSeeds0_checked :
    (listSlice mmmm_node_rmmmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSeeds1_checked :
    (listSlice mmmm_node_rmmmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSeeds2_checked :
    (listSlice mmmm_node_rmmmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSeeds3_checked :
    (listSlice mmmm_node_rmmmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSeeds4_checked :
    (listSlice mmmm_node_rmmmmmpmEnd.area.seeds (32,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndSeeds_checked : mmmm_node_rmmmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmpmEndSeeds0_checked, mmmm_node_rmmmmmpmEndSeeds1_checked, mmmm_node_rmmmmmpmEndSeeds2_checked, mmmm_node_rmmmmmpmEndSeeds3_checked, mmmm_node_rmmmmmpmEndSeeds4_checked]

def mmmm_node_rmmmmmpmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (955134558919) 1000000000000))⟩,
    ⟨39, true, ((mkRat (95138239419) 250000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (62024961813) 500000000000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, ((mkRat (453849) 500000))⟩,
    ⟨37, false, ((mkRat (182059360353) 200000000000))⟩,
    ⟨47, false, ((mkRat (28354889569) 31250000000))⟩,
    ⟨48, false, ((mkRat (210864545757) 250000000000))⟩,
    ⟨49, false, ((mkRat (19881889567) 31250000000))⟩,
    ⟨137, false, ((mkRat (179511) 200000))⟩,
    ⟨347, false, ((mkRat (40281729867) 50000000000))⟩,
    ⟨348, false, ((mkRat (412194677979) 1000000000000))⟩,
    ⟨38, false, ((mkRat (538297) 1000000))⟩,
    ⟨37, true, ((mkRat (94069) 125000))⟩,
    ⟨69, false, ((mkRat (450221) 1000000))⟩,
    ⟨147, true, ((mkRat (310049) 1000000))⟩,
    ⟨234, true, ((mkRat (213217) 1000000))⟩,
    ⟨38, true, ((mkRat (185437) 500000))⟩,
    ⟨39, true, ((mkRat (83529) 200000))⟩,
    ⟨369, true, ((mkRat (351) 3125))⟩,
    ⟨134, true, ((mkRat (216223) 500000))⟩,
    ⟨346, true, ((mkRat (23941) 200000))⟩,
    ⟨489, false, ((mkRat (12937) 62500))⟩,
    ⟨18, true, ((mkRat (437161) 1000000))⟩,
    ⟨389, true, ((mkRat (3421) 31250))⟩,
    ⟨136, true, ((mkRat (1501) 6250))⟩,
    ⟨68, true, ((mkRat (225549) 500000))⟩,
    ⟨19, false, ((mkRat (3953) 8000))⟩,
    ⟨348, true, ((mkRat (343437) 1000000))⟩,
    ⟨69, true, ((mkRat (86071) 250000))⟩,
    ⟨489, true, ((mkRat (38633) 250000))⟩,
    ⟨38, true, ((mkRat (455113) 1000000))⟩,
    ⟨49, true, ((mkRat (132571) 250000))⟩,
    ⟨348, false, ((mkRat (15153) 40000))⟩,
    ⟨349, false, ((mkRat (46329) 500000))⟩]
theorem mmmm_node_rmmmmmpmEndRecords_eq : mmmm_node_rmmmmmpmEndRecords = mmmm_node_rmmmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmmpmEndArea0_checked :
    mmmm_node_rmmmmmpmEnd.area.checkSlice .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 mmmm_node_rmmmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndArea1_checked :
    mmmm_node_rmmmmmpmEnd.area.checkSlice .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 mmmm_node_rmmmmmpmEndRecords (12,11) = true := by
  decide +kernel

theorem mmmm_node_rmmmmmpmEndArea_checked :
    mmmm_node_rmmmmmpmEnd.area.check .mmmm mmmm_node_rmmmmmpmEndInput mmmm_node_rmmmmmpmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmmpmEndRecords [(0, 12), (12, 11)] mmmm_node_rmmmmmpmEndRecords_eq (by decide +kernel) mmmm_node_rmmmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmmpmEndArea0_checked, mmmm_node_rmmmmmpmEndArea1_checked]

theorem mmmm_node_rmmmmmpmEnd_checked : mmmm_node_rmmmmmpmEnd.check .mmmm mmmm_node_rmmmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmmpmEndSigns_checked mmmm_node_rmmmmmpmEndArea_checked
  rw [← mmmm_node_rmmmmmpmEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmmpm : Branch :=
  .area mmmm_node_rmmmmmpmEnd

theorem mmmm_node_rmmmmmpm_checked : mmmm_node_rmmmmmpm.check .mmmm [((mkRat (51259) 125000), (mkRat (907789) 1000000)), ((mkRat (234769) 500000), (mkRat (453849) 500000)), ((mkRat (20489) 200000), (mkRat (197829) 1000000)), ((mkRat (25603) 250000), (mkRat (226789) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (26997) 200000), (mkRat (226789) 1000000)), ((mkRat (409969) 1000000), (mkRat (808811) 1000000)), ((mkRat (875623) 1000000), 1), ((mkRat (113077) 125000), 1), ((mkRat (149599) 200000), (mkRat (896393) 1000000)), ((mkRat (516881) 1000000), (mkRat (665273) 1000000)), ((mkRat (561469) 1000000), (mkRat (172289) 250000)), ((mkRat (64611) 125000), (mkRat (167387) 250000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  change mmmm_node_rmmmmmpmEnd.check .mmmm mmmm_node_rmmmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true
  rw [mmmm_node_rmmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
