module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmmmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1156963843) 10000000000)),
    .box (0, 3, 8) true ((mkRat (-2097099371) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-1213045977) 3125000000)),
    .box (0, 4, 6) false ((mkRat (38069857351) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-70147892989) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3092154289) 15625000000)),
    .box (1, 2, 8) true ((mkRat (-170327876583) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-1714281091) 250000000000)),
    .box (1, 3, 8) true ((mkRat (-216903011) 1562500000)),
    .box (1, 7, 8) false ((mkRat (1046345293) 15625000000)),
    .box (2, 4, 8) false ((mkRat (-101910457197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (535074751) 125000000000)),
    .box (2, 6, 8) false ((mkRat (13628030649) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (178608719) 31250000000)),
    .box (2, 8, 9) true ((mkRat (698833569) 25000000000)),
    .box (3, 6, 8) false ((mkRat (3283398053) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), false)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [6], 9, ((1, 7, 9), false)⟩ false ((mkRat (136074867739) 250000000000)),
    .capacity ⟨(1, 4, 8), [6], 9, ((1, 8, 9), false)⟩ false ((mkRat (516975235481) 1000000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (157129358001) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.floor (0, 3, 8) true, ((mkRat (2097099371) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (156254347459) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (420883652239) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (152639775403) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (10334381209) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (556127816127) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (103416974597) 250000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [15, 1, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (343129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [27, 16, 5], ⟨areaIndex (0, 3, 6), false, ((mkRat (12558) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [30, 22, 5], ⟨areaIndex (0, 6, 8), false, ((mkRat (81971) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [31, 23, 5], ⟨areaIndex (0, 6, 9), false, ((mkRat (5307) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [38, 29, 3, 5, 2], ⟨areaIndex (0, 6, 7), false, ((mkRat (141829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [6, 9, 7, 8, 29], ⟨areaIndex (0, 8, 9), true, ((mkRat (12411) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [18, 3, 21, 2, 34], ⟨areaIndex (0, 3, 9), true, ((mkRat (50257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 9⟩), [18, 19, 16, 21, 34], ⟨areaIndex (3, 6, 9), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [18, 0, 13, 2, 31], ⟨areaIndex (1, 3, 4), true, ((mkRat (5593) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [18, 0, 13, 2, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (206523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 8, 9⟩), [24, 5, 23, 6, 31], ⟨areaIndex (4, 6, 8), true, ((mkRat (959) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [47, 42, 6, 25, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (116571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [44, 42, 43, 25, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (114279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [48, 9, 46, 26, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (119067) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [19, 0, 14, 2, 11, 5, 29], ⟨areaIndex (1, 3, 6), true, ((mkRat (29799) 125000))⟩⟩,
    ⟨.relation (.six 0 4 3 6 8 9), [25, 2, 49, 5, 44, 6, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (144609) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [52, 9, 25, 3, 44, 8, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (1717) 12500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [51, 8, 19, 37, 14, 4, 33], ⟨areaIndex (0, 6, 8), true, ((mkRat (324413) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [54, 18, 25, 2, 50, 16, 35], ⟨areaIndex (0, 6, 9), true, ((mkRat (116361) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [54, 18, 25, 2, 50, 16, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (304841) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [8, 18, 26, 2, 9, 56, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (31007) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [2, 26, 18, 8, 46, 20, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (34621) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [45, 26, 17, 15, 12, 53, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (80393) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 6 7), [51, 26, 19, 15, 14, 53, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (110717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [23, 5, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (209361) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [59, 30, 61], ⟨areaIndex (0, 8, 9), false, ((mkRat (13113) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [59, 30, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (525947) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [34, 20, 58], ⟨areaIndex (3, 4, 8), false, ((mkRat (135329) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [30, 59, 57, 61, 2, 64], ⟨areaIndex (3, 4, 9), false, ((mkRat (157111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [63, 23, 55, 5, 30, 62], ⟨areaIndex (0, 6, 8), false, ((mkRat (147613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 4, false⟩, [63, 23, 55, 5, 2, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (13481) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 9, 3, 4, false⟩, [66, 60, 57, 55, 2, 67, 64], ⟨areaIndex (3, 4, 9), false, ((mkRat (5723) 62500))⟩⟩]⟩, .interval 18 68⟩

def mmmm_node_rmmmmppmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))]

def mmmm_node_rmmmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))

def mmmm_node_rmmmmppmEndSignData1 : List SignStep := (mmmm_node_rmmmmppmEnd.signs.drop 0).take 8
def mmmm_node_rmmmmppmEndFacts1 : List SFact := mmmm_node_rmmmmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppmEndFacts0
theorem mmmm_node_rmmmmppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts0 mmmm_node_rmmmmppmEndSignData1 = some mmmm_node_rmmmmppmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmmmppmEndSignData2 : List SignStep := (mmmm_node_rmmmmppmEnd.signs.drop 8).take 8
def mmmm_node_rmmmmppmEndFacts2 : List SFact := mmmm_node_rmmmmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppmEndFacts1
theorem mmmm_node_rmmmmppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts1 mmmm_node_rmmmmppmEndSignData2 = some mmmm_node_rmmmmppmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmmmppmEndSignData3 : List SignStep := (mmmm_node_rmmmmppmEnd.signs.drop 16).take 8
def mmmm_node_rmmmmppmEndFacts3 : List SFact := mmmm_node_rmmmmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppmEndFacts2
theorem mmmm_node_rmmmmppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts2 mmmm_node_rmmmmppmEndSignData3 = some mmmm_node_rmmmmppmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmmmppmEndSignData4 : List SignStep := (mmmm_node_rmmmmppmEnd.signs.drop 24).take 6
def mmmm_node_rmmmmppmEndFacts4 : List SFact := mmmm_node_rmmmmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmmmppmEndFacts3
theorem mmmm_node_rmmmmppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts3 mmmm_node_rmmmmppmEndSignData4 = some mmmm_node_rmmmmppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts0 mmmm_node_rmmmmppmEnd.signs = some mmmm_node_rmmmmppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts0 (mmmm_node_rmmmmppmEndSignData1 ++ (mmmm_node_rmmmmppmEndSignData2 ++ (mmmm_node_rmmmmppmEndSignData3 ++ (mmmm_node_rmmmmppmEndSignData4)))) = some mmmm_node_rmmmmppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmmmppmEndSigns1_checked, mmmm_node_rmmmmppmEndSigns2_checked, mmmm_node_rmmmmppmEndSigns3_checked, mmmm_node_rmmmmppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmmmppmEndSeeds0_checked :
    (listSlice mmmm_node_rmmmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSeeds1_checked :
    (listSlice mmmm_node_rmmmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSeeds2_checked :
    (listSlice mmmm_node_rmmmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSeeds3_checked :
    (listSlice mmmm_node_rmmmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSeeds4_checked :
    (listSlice mmmm_node_rmmmmppmEnd.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndSeeds_checked : mmmm_node_rmmmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppmEndSeeds0_checked, mmmm_node_rmmmmppmEndSeeds1_checked, mmmm_node_rmmmmppmEndSeeds2_checked, mmmm_node_rmmmmppmEndSeeds3_checked, mmmm_node_rmmmmppmEndSeeds4_checked]

def mmmm_node_rmmmmppmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (157129358001) 1000000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨38, true, ((mkRat (2097099371) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨39, false, ((mkRat (156254347459) 200000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (420883652239) 500000000000))⟩,
    ⟨49, false, ((mkRat (152639775403) 250000000000))⟩,
    ⟨134, false, ((mkRat (10334381209) 15625000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (556127816127) 1000000000000))⟩,
    ⟨479, false, ((mkRat (103416974597) 250000000000))⟩,
    ⟨18, true, ((mkRat (343129) 1000000))⟩,
    ⟨36, false, ((mkRat (12558) 15625))⟩,
    ⟨68, false, ((mkRat (81971) 125000))⟩,
    ⟨69, false, ((mkRat (5307) 12500))⟩,
    ⟨67, false, ((mkRat (141829) 200000))⟩,
    ⟨89, true, ((mkRat (12411) 125000))⟩,
    ⟨39, true, ((mkRat (50257) 125000))⟩,
    ⟨369, true, ((mkRat (112071) 1000000))⟩,
    ⟨134, true, ((mkRat (5593) 12500))⟩,
    ⟨49, true, ((mkRat (206523) 500000))⟩,
    ⟨468, true, ((mkRat (959) 8000))⟩,
    ⟨489, true, ((mkRat (116571) 1000000))⟩,
    ⟨389, true, ((mkRat (114279) 1000000))⟩,
    ⟨89, true, ((mkRat (119067) 1000000))⟩,
    ⟨136, true, ((mkRat (29799) 125000))⟩,
    ⟨368, true, ((mkRat (144609) 500000))⟩,
    ⟨389, true, ((mkRat (1717) 12500))⟩,
    ⟨68, true, ((mkRat (324413) 1000000))⟩,
    ⟨69, true, ((mkRat (116361) 500000))⟩,
    ⟨348, true, ((mkRat (304841) 1000000))⟩,
    ⟨89, true, ((mkRat (31007) 200000))⟩,
    ⟨478, true, ((mkRat (34621) 200000))⟩,
    ⟨489, true, ((mkRat (80393) 500000))⟩,
    ⟨689, true, ((mkRat (110717) 1000000))⟩,
    ⟨49, true, ((mkRat (209361) 500000))⟩,
    ⟨89, false, ((mkRat (13113) 50000))⟩,
    ⟨49, false, ((mkRat (525947) 1000000))⟩,
    ⟨348, false, ((mkRat (135329) 250000))⟩,
    ⟨349, false, ((mkRat (157111) 1000000))⟩,
    ⟨68, false, ((mkRat (147613) 250000))⟩,
    ⟨346, true, ((mkRat (13481) 125000))⟩,
    ⟨349, false, ((mkRat (5723) 62500))⟩]
theorem mmmm_node_rmmmmppmEndRecords_eq : mmmm_node_rmmmmppmEndRecords = mmmm_node_rmmmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmmmppmEndArea0_checked :
    mmmm_node_rmmmmppmEnd.area.checkSlice .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 mmmm_node_rmmmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndArea1_checked :
    mmmm_node_rmmmmppmEnd.area.checkSlice .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 mmmm_node_rmmmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndArea2_checked :
    mmmm_node_rmmmmppmEnd.area.checkSlice .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 mmmm_node_rmmmmppmEndRecords (24,8) = true := by
  decide +kernel

theorem mmmm_node_rmmmmppmEndArea_checked :
    mmmm_node_rmmmmppmEnd.area.check .mmmm mmmm_node_rmmmmppmEndInput mmmm_node_rmmmmppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmmmppmEndRecords [(0, 12), (12, 12), (24, 8)] mmmm_node_rmmmmppmEndRecords_eq (by decide +kernel) mmmm_node_rmmmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmmmppmEndArea0_checked, mmmm_node_rmmmmppmEndArea1_checked, mmmm_node_rmmmmppmEndArea2_checked]

theorem mmmm_node_rmmmmppmEnd_checked : mmmm_node_rmmmmppmEnd.check .mmmm mmmm_node_rmmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmmmppmEndSigns_checked mmmm_node_rmmmmppmEndArea_checked
  rw [← mmmm_node_rmmmmppmEndRecords_eq]
  decide +kernel

def mmmm_node_rmmmmppm : Branch :=
  .area mmmm_node_rmmmmppmEnd

theorem mmmm_node_rmmmmppm_checked : mmmm_node_rmmmmppm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (58391) 500000), (mkRat (104379) 200000)), ((mkRat (234511) 1000000), (mkRat (847419) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (11699) 15625), (mkRat (112063) 125000)), ((mkRat (269817) 500000), (mkRat (205959) 250000)), ((mkRat (384643) 1000000), (mkRat (41581) 62500)), ((mkRat (134909) 250000), (mkRat (12817) 15625))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  change mmmm_node_rmmmmppmEnd.check .mmmm mmmm_node_rmmmmppmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true
  rw [mmmm_node_rmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
