module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-3369885359) 12500000000)),
    .box (0, 3, 9) true ((mkRat (-765645839) 3125000000)),
    .box (0, 4, 5) false ((mkRat (-28747747093) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-231321678053) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-521621043759) 1000000000000)),
    .box (0, 5, 7) true ((mkRat (-1195173441) 7812500000)),
    .box (0, 5, 8) true ((mkRat (-1776991347) 6250000000)),
    .box (0, 5, 9) true ((mkRat (-240515767) 1562500000)),
    .box (0, 6, 9) false ((mkRat (2959570803) 40000000000)),
    .box (0, 8, 9) false ((mkRat (3315707079) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-15413340153) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-307625285301) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-2798387063) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-6257321517) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-6743491059) 15625000000)),
    .box (1, 5, 8) true ((mkRat (-107364308049) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-14415786033) 50000000000)),
    .box (1, 6, 7) true ((mkRat (-3043714799) 125000000000)),
    .box (1, 6, 8) true ((mkRat (-98928868463) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (21219309327) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-38560309569) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (652392483) 62500000000)),
    .box (2, 4, 9) false ((mkRat (-42184502891) 250000000000)),
    .box (2, 5, 6) false ((mkRat (13251574653) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-8583831141) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-31039918749) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-10735746771) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-48855755951) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-125452739053) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-76276717887) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-1170237337) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-96523159003) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-2073127561) 10000000000)),
    .box (3, 5, 9) false ((mkRat (-55425020141) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-26540907739) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-6557502453) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-6380002913) 15625000000)),
    .box (4, 5, 9) true ((mkRat (-13757707451) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-129836449689) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-16473177279) 500000000000)),
    .box (5, 6, 7) false ((mkRat (-12830938721) 125000000000)),
    .box (5, 7, 9) true ((mkRat (418985597) 6250000000)),
    .box (6, 8, 9) false ((mkRat (6417533147) 200000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .capacity ⟨(1, 3, 7), [9], 6, ((1, 3, 6), false)⟩ true ((mkRat (559197) 1000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (657298110419) 1000000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (175911) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3852274989) 6250000000))),
    (.floor (0, 3, 4) true, ((mkRat (91670792361) 100000000000))),
    (.cost (0, 3, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (69248876807) 100000000000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (3, 4, 5) true, ((mkRat (96523159003) 250000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 5, 6) false, ((mkRat (4315444469) 31250000000))),
    (.floor (3, 5, 9) false, ((mkRat (55425020141) 500000000000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (5, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 7) true .box, ((mkRat (14952935073) 25000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (74866166783) 100000000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (362552133) 800000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (559197) 1000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (570592196119) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (502056572949) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (502391590289) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (756524392299) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [24, 17, 6], ⟨areaIndex (0, 3, 9), false, ((mkRat (206059) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 9), [26, 6, 22], ⟨areaIndex (0, 5, 9), false, ((mkRat (267191) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [15, 7, 10], ⟨areaIndex (1, 3, 5), true, ((mkRat (162047) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 14, 17], ⟨areaIndex (4, 7, 9), false, ((mkRat (316057) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [18, 16, 23], ⟨areaIndex (3, 5, 8), true, ((mkRat (5937) 20000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [31, 19, 21], ⟨areaIndex (4, 6, 7), false, ((mkRat (15381) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [13, 4, 36, 3, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (52239) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [14, 38, 18, 3, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (324751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [14, 38, 18, 3, 30], ⟨areaIndex (0, 3, 9), true, ((mkRat (266397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [14, 36, 12, 18, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (63211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [39, 1, 8, 3, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (19277) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [11, 6, 2, 22, 26], ⟨areaIndex (1, 7, 9), true, ((mkRat (134451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 5, 9⟩), [20, 6, 5, 22, 35], ⟨areaIndex (0, 5, 7), true, ((mkRat (16319) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 7⟩), [41, 6, 40, 22, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (68363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [14, 43, 45, 9, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (29839) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 9), [33, 27, 44, 46, 22, 0, 6], ⟨areaIndex (1, 3, 5), false, ((mkRat (379347) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 9), [44, 46, 22, 0, 6, 34, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (107993) 200000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 7), [37, 47, 21, 42, 20, 7, 48], ⟨areaIndex (4, 5, 6), false, ((mkRat (70931) 1000000))⟩⟩]⟩, .interval 19 49⟩

def bittt_node_rpmpmmmmmmEndInput : Box := [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))]

def bittt_node_rpmpmmmmmmEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmpmmmmmmEndSignData1 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmmmmmEndFacts1 : List SFact := bittt_node_rpmpmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts0
theorem bittt_node_rpmpmmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts0 bittt_node_rpmpmmmmmmEndSignData1 = some bittt_node_rpmpmmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmmmmmEndSignData2 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmmmmmEndFacts2 : List SFact := bittt_node_rpmpmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts1
theorem bittt_node_rpmpmmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts1 bittt_node_rpmpmmmmmmEndSignData2 = some bittt_node_rpmpmmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmmmmmEndSignData3 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmmmmmEndFacts3 : List SFact := bittt_node_rpmpmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts2
theorem bittt_node_rpmpmmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts2 bittt_node_rpmpmmmmmmEndSignData3 = some bittt_node_rpmpmmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmmmmmEndSignData4 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmmmmmEndFacts4 : List SFact := bittt_node_rpmpmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts3
theorem bittt_node_rpmpmmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts3 bittt_node_rpmpmmmmmmEndSignData4 = some bittt_node_rpmpmmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmmmmmEndSignData5 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmmmmmEndFacts5 : List SFact := bittt_node_rpmpmmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts4
theorem bittt_node_rpmpmmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts4 bittt_node_rpmpmmmmmmEndSignData5 = some bittt_node_rpmpmmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmmmmmEndSignData6 : List SignStep := (bittt_node_rpmpmmmmmmEnd.signs.drop 40).take 7
def bittt_node_rpmpmmmmmmEndFacts6 : List SFact := bittt_node_rpmpmmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmmmmmEndFacts5
theorem bittt_node_rpmpmmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts5 bittt_node_rpmpmmmmmmEndSignData6 = some bittt_node_rpmpmmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts0 bittt_node_rpmpmmmmmmEnd.signs = some bittt_node_rpmpmmmmmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmmmmmEndSignData1 ++ (bittt_node_rpmpmmmmmmEndSignData2 ++ (bittt_node_rpmpmmmmmmEndSignData3 ++ (bittt_node_rpmpmmmmmmEndSignData4 ++ (bittt_node_rpmpmmmmmmEndSignData5 ++ (bittt_node_rpmpmmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts0 steps = some bittt_node_rpmpmmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmmmmmEndSigns5_checked (bittt_node_rpmpmmmmmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndSeeds_checked : bittt_node_rpmpmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmmEndSeeds0_checked, bittt_node_rpmpmmmmmmEndSeeds1_checked, bittt_node_rpmpmmmmmmEndSeeds2_checked, bittt_node_rpmpmmmmmmEndSeeds3_checked]

def bittt_node_rpmpmmmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (175911) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3852274989) 6250000000))⟩,
    ⟨34, true, ((mkRat (91670792361) 100000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (69248876807) 100000000000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨345, true, ((mkRat (96523159003) 250000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (4315444469) 31250000000))⟩,
    ⟨359, true, ((mkRat (55425020141) 500000000000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨567, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨37, false, ((mkRat (14952935073) 25000000000))⟩,
    ⟨48, false, ((mkRat (74866166783) 100000000000))⟩,
    ⟨57, false, ((mkRat (362552133) 800000000))⟩,
    ⟨137, false, ((mkRat (559197) 1000000))⟩,
    ⟨345, false, ((mkRat (570592196119) 1000000000000))⟩,
    ⟨347, false, ((mkRat (502056572949) 1000000000000))⟩,
    ⟨348, false, ((mkRat (502391590289) 1000000000000))⟩,
    ⟨457, false, ((mkRat (756524392299) 1000000000000))⟩,
    ⟨39, false, ((mkRat (206059) 500000))⟩,
    ⟨59, false, ((mkRat (267191) 1000000))⟩,
    ⟨135, true, ((mkRat (162047) 500000))⟩,
    ⟨479, false, ((mkRat (316057) 1000000))⟩,
    ⟨358, true, ((mkRat (5937) 20000))⟩,
    ⟨467, false, ((mkRat (15381) 40000))⟩,
    ⟨38, true, ((mkRat (52239) 100000))⟩,
    ⟨348, true, ((mkRat (324751) 1000000))⟩,
    ⟨39, true, ((mkRat (266397) 1000000))⟩,
    ⟨359, true, ((mkRat (63211) 500000))⟩,
    ⟨134, true, ((mkRat (19277) 125000))⟩,
    ⟨179, true, ((mkRat (134451) 500000))⟩,
    ⟨57, true, ((mkRat (16319) 40000))⟩,
    ⟨379, true, ((mkRat (68363) 500000))⟩,
    ⟨139, true, ((mkRat (29839) 250000))⟩,
    ⟨135, false, ((mkRat (379347) 1000000))⟩,
    ⟨137, true, ((mkRat (107993) 200000))⟩,
    ⟨456, false, ((mkRat (70931) 1000000))⟩]
theorem bittt_node_rpmpmmmmmmEndRecords_eq : bittt_node_rpmpmmmmmmEndRecords = bittt_node_rpmpmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmmmmmEndArea0_checked :
    bittt_node_rpmpmmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 bittt_node_rpmpmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndArea1_checked :
    bittt_node_rpmpmmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 bittt_node_rpmpmmmmmmEndRecords (12,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmmmmmEndArea_checked :
    bittt_node_rpmpmmmmmmEnd.area.check .bittt bittt_node_rpmpmmmmmmEndInput bittt_node_rpmpmmmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmmmmmEndRecords [(0, 12), (12, 6)] bittt_node_rpmpmmmmmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmmmmmEndArea0_checked, bittt_node_rpmpmmmmmmEndArea1_checked]

theorem bittt_node_rpmpmmmmmmEnd_checked : bittt_node_rpmpmmmmmmEnd.check .bittt bittt_node_rpmpmmmmmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmmmmmEndSigns_checked bittt_node_rpmpmmmmmmEndArea_checked
  rw [← bittt_node_rpmpmmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmmmmm : Branch :=
  .area bittt_node_rpmpmmmmmmEnd

theorem bittt_node_rpmpmmmmmm_checked : bittt_node_rpmpmmmmmm.check .bittt [((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (175911) 250000), (mkRat (226437) 250000)), ((mkRat (313773) 1000000), (mkRat (39631) 100000)), ((mkRat (102183) 1000000), (mkRat (210169) 1000000)), ((mkRat (15383) 31250), (mkRat (621669) 1000000)), ((mkRat (102183) 1000000), (mkRat (9603) 62500)), ((mkRat (181629) 500000), (mkRat (65211) 125000)), ((mkRat (476341) 1000000), (mkRat (627763) 1000000)), ((mkRat (21899) 25000), 1), ((mkRat (155727) 250000), (mkRat (87297) 100000)), ((mkRat (132119) 200000), (mkRat (83429) 100000)), ((mkRat (83799) 100000), 1), ((mkRat (682377) 1000000), (mkRat (25131) 31250)), ((mkRat (140929) 250000), (mkRat (764889) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmpmmmmmmEnd.check .bittt bittt_node_rpmpmmmmmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 3, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmpmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
