module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmmmmHHL of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmmmHHLEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183615761317) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-16923494727) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-191924042497) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-177484168341) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-43481889459) 100000000000)),
    .box (0, 6, 8) true ((mkRat (-10584220609) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-588472012237) 2000000000000)),
    .box (1, 3, 5) false ((mkRat (-87052440643) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-104740200781) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (-3723090197) 500000000000)),
    .box (1, 5, 7) true ((mkRat (-162972707897) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-6589542879) 50000000000)),
    .box (1, 5, 9) true ((mkRat (-104842314801) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-6760147259) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-218167144061) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-14847978403) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-5214427369) 80000000000)),
    .box (2, 4, 5) true ((mkRat (-43551514447) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-3166070157) 25000000000)),
    .box (2, 5, 6) false ((mkRat (1896370783) 100000000000)),
    .box (2, 5, 7) false ((mkRat (-128674304649) 400000000000)),
    .box (2, 5, 8) false ((mkRat (-337347283869) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-97849198999) 400000000000)),
    .box (2, 7, 9) true ((mkRat (580698923) 12500000000)),
    .box (3, 4, 5) true ((mkRat (-92518625787) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-106029578317) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-357224289457) 2000000000000)),
    .box (3, 6, 8) false ((mkRat (-12976968407) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (47809111) 1953125000)),
    .box (4, 5, 7) true ((mkRat (-314865780113) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-206584623759) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-631644069) 5000000000)),
    .box (4, 6, 9) true ((mkRat (42475140537) 2000000000000)),
    .box (5, 8, 9) false ((mkRat (-20955052787) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (36091687943) 500000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(2, 4, 8), [6], 9, ((2, 8, 9), false)⟩ false ((mkRat (593523) 1000000)),
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (84920909383) 125000000000)),
    .capacity ⟨(6, 8, 9), [], 2, ((2, 6, 9), false)⟩ false ((mkRat (127940621773) 500000000000))],
    ⟨[(.floor (0, 2, 7) true, ((mkRat (795546796969) 2000000000000))),
    (.floor (0, 2, 8) true, ((mkRat (582887015967) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (143357085881) 400000000000))),
    (.floor (0, 3, 4) true, ((mkRat (472327846329) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (205139) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (47763738577) 62500000000))),
    (.floor (0, 3, 9) true, ((mkRat (191924042497) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 8) true .box, ((mkRat (942720473751) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (60265690601) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (774265583713) 2000000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (375171476373) 500000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (104935041513) 200000000000)))], #[⟨.relation (.fan (2, 3, 8) 9), [24, 14, 18], ⟨areaIndex (2, 3, 9), false, ((mkRat (201133) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [25, 15, 17], ⟨areaIndex (5, 6, 8), false, ((mkRat (378343) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [26, 21, 19], ⟨areaIndex (5, 8, 9), false, ((mkRat (84669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 8, 5, 7, 23], ⟨areaIndex (0, 3, 5), true, ((mkRat (263707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 5⟩), [12, 8, 16, 1, 22], ⟨areaIndex (2, 5, 8), true, ((mkRat (3653) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [22, 28, 17, 8, 16], ⟨areaIndex (0, 6, 8), false, ((mkRat (476549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 9⟩), [14, 16, 31, 18, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (7899) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [14, 6, 18, 2, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (343197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 5, 7, 8⟩), [34, 19, 9, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (119779) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [33, 35, 18, 0, 14, 4, 27], ⟨areaIndex (0, 7, 8), true, ((mkRat (140447) 250000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 8), [30, 13, 16, 0, 8, 11, 22], ⟨areaIndex (2, 5, 7), true, ((mkRat (190023) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [10, 16, 20, 30, 36, 15, 32], ⟨areaIndex (3, 5, 7), true, ((mkRat (19973) 50000))⟩⟩,
    ⟨.relation (.six 5 7 2 3 8 9), [27, 26, 18, 37, 14, 38, 19], ⟨areaIndex (2, 3, 8), false, ((mkRat (17761) 50000))⟩⟩,
    ⟨.relation (.six 5 7 2 3 8 9), [33, 19, 18, 37, 14, 38, 26], ⟨areaIndex (2, 3, 9), true, ((mkRat (97087) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [40, 14, 18], ⟨areaIndex (2, 3, 8), true, ((mkRat (190087) 500000))⟩⟩]⟩, .interval 41 39⟩

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput : Box := [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478483) 1000000), (mkRat (152963) 200000)), ((mkRat (123521) 500000), (mkRat (473959) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516539) 1000000), (mkRat (43613) 62500)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))]

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData1 = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts1 bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData2 = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts2 bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData3 = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts3 bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData4 = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts4 bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData5 = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts0 bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmmmmHHLEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.seeds (24,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds3_checked]

def bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords : Array Endpoint := #[⟨27, true, ((mkRat (795546796969) 2000000000000))⟩,
    ⟨28, true, ((mkRat (582887015967) 1000000000000))⟩,
    ⟨29, true, ((mkRat (143357085881) 400000000000))⟩,
    ⟨34, true, ((mkRat (472327846329) 500000000000))⟩,
    ⟨37, true, ((mkRat (205139) 500000))⟩,
    ⟨38, true, ((mkRat (47763738577) 62500000000))⟩,
    ⟨39, true, ((mkRat (191924042497) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨38, false, ((mkRat (942720473751) 1000000000000))⟩,
    ⟨48, false, ((mkRat (60265690601) 100000000000))⟩,
    ⟨238, false, ((mkRat (774265583713) 2000000000000))⟩,
    ⟨358, false, ((mkRat (375171476373) 500000000000))⟩,
    ⟨578, false, ((mkRat (104935041513) 200000000000))⟩,
    ⟨239, false, ((mkRat (201133) 1000000))⟩,
    ⟨568, false, ((mkRat (378343) 1000000))⟩,
    ⟨589, false, ((mkRat (84669) 250000))⟩,
    ⟨35, true, ((mkRat (263707) 1000000))⟩,
    ⟨258, true, ((mkRat (3653) 8000))⟩,
    ⟨68, false, ((mkRat (476549) 1000000))⟩,
    ⟨238, true, ((mkRat (7899) 25000))⟩,
    ⟨89, true, ((mkRat (343197) 1000000))⟩,
    ⟨79, true, ((mkRat (119779) 1000000))⟩,
    ⟨78, true, ((mkRat (140447) 250000))⟩,
    ⟨257, true, ((mkRat (190023) 500000))⟩,
    ⟨357, true, ((mkRat (19973) 50000))⟩,
    ⟨238, false, ((mkRat (17761) 50000))⟩,
    ⟨239, true, ((mkRat (97087) 500000))⟩,
    ⟨238, true, ((mkRat (190087) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords_eq : bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords = bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords (12,3) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput bittt_node_rmmppppmmmmpppmmmmmmHHLEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords [(0, 12), (12, 3)] bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmmmHHLEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea0_checked, bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea1_checked]

theorem bittt_node_rmmppppmmmmpppmmmmmmHHLEnd_checked : bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmmmmHHLEndSigns_checked bittt_node_rmmppppmmmmpppmmmmmmHHLEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmmmmHHLEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmmmHHL : Branch :=
  .area bittt_node_rmmppppmmmmpppmmmmmmHHLEnd

theorem bittt_node_rmmppppmmmmpppmmmmmmHHL_checked : bittt_node_rmmppppmmmmpppmmmmmmHHL.check .bittt [((mkRat (347) 500), (mkRat (891757) 1000000)), ((mkRat (1277681) 2000000), (mkRat (419329) 500000)), ((mkRat (110891) 1000000), (mkRat (212371) 1000000)), ((mkRat (20857) 200000), (mkRat (130301) 500000)), ((mkRat (58327) 500000), (mkRat (203673) 1000000)), ((mkRat (22687) 100000), (mkRat (61023) 125000)), ((mkRat (478483) 1000000), (mkRat (152963) 200000)), ((mkRat (123521) 500000), (mkRat (473959) 1000000)), ((mkRat (172489) 200000), 1), ((mkRat (622649) 1000000), (mkRat (35199) 40000)), ((mkRat (516539) 1000000), (mkRat (43613) 62500)), ((mkRat (456207) 500000), 1), ((mkRat (1282017) 2000000), (mkRat (417093) 500000)), ((mkRat (112201) 200000), (mkRat (158241) 200000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmmmmHHLEnd.check .bittt bittt_node_rmmppppmmmmpppmmmmmmHHLEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmmmmHHLEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
