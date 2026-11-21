module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (27433481329) 200000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [35, 25, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (86543) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [38, 21, 12], ⟨areaIndex (1, 4, 6), false, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 10, 6, 8, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [13, 2, 18, 0, 40], ⟨areaIndex (0, 1, 6), true, ((mkRat (26651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 0, 13, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (36469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 0, 13, 5, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [39, 43, 13, 5, 0], ⟨areaIndex (3, 4, 6), false, ((mkRat (170637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 23, 3, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (45441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 7, 26, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [50, 45, 21, 5, 31], ⟨areaIndex (3, 4, 6), true, ((mkRat (31031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [50, 45, 21, 5, 49], ⟨areaIndex (0, 2, 4), true, ((mkRat (405639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [51, 9, 28, 5, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [26, 16, 28, 15, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (313109) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [26, 46, 55, 48, 15, 10, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (13451) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [11, 10, 19, 2, 13, 4, 35], ⟨areaIndex (1, 2, 6), true, ((mkRat (32113) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [47, 10, 52, 2, 13, 8, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (67053) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [47, 10, 52, 2, 13, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (32959) 100000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [50, 10, 21, 59, 19, 8, 32], ⟨areaIndex (3, 4, 6), true, ((mkRat (39083) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [53, 13, 21, 0, 45, 11, 39], ⟨areaIndex (0, 2, 6), true, ((mkRat (172817) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [54, 57, 16, 19, 15, 21, 39], ⟨areaIndex (2, 6, 8), true, ((mkRat (173123) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [21, 14, 58, 20, 57, 51, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (11847) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [14, 30, 26, 17, 15, 29, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (143273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [54, 5, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (316181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [63, 48, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (403039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [64, 27, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (329273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [33, 62, 56, 61, 66, 20, 26], ⟨areaIndex (3, 6, 7), true, ((mkRat (76579) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 3, false⟩, [39, 60, 58, 13, 0, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (15959) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [39, 60, 58, 13, 1, 34], ⟨areaIndex (0, 4, 6), false, ((mkRat (26457) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [68, 69, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (250751) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 69, 10], ⟨areaIndex (3, 6, 7), false, ((mkRat (45957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [35, 70, 5, 10, 69], ⟨areaIndex (0, 4, 7), false, ((mkRat (757849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [72, 34, 60, 71, 69], ⟨areaIndex (3, 4, 7), false, ((mkRat (20557) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [67, 71, 26, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (33341) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [74, 36, 26, 5, 71], ⟨areaIndex (3, 4, 8), false, ((mkRat (55873) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [75, 65, 28, 5, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (114989) 250000))⟩⟩]⟩, .interval 77 76⟩

def ppmp_node_rpmppEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))

def ppmp_node_rpmppEndSignData1 : List SignStep := (ppmp_node_rpmppEnd.signs.drop 0).take 8
def ppmp_node_rpmppEndFacts1 : List SFact := ppmp_node_rpmppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmppEndFacts0
theorem ppmp_node_rpmppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts0 ppmp_node_rpmppEndSignData1 = some ppmp_node_rpmppEndFacts1 := by
  decide +kernel

def ppmp_node_rpmppEndSignData2 : List SignStep := (ppmp_node_rpmppEnd.signs.drop 8).take 8
def ppmp_node_rpmppEndFacts2 : List SFact := ppmp_node_rpmppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmppEndFacts1
theorem ppmp_node_rpmppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts1 ppmp_node_rpmppEndSignData2 = some ppmp_node_rpmppEndFacts2 := by
  decide +kernel

def ppmp_node_rpmppEndSignData3 : List SignStep := (ppmp_node_rpmppEnd.signs.drop 16).take 8
def ppmp_node_rpmppEndFacts3 : List SFact := ppmp_node_rpmppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmppEndFacts2
theorem ppmp_node_rpmppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts2 ppmp_node_rpmppEndSignData3 = some ppmp_node_rpmppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rpmppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts0 ppmp_node_rpmppEnd.signs = some ppmp_node_rpmppEndFacts3 := by
  let chunks := ppmp_node_rpmppEndSignData1 ++ (ppmp_node_rpmppEndSignData2 ++ (ppmp_node_rpmppEndSignData3))
  have hSteps : chunks = ppmp_node_rpmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts0 steps = some ppmp_node_rpmppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rpmppEndSigns1_checked (replaySigns_compose ppmp_node_rpmppEndSigns2_checked (ppmp_node_rpmppEndSigns3_checked)))

theorem ppmp_node_rpmppEndSeeds0_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds1_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds2_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds3_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds4_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds5_checked :
    (listSlice ppmp_node_rpmppEnd.area.seeds (40,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndSeeds_checked : ppmp_node_rpmppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmppEndSeeds0_checked, ppmp_node_rpmppEndSeeds1_checked, ppmp_node_rpmppEndSeeds2_checked, ppmp_node_rpmppEndSeeds3_checked, ppmp_node_rpmppEndSeeds4_checked, ppmp_node_rpmppEndSeeds5_checked]

def ppmp_node_rpmppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (27433481329) 200000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨36, false, ((mkRat (86543) 250000))⟩,
    ⟨146, false, ((mkRat (108267) 250000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨16, true, ((mkRat (26651) 200000))⟩,
    ⟨134, true, ((mkRat (36469) 100000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨346, false, ((mkRat (170637) 500000))⟩,
    ⟨234, true, ((mkRat (45441) 250000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨346, true, ((mkRat (31031) 200000))⟩,
    ⟨24, true, ((mkRat (405639) 1000000))⟩,
    ⟨348, true, ((mkRat (159199) 500000))⟩,
    ⟨178, true, ((mkRat (313109) 1000000))⟩,
    ⟨68, true, ((mkRat (13451) 50000))⟩,
    ⟨126, true, ((mkRat (32113) 250000))⟩,
    ⟨146, true, ((mkRat (67053) 250000))⟩,
    ⟨37, true, ((mkRat (32959) 100000))⟩,
    ⟨346, true, ((mkRat (39083) 200000))⟩,
    ⟨26, true, ((mkRat (172817) 1000000))⟩,
    ⟨268, true, ((mkRat (173123) 1000000))⟩,
    ⟨367, true, ((mkRat (11847) 100000))⟩,
    ⟨349, true, ((mkRat (143273) 1000000))⟩,
    ⟨48, true, ((mkRat (316181) 1000000))⟩,
    ⟨37, true, ((mkRat (403039) 1000000))⟩,
    ⟨348, true, ((mkRat (329273) 1000000))⟩,
    ⟨367, true, ((mkRat (76579) 500000))⟩,
    ⟨36, true, ((mkRat (15959) 62500))⟩,
    ⟨46, false, ((mkRat (26457) 50000))⟩,
    ⟨37, true, ((mkRat (250751) 500000))⟩,
    ⟨367, false, ((mkRat (45957) 250000))⟩,
    ⟨47, false, ((mkRat (757849) 1000000))⟩,
    ⟨347, false, ((mkRat (20557) 62500))⟩,
    ⟨347, true, ((mkRat (33341) 125000))⟩,
    ⟨348, false, ((mkRat (55873) 125000))⟩,
    ⟨348, true, ((mkRat (114989) 250000))⟩]
theorem ppmp_node_rpmppEndRecords_eq : ppmp_node_rpmppEndRecords = ppmp_node_rpmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmppEndArea0_checked :
    ppmp_node_rpmppEnd.area.checkSlice .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 ppmp_node_rpmppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndArea1_checked :
    ppmp_node_rpmppEnd.area.checkSlice .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 ppmp_node_rpmppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndArea2_checked :
    ppmp_node_rpmppEnd.area.checkSlice .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 ppmp_node_rpmppEndRecords (24,11) = true := by
  decide +kernel

theorem ppmp_node_rpmppEndArea_checked :
    ppmp_node_rpmppEnd.area.check .ppmp ppmp_node_rpmppEndInput ppmp_node_rpmppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmppEndRecords [(0, 12), (12, 12), (24, 11)] ppmp_node_rpmppEndRecords_eq (by decide +kernel) ppmp_node_rpmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmppEndArea0_checked, ppmp_node_rpmppEndArea1_checked, ppmp_node_rpmppEndArea2_checked]

theorem ppmp_node_rpmppEnd_checked : ppmp_node_rpmppEnd.check .ppmp ppmp_node_rpmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmppEndSigns_checked ppmp_node_rpmppEndArea_checked
  rw [← ppmp_node_rpmppEndRecords_eq]
  decide +kernel

def ppmp_node_rpmpp : Branch :=
  .area ppmp_node_rpmppEnd

theorem ppmp_node_rpmpp_checked : ppmp_node_rpmpp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))) = true := by
  change ppmp_node_rpmppEnd.check .ppmp ppmp_node_rpmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))) = true
  rw [ppmp_node_rpmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
