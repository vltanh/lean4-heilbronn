module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmpmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-13330778583) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-23028064821) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-3237391373) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-26617779221) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-170871503631) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-208726634067) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-65283742909) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (7104786681) 250000000000)),
    .box (1, 7, 9) true ((mkRat (3845170673) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-19041571557) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (26162062407) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-45345348039) 500000000000)),
    .box (3, 6, 8) false ((mkRat (10751982067) 200000000000)),
    .box (6, 7, 9) true ((mkRat (92327044131) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (597156316357) 1000000000000)),
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (28150060679) 50000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (429841) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (47603717517) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (86681) 500000))),
    (.floor (0, 4, 7) false, ((mkRat (16069263563) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (354787) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246814037143) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233439935983) 250000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (373235210349) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239151511393) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193611500233) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (63801997451) 100000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (597156316357) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6287269681) 15625000000)))], #[⟨.relation (.fan (0, 7, 8) 6), [32, 6, 24], ⟨areaIndex (0, 6, 8), false, ((mkRat (588447) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [32, 9, 27], ⟨areaIndex (0, 7, 9), false, ((mkRat (588447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [2, 8, 3, 5, 31], ⟨areaIndex (0, 3, 8), true, ((mkRat (755009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 0, 11, 2, 33], ⟨areaIndex (0, 3, 6), true, ((mkRat (25179) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [16, 11, 15, 13, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (141827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [19, 4, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (158939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [35, 37, 23, 8, 4], ⟨areaIndex (7, 8, 9), false, ((mkRat (214373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 7⟩), [19, 7, 40, 8, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (66599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [40, 9, 38, 26, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (70869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [21, 9, 5, 26, 36], ⟨areaIndex (4, 8, 9), true, ((mkRat (20033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [8, 26, 9, 43, 42], ⟨areaIndex (0, 6, 8), true, ((mkRat (358857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [8, 26, 9, 43, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (32683) 250000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [47, 2, 45, 3, 23, 38, 35], ⟨areaIndex (0, 3, 9), true, ((mkRat (21079) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [15, 8, 17, 5, 41, 46, 29], ⟨areaIndex (4, 6, 7), true, ((mkRat (82769) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [49, 9, 25, 5, 23, 46, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (105577) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 8 9), [44, 1, 9, 10, 48, 14, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (94389) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [46, 23, 26, 4, 9, 49, 35], ⟨areaIndex (0, 6, 9), true, ((mkRat (19181) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [12, 45, 19, 51, 13, 23, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (8479) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 7 8), [3, 26, 19, 52, 8, 18, 29], ⟨areaIndex (6, 7, 9), true, ((mkRat (14619) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 47, 5, 20, 38, 23, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (12091) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [2, 26, 15, 9, 39, 45, 30], ⟨areaIndex (3, 8, 9), true, ((mkRat (157231) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 6 7), [49, 9, 6, 45, 4, 26, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (463829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [55, 2, 29], ⟨areaIndex (0, 4, 8), true, ((mkRat (202613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [18, 39, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (37583) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [56, 59, 9], ⟨areaIndex (0, 3, 8), true, ((mkRat (851559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [6, 52, 54], ⟨areaIndex (0, 7, 9), true, ((mkRat (32303) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 52, 26], ⟨areaIndex (0, 6, 8), true, ((mkRat (15403) 31250))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [32, 61, 9], ⟨areaIndex (7, 8, 9), false, ((mkRat (164599) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [53, 56, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (13343) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [45, 50, 26], ⟨areaIndex (4, 6, 8), true, ((mkRat (149371) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [65, 35], ⟨areaIndex (4, 6, 7), true, ((mkRat (36247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [28, 15, 57, 39, 60, 64], ⟨areaIndex (3, 6, 8), true, ((mkRat (83667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [29, 67, 62, 39, 2, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (589979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [29, 56, 9, 59, 58, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (110759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 8, 9, true⟩, [31, 66, 6, 68, 9, 69, 63], ⟨areaIndex (6, 8, 9), false, ((mkRat (44513) 500000))⟩⟩]⟩, .interval 26 70⟩

def ppmp_node_rmppmpmpEndInput : Box := [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))]

def ppmp_node_rmppmpmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmppmpmpEndSignData1 : List SignStep := (ppmp_node_rmppmpmpEnd.signs.drop 0).take 8
def ppmp_node_rmppmpmpEndFacts1 : List SFact := ppmp_node_rmppmpmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmpEndFacts0
theorem ppmp_node_rmppmpmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts0 ppmp_node_rmppmpmpEndSignData1 = some ppmp_node_rmppmpmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmpmpEndSignData2 : List SignStep := (ppmp_node_rmppmpmpEnd.signs.drop 8).take 8
def ppmp_node_rmppmpmpEndFacts2 : List SFact := ppmp_node_rmppmpmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmpEndFacts1
theorem ppmp_node_rmppmpmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts1 ppmp_node_rmppmpmpEndSignData2 = some ppmp_node_rmppmpmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmpmpEndSignData3 : List SignStep := (ppmp_node_rmppmpmpEnd.signs.drop 16).take 7
def ppmp_node_rmppmpmpEndFacts3 : List SFact := ppmp_node_rmppmpmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmpEndFacts2
theorem ppmp_node_rmppmpmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts2 ppmp_node_rmppmpmpEndSignData3 = some ppmp_node_rmppmpmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts0 ppmp_node_rmppmpmpEnd.signs = some ppmp_node_rmppmpmpEndFacts3 := by
  let chunks := ppmp_node_rmppmpmpEndSignData1 ++ (ppmp_node_rmppmpmpEndSignData2 ++ (ppmp_node_rmppmpmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts0 steps = some ppmp_node_rmppmpmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmpmpEndSigns1_checked (replaySigns_compose ppmp_node_rmppmpmpEndSigns2_checked (ppmp_node_rmppmpmpEndSigns3_checked)))

theorem ppmp_node_rmppmpmpEndSeeds0_checked :
    (listSlice ppmp_node_rmppmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSeeds1_checked :
    (listSlice ppmp_node_rmppmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSeeds2_checked :
    (listSlice ppmp_node_rmppmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSeeds3_checked :
    (listSlice ppmp_node_rmppmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSeeds4_checked :
    (listSlice ppmp_node_rmppmpmpEnd.area.seeds (32,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndSeeds_checked : ppmp_node_rmppmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpmpEndSeeds0_checked, ppmp_node_rmppmpmpEndSeeds1_checked, ppmp_node_rmppmpmpEndSeeds2_checked, ppmp_node_rmppmpmpEndSeeds3_checked, ppmp_node_rmppmpmpEndSeeds4_checked]

def ppmp_node_rmppmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (429841) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (47603717517) 50000000000))⟩,
    ⟨37, true, ((mkRat (86681) 500000))⟩,
    ⟨47, true, ((mkRat (16069263563) 20000000000))⟩,
    ⟨48, true, ((mkRat (354787) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (246814037143) 250000000000))⟩,
    ⟨38, false, ((mkRat (233439935983) 250000000000))⟩,
    ⟨46, false, ((mkRat (373235210349) 500000000000))⟩,
    ⟨47, false, ((mkRat (239151511393) 250000000000))⟩,
    ⟨78, false, ((mkRat (193611500233) 250000000000))⟩,
    ⟨134, false, ((mkRat (63801997451) 100000000000))⟩,
    ⟨178, false, ((mkRat (597156316357) 1000000000000))⟩,
    ⟨478, false, ((mkRat (6287269681) 15625000000))⟩,
    ⟨68, false, ((mkRat (588447) 1000000))⟩,
    ⟨79, false, ((mkRat (588447) 1000000))⟩,
    ⟨38, true, ((mkRat (755009) 1000000))⟩,
    ⟨36, true, ((mkRat (25179) 125000))⟩,
    ⟨368, true, ((mkRat (141827) 1000000))⟩,
    ⟨347, true, ((mkRat (158939) 1000000))⟩,
    ⟨789, false, ((mkRat (214373) 1000000))⟩,
    ⟨678, true, ((mkRat (66599) 500000))⟩,
    ⟨389, true, ((mkRat (70869) 500000))⟩,
    ⟨489, true, ((mkRat (20033) 200000))⟩,
    ⟨68, true, ((mkRat (358857) 1000000))⟩,
    ⟨789, true, ((mkRat (32683) 250000))⟩,
    ⟨39, true, ((mkRat (21079) 40000))⟩,
    ⟨467, true, ((mkRat (82769) 500000))⟩,
    ⟨469, true, ((mkRat (105577) 1000000))⟩,
    ⟨149, true, ((mkRat (94389) 1000000))⟩,
    ⟨69, true, ((mkRat (19181) 62500))⟩,
    ⟨349, true, ((mkRat (8479) 50000))⟩,
    ⟨679, true, ((mkRat (14619) 125000))⟩,
    ⟨348, true, ((mkRat (12091) 31250))⟩,
    ⟨389, true, ((mkRat (157231) 1000000))⟩,
    ⟨46, true, ((mkRat (463829) 1000000))⟩,
    ⟨48, true, ((mkRat (202613) 500000))⟩,
    ⟨39, true, ((mkRat (37583) 62500))⟩,
    ⟨38, true, ((mkRat (851559) 1000000))⟩,
    ⟨79, true, ((mkRat (32303) 62500))⟩,
    ⟨68, true, ((mkRat (15403) 31250))⟩,
    ⟨789, false, ((mkRat (164599) 1000000))⟩,
    ⟨348, true, ((mkRat (13343) 31250))⟩,
    ⟨468, true, ((mkRat (149371) 500000))⟩,
    ⟨467, true, ((mkRat (36247) 200000))⟩,
    ⟨368, true, ((mkRat (83667) 500000))⟩,
    ⟨46, true, ((mkRat (589979) 1000000))⟩,
    ⟨489, true, ((mkRat (110759) 1000000))⟩,
    ⟨689, false, ((mkRat (44513) 500000))⟩]
theorem ppmp_node_rmppmpmpEndRecords_eq : ppmp_node_rmppmpmpEndRecords = ppmp_node_rmppmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmpmpEndArea0_checked :
    ppmp_node_rmppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 ppmp_node_rmppmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndArea1_checked :
    ppmp_node_rmppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 ppmp_node_rmppmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndArea2_checked :
    ppmp_node_rmppmpmpEnd.area.checkSlice .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 ppmp_node_rmppmpmpEndRecords (24,11) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmpEndArea_checked :
    ppmp_node_rmppmpmpEnd.area.check .ppmp ppmp_node_rmppmpmpEndInput ppmp_node_rmppmpmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmpmpEndRecords [(0, 12), (12, 12), (24, 11)] ppmp_node_rmppmpmpEndRecords_eq (by decide +kernel) ppmp_node_rmppmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpmpEndArea0_checked, ppmp_node_rmppmpmpEndArea1_checked, ppmp_node_rmppmpmpEndArea2_checked]

theorem ppmp_node_rmppmpmpEnd_checked : ppmp_node_rmppmpmpEnd.check .ppmp ppmp_node_rmppmpmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmpmpEndSigns_checked ppmp_node_rmppmpmpEndArea_checked
  rw [← ppmp_node_rmppmpmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmpmp : Branch :=
  .area ppmp_node_rmppmpmpEnd

theorem ppmp_node_rmppmpmp_checked : ppmp_node_rmppmpmp.check .ppmp [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmppmpmpEnd.check .ppmp ppmp_node_rmppmpmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmppmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
