module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmppmEnd : AreaLeaf :=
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
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (597156316357) 1000000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (429841) 1000000))),
    (.floor (0, 1, 7) false, ((mkRat (395188508103) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (104853) 250000))),
    (.floor (0, 2, 7) true, ((mkRat (10354338603) 62500000000))),
    (.floor (0, 2, 8) true, ((mkRat (96400065699) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (47603717517) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (86681) 500000))),
    (.floor (0, 3, 9) true, ((mkRat (23028064821) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (16069263563) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (354787) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (450766307601) 1000000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 9) true, ((mkRat (129990764397) 1000000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 8) false, ((mkRat (307654190333) 1000000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (731787189) 4000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (88754433301) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (800881) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (800881) 1000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (688896212413) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246814037143) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233439935983) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193611500233) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (549574029509) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (63801997451) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (420091) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (813370435357) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (597156316357) 1000000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (79896991647) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (64919838931) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (28150060679) 50000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (26035170929) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6287269681) 15625000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (235351157617) 500000000000)))], #[⟨.relation (.fan (0, 2, 9) 6), [42, 26, 12], ⟨areaIndex (0, 2, 6), false, ((mkRat (502897) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 32, 8], ⟨areaIndex (0, 8, 9), false, ((mkRat (380199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [45, 14, 37], ⟨areaIndex (0, 7, 9), false, ((mkRat (588447) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [48, 17, 21], ⟨areaIndex (3, 6, 7), false, ((mkRat (234091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [49, 30, 17], ⟨areaIndex (1, 6, 8), false, ((mkRat (441371) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [49, 32, 22], ⟨areaIndex (1, 3, 9), false, ((mkRat (627371) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [23, 28, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (31599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [6, 14, 8, 10, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (33727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [9, 12, 64, 11, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (21203) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [13, 12, 14, 11, 59], ⟨areaIndex (0, 6, 8), true, ((mkRat (124379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [17, 1, 21, 0, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (36529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [63, 0, 19, 2, 44], ⟨areaIndex (1, 2, 3), true, ((mkRat (214581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [63, 6, 29, 2, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (13999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 7, 31, 6, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (146623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [69, 65, 24, 6, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (4617) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [70, 65, 71, 9, 43], ⟨areaIndex (4, 6, 7), true, ((mkRat (17549) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [71, 21, 72, 17, 60], ⟨areaIndex (1, 4, 6), true, ((mkRat (8943) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [34, 13, 9, 37, 55], ⟨areaIndex (0, 7, 9), true, ((mkRat (21631) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [28, 13, 5, 37, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (192821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [33, 66, 10, 35, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (172623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [33, 75, 10, 37, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (11207) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [28, 19, 32, 16, 51], ⟨areaIndex (2, 3, 8), true, ((mkRat (166563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [31, 20, 33, 19, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (33873) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [17, 9, 21, 6, 60, 38, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (35837) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 8 9), [78, 74, 32, 4, 28, 7, 45], ⟨areaIndex (2, 3, 9), true, ((mkRat (37917) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [3, 17, 24, 0, 80, 68, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (55053) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [3, 17, 24, 0, 80, 68, 57], ⟨areaIndex (1, 3, 4), true, ((mkRat (279381) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [36, 0, 75, 17, 12, 19, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (97589) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [24, 19, 76, 68, 25, 17, 47], ⟨areaIndex (2, 6, 8), true, ((mkRat (204061) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 8 9), [32, 15, 28, 83, 81, 20, 53], ⟨areaIndex (1, 4, 9), true, ((mkRat (123553) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [33, 17, 31, 73, 79, 21, 61], ⟨areaIndex (3, 4, 7), true, ((mkRat (160309) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 24, 17, 3, 67, 69, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (130011) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [88, 28, 12, 78, 8, 85, 41], ⟨areaIndex (3, 6, 9), true, ((mkRat (93113) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 4 7), [3, 31, 9, 78, 4, 79, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (12141) 31250))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [78, 34, 32, 90, 28, 87, 55], ⟨areaIndex (2, 3, 9), true, ((mkRat (203837) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [18, 77, 31, 86, 19, 34, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (44921) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 2 4 6), [24, 13, 80, 27, 82, 33, 56], ⟨areaIndex (0, 2, 4), true, ((mkRat (218789) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [2, 77, 6, 28, 93, 32, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (183667) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [2, 77, 6, 28, 93, 32, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (215127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [94, 39, 43], ⟨areaIndex (0, 2, 4), false, ((mkRat (99679) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [89, 88, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (33703) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 97, 95], ⟨areaIndex (0, 3, 8), true, ((mkRat (6779) 8000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [91, 28, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (389837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [92, 32, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (192377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [96, 24, 80, 82, 98, 99, 100], ⟨areaIndex (3, 6, 8), true, ((mkRat (220267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 3, true⟩, [44, 101, 84, 88, 0, 49], ⟨areaIndex (1, 3, 6), false, ((mkRat (14207) 250000))⟩⟩]⟩, .interval 17 102⟩

def ppmp_node_rmppmppmEndInput : Box := [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))]

def ppmp_node_rmppmppmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmppmppmEndSignData1 : List SignStep := (ppmp_node_rmppmppmEnd.signs.drop 0).take 8
def ppmp_node_rmppmppmEndFacts1 : List SFact := ppmp_node_rmppmppmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppmEndFacts0
theorem ppmp_node_rmppmppmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts0 ppmp_node_rmppmppmEndSignData1 = some ppmp_node_rmppmppmEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmppmEndSignData2 : List SignStep := (ppmp_node_rmppmppmEnd.signs.drop 8).take 8
def ppmp_node_rmppmppmEndFacts2 : List SFact := ppmp_node_rmppmppmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppmEndFacts1
theorem ppmp_node_rmppmppmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts1 ppmp_node_rmppmppmEndSignData2 = some ppmp_node_rmppmppmEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmppmEndSignData3 : List SignStep := (ppmp_node_rmppmppmEnd.signs.drop 16).take 7
def ppmp_node_rmppmppmEndFacts3 : List SFact := ppmp_node_rmppmppmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmppmEndFacts2
theorem ppmp_node_rmppmppmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts2 ppmp_node_rmppmppmEndSignData3 = some ppmp_node_rmppmppmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts0 ppmp_node_rmppmppmEnd.signs = some ppmp_node_rmppmppmEndFacts3 := by
  let chunks := ppmp_node_rmppmppmEndSignData1 ++ (ppmp_node_rmppmppmEndSignData2 ++ (ppmp_node_rmppmppmEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts0 steps = some ppmp_node_rmppmppmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmppmEndSigns1_checked (replaySigns_compose ppmp_node_rmppmppmEndSigns2_checked (ppmp_node_rmppmppmEndSigns3_checked)))

theorem ppmp_node_rmppmppmEndSeeds0_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds1_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds2_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds3_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds4_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds5_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds6_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds7_checked :
    (listSlice ppmp_node_rmppmppmEnd.area.seeds (56,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndSeeds_checked : ppmp_node_rmppmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmppmEndSeeds0_checked, ppmp_node_rmppmppmEndSeeds1_checked, ppmp_node_rmppmppmEndSeeds2_checked, ppmp_node_rmppmppmEndSeeds3_checked, ppmp_node_rmppmppmEndSeeds4_checked, ppmp_node_rmppmppmEndSeeds5_checked, ppmp_node_rmppmppmEndSeeds6_checked, ppmp_node_rmppmppmEndSeeds7_checked]

def ppmp_node_rmppmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (429841) 1000000))⟩,
    ⟨17, true, ((mkRat (395188508103) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (104853) 250000))⟩,
    ⟨27, true, ((mkRat (10354338603) 62500000000))⟩,
    ⟨28, true, ((mkRat (96400065699) 250000000000))⟩,
    ⟨34, true, ((mkRat (47603717517) 50000000000))⟩,
    ⟨37, true, ((mkRat (86681) 500000))⟩,
    ⟨39, true, ((mkRat (23028064821) 50000000000))⟩,
    ⟨47, true, ((mkRat (16069263563) 20000000000))⟩,
    ⟨48, true, ((mkRat (354787) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨128, true, ((mkRat (450766307601) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (129990764397) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (307654190333) 1000000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (731787189) 4000000000))⟩,
    ⟨23, false, ((mkRat (88754433301) 500000000000))⟩,
    ⟨24, false, ((mkRat (800881) 1000000))⟩,
    ⟨28, false, ((mkRat (800881) 1000000))⟩,
    ⟨29, false, ((mkRat (688896212413) 1000000000000))⟩,
    ⟨34, false, ((mkRat (246814037143) 250000000000))⟩,
    ⟨38, false, ((mkRat (233439935983) 250000000000))⟩,
    ⟨78, false, ((mkRat (193611500233) 250000000000))⟩,
    ⟨124, false, ((mkRat (549574029509) 1000000000000))⟩,
    ⟨134, false, ((mkRat (63801997451) 100000000000))⟩,
    ⟨137, false, ((mkRat (420091) 1000000))⟩,
    ⟨138, false, ((mkRat (813370435357) 1000000000000))⟩,
    ⟨178, false, ((mkRat (597156316357) 1000000000000))⟩,
    ⟨189, false, ((mkRat (79896991647) 250000000000))⟩,
    ⟨234, false, ((mkRat (64919838931) 100000000000))⟩,
    ⟨238, false, ((mkRat (28150060679) 50000000000))⟩,
    ⟨278, false, ((mkRat (26035170929) 50000000000))⟩,
    ⟨478, false, ((mkRat (6287269681) 15625000000))⟩,
    ⟨678, false, ((mkRat (235351157617) 500000000000))⟩,
    ⟨26, false, ((mkRat (502897) 1000000))⟩,
    ⟨89, false, ((mkRat (380199) 1000000))⟩,
    ⟨79, false, ((mkRat (588447) 1000000))⟩,
    ⟨367, false, ((mkRat (234091) 1000000))⟩,
    ⟨168, false, ((mkRat (441371) 1000000))⟩,
    ⟨139, false, ((mkRat (627371) 1000000))⟩,
    ⟨238, true, ((mkRat (31599) 100000))⟩,
    ⟨49, true, ((mkRat (33727) 125000))⟩,
    ⟨46, true, ((mkRat (21203) 125000))⟩,
    ⟨68, true, ((mkRat (124379) 1000000))⟩,
    ⟨16, true, ((mkRat (36529) 200000))⟩,
    ⟨123, true, ((mkRat (214581) 1000000))⟩,
    ⟨234, true, ((mkRat (13999) 40000))⟩,
    ⟨347, true, ((mkRat (146623) 1000000))⟩,
    ⟨346, true, ((mkRat (4617) 25000))⟩,
    ⟨467, true, ((mkRat (17549) 100000))⟩,
    ⟨146, true, ((mkRat (8943) 62500))⟩,
    ⟨79, true, ((mkRat (21631) 62500))⟩,
    ⟨89, true, ((mkRat (192821) 1000000))⟩,
    ⟨468, true, ((mkRat (172623) 1000000))⟩,
    ⟨489, true, ((mkRat (11207) 100000))⟩,
    ⟨238, true, ((mkRat (166563) 500000))⟩,
    ⟨348, true, ((mkRat (33873) 100000))⟩,
    ⟨46, true, ((mkRat (35837) 125000))⟩,
    ⟨239, true, ((mkRat (37917) 200000))⟩,
    ⟨26, true, ((mkRat (55053) 250000))⟩,
    ⟨134, true, ((mkRat (279381) 1000000))⟩,
    ⟨68, true, ((mkRat (97589) 500000))⟩,
    ⟨268, true, ((mkRat (204061) 1000000))⟩,
    ⟨149, true, ((mkRat (123553) 1000000))⟩,
    ⟨347, true, ((mkRat (160309) 1000000))⟩,
    ⟨36, true, ((mkRat (130011) 500000))⟩,
    ⟨369, true, ((mkRat (93113) 500000))⟩,
    ⟨247, true, ((mkRat (12141) 31250))⟩,
    ⟨239, true, ((mkRat (203837) 1000000))⟩,
    ⟨349, true, ((mkRat (44921) 250000))⟩,
    ⟨24, true, ((mkRat (218789) 500000))⟩,
    ⟨234, true, ((mkRat (183667) 500000))⟩,
    ⟨89, true, ((mkRat (215127) 1000000))⟩,
    ⟨24, false, ((mkRat (99679) 125000))⟩,
    ⟨39, true, ((mkRat (33703) 62500))⟩,
    ⟨38, true, ((mkRat (6779) 8000))⟩,
    ⟨238, true, ((mkRat (389837) 1000000))⟩,
    ⟨348, true, ((mkRat (192377) 500000))⟩,
    ⟨368, true, ((mkRat (220267) 500000))⟩,
    ⟨136, false, ((mkRat (14207) 250000))⟩]
theorem ppmp_node_rmppmppmEndRecords_eq : ppmp_node_rmppmppmEndRecords = ppmp_node_rmppmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmppmEndArea0_checked :
    ppmp_node_rmppmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 ppmp_node_rmppmppmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndArea1_checked :
    ppmp_node_rmppmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 ppmp_node_rmppmppmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndArea2_checked :
    ppmp_node_rmppmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 ppmp_node_rmppmppmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndArea3_checked :
    ppmp_node_rmppmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 ppmp_node_rmppmppmEndRecords (36,10) = true := by
  decide +kernel

theorem ppmp_node_rmppmppmEndArea_checked :
    ppmp_node_rmppmppmEnd.area.check .ppmp ppmp_node_rmppmppmEndInput ppmp_node_rmppmppmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 10)] ppmp_node_rmppmppmEndRecords_eq (by decide +kernel) ppmp_node_rmppmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmppmEndArea0_checked, ppmp_node_rmppmppmEndArea1_checked, ppmp_node_rmppmppmEndArea2_checked, ppmp_node_rmppmppmEndArea3_checked]

theorem ppmp_node_rmppmppmEnd_checked : ppmp_node_rmppmppmEnd.check .ppmp ppmp_node_rmppmppmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmppmEndSigns_checked ppmp_node_rmppmppmEndArea_checked
  rw [← ppmp_node_rmppmppmEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmppm : Branch :=
  .area ppmp_node_rmppmppmEnd

theorem ppmp_node_rmppmppm_checked : ppmp_node_rmppmppm.check .ppmp [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmppmppmEnd.check .ppmp ppmp_node_rmppmppmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmppmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
