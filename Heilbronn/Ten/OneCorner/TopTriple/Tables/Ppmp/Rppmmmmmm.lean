module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (1306063791) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-16708943751) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-256790230289) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-130226890937) 500000000000)),
    .box (0, 6, 8) true ((mkRat (35450173603) 500000000000)),
    .box (0, 6, 9) true ((mkRat (73814433019) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-174936713513) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-46678157077) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-98624939247) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (240921861) 62500000000)),
    .box (1, 6, 8) true ((mkRat (-177674635153) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-14742111393) 500000000000)),
    .box (1, 7, 9) true ((mkRat (73372420427) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-3983384897) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-79051991671) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-177340869) 200000000000)),
    .box (3, 6, 9) false ((mkRat (42499342323) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-3185471) 195312500)),
    .box (4, 6, 9) true ((mkRat (14450263197) 250000000000)),
    .box (6, 7, 9) true ((mkRat (-384533907) 62500000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (132670438527) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (69756442987) 250000000000))),
    (.floor (0, 2, 4) true, ((mkRat (408613) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (348574266071) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (56609653633) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (118702730261) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (16706279303) 25000000000))),
    (.floor (0, 3, 9) true, ((mkRat (16708943751) 31250000000))),
    (.floor (0, 4, 7) false, ((mkRat (363578672811) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (130226890937) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (26903273003) 200000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (29205044541) 40000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24009653113) 125000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (256449732263) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (10245326843) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (1865857771) 2000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (16384104983) 20000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (476702819829) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (362483556641) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (72474100089) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (51587953071) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (709781) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (13928050641) 31250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (12636231143) 20000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (389795400237) 1000000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [19, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (18601) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [31, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (446453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 31, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (67371) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [43, 26, 31], ⟨areaIndex (2, 4, 9), false, ((mkRat (523781) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [50, 21, 25], ⟨areaIndex (4, 6, 9), false, ((mkRat (337781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 13, 7, 11, 36], ⟨areaIndex (0, 4, 6), true, ((mkRat (76103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [21, 5, 25, 3, 50], ⟨areaIndex (0, 2, 6), true, ((mkRat (15351) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [21, 16, 24, 15, 43], ⟨areaIndex (1, 2, 6), true, ((mkRat (108557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 8, 9⟩), [23, 16, 26, 15, 43], ⟨areaIndex (1, 2, 9), true, ((mkRat (145211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [22, 25, 21, 26, 50], ⟨areaIndex (2, 6, 8), true, ((mkRat (27947) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [27, 8, 28, 6, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (178101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [30, 0, 18, 11, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (141519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [57, 48, 29, 6, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (90323) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 48, 31, 11, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (280007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 11, 29, 8, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (40143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 11, 29, 8, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (326379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [30, 62, 11, 32, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (251359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [22, 14, 31, 4, 40], ⟨areaIndex (2, 8, 9), true, ((mkRat (133743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [22, 19, 64, 17, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (93263) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [21, 10, 25, 6, 51, 34, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (139677) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [29, 66, 28, 52, 59, 13, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (113171) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [54, 63, 25, 1, 55, 13, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (40417) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [21, 63, 25, 11, 23, 13, 35], ⟨areaIndex (4, 6, 9), true, ((mkRat (45603) 200000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [61, 56, 29, 20, 28, 21, 45], ⟨areaIndex (2, 6, 7), true, ((mkRat (24787) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [47, 30, 19, 11, 14, 58, 46], ⟨areaIndex (0, 1, 9), true, ((mkRat (318203) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [8, 65, 28, 60, 9, 30, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (31517) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [56, 53, 67], ⟨areaIndex (0, 2, 8), true, ((mkRat (97777) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [72, 6, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (288001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [25, 54, 68], ⟨areaIndex (1, 2, 9), true, ((mkRat (201821) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [21, 25, 69], ⟨areaIndex (2, 4, 9), true, ((mkRat (82803) 200000))⟩⟩,
    ⟨.support (.relation (.supportQuad (2, 8, 4, 1) [6, 9] true 2)) ⟨areaIndex (1, 2, 8), areaIndex (2, 4, 8), areaIndex (1, 2, 4), (mkRat (897) 1000)⟩, [16, 43], ⟨areaIndex (1, 2, 4), true, ((mkRat (144849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 4, false⟩, [33, 19, 14, 71, 3, 77, 43], ⟨areaIndex (2, 4, 9), false, ((mkRat (458467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [33, 19, 14, 71, 73, 16], ⟨areaIndex (2, 8, 9), true, ((mkRat (15067) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 8, 9, false⟩, [35, 70, 13, 53, 14, 79, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (3233) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [40, 65, 14, 74, 73, 22], ⟨areaIndex (2, 8, 9), true, ((mkRat (151919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [42, 81, 19, 75, 17, 22], ⟨areaIndex (4, 8, 9), true, ((mkRat (95311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 2, 8, true⟩, [43, 82, 81, 76, 43], ⟨areaIndex (2, 8, 9), false, ((mkRat (40091) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 8, 9, true⟩, [78, 69, 25, 21, 83, 82], ⟨areaIndex (6, 8, 9), false, ((mkRat (99797) 1000000))⟩⟩]⟩, .interval 80 84⟩

def ppmp_node_rppmmmmmmEndInput : Box := [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))]

def ppmp_node_rppmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))))

def ppmp_node_rppmmmmmmEndSignData1 : List SignStep := (ppmp_node_rppmmmmmmEnd.signs.drop 0).take 8
def ppmp_node_rppmmmmmmEndFacts1 : List SFact := ppmp_node_rppmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmmmEndFacts0
theorem ppmp_node_rppmmmmmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts0 ppmp_node_rppmmmmmmEndSignData1 = some ppmp_node_rppmmmmmmEndFacts1 := by
  decide +kernel

def ppmp_node_rppmmmmmmEndSignData2 : List SignStep := (ppmp_node_rppmmmmmmEnd.signs.drop 8).take 8
def ppmp_node_rppmmmmmmEndFacts2 : List SFact := ppmp_node_rppmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmmmEndFacts1
theorem ppmp_node_rppmmmmmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts1 ppmp_node_rppmmmmmmEndSignData2 = some ppmp_node_rppmmmmmmEndFacts2 := by
  decide +kernel

def ppmp_node_rppmmmmmmEndSignData3 : List SignStep := (ppmp_node_rppmmmmmmEnd.signs.drop 16).take 6
def ppmp_node_rppmmmmmmEndFacts3 : List SFact := ppmp_node_rppmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmmmmmmEndFacts2
theorem ppmp_node_rppmmmmmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts2 ppmp_node_rppmmmmmmEndSignData3 = some ppmp_node_rppmmmmmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts0 ppmp_node_rppmmmmmmEnd.signs = some ppmp_node_rppmmmmmmEndFacts3 := by
  let chunks := ppmp_node_rppmmmmmmEndSignData1 ++ (ppmp_node_rppmmmmmmEndSignData2 ++ (ppmp_node_rppmmmmmmEndSignData3))
  have hSteps : chunks = ppmp_node_rppmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts0 steps = some ppmp_node_rppmmmmmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rppmmmmmmEndSigns1_checked (replaySigns_compose ppmp_node_rppmmmmmmEndSigns2_checked (ppmp_node_rppmmmmmmEndSigns3_checked)))

theorem ppmp_node_rppmmmmmmEndSeeds0_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds1_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds2_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds3_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds4_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds5_checked :
    (listSlice ppmp_node_rppmmmmmmEnd.area.seeds (40,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndSeeds_checked : ppmp_node_rppmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmmmmEndSeeds0_checked, ppmp_node_rppmmmmmmEndSeeds1_checked, ppmp_node_rppmmmmmmEndSeeds2_checked, ppmp_node_rppmmmmmmEndSeeds3_checked, ppmp_node_rppmmmmmmEndSeeds4_checked, ppmp_node_rppmmmmmmEndSeeds5_checked]

def ppmp_node_rppmmmmmmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (132670438527) 250000000000))⟩,
    ⟨19, true, ((mkRat (69756442987) 250000000000))⟩,
    ⟨24, true, ((mkRat (408613) 1000000))⟩,
    ⟨28, true, ((mkRat (348574266071) 1000000000000))⟩,
    ⟨29, true, ((mkRat (56609653633) 200000000000))⟩,
    ⟨34, true, ((mkRat (118702730261) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (16706279303) 25000000000))⟩,
    ⟨39, true, ((mkRat (16708943751) 31250000000))⟩,
    ⟨47, true, ((mkRat (363578672811) 500000000000))⟩,
    ⟨49, true, ((mkRat (130226890937) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (26903273003) 200000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (29205044541) 40000000000))⟩,
    ⟨23, false, ((mkRat (24009653113) 125000000000))⟩,
    ⟨27, false, ((mkRat (256449732263) 500000000000))⟩,
    ⟨37, false, ((mkRat (10245326843) 20000000000))⟩,
    ⟨38, false, ((mkRat (1865857771) 2000000000))⟩,
    ⟨39, false, ((mkRat (16384104983) 20000000000))⟩,
    ⟨47, false, ((mkRat (476702819829) 500000000000))⟩,
    ⟨48, false, ((mkRat (362483556641) 500000000000))⟩,
    ⟨78, false, ((mkRat (72474100089) 100000000000))⟩,
    ⟨128, false, ((mkRat (51587953071) 62500000000))⟩,
    ⟨248, false, ((mkRat (709781) 1000000))⟩,
    ⟨347, false, ((mkRat (13928050641) 31250000000))⟩,
    ⟨348, false, ((mkRat (12636231143) 20000000000))⟩,
    ⟨478, false, ((mkRat (389795400237) 1000000000000))⟩,
    ⟨18, true, ((mkRat (18601) 40000))⟩,
    ⟨48, true, ((mkRat (446453) 1000000))⟩,
    ⟨49, false, ((mkRat (67371) 125000))⟩,
    ⟨249, false, ((mkRat (523781) 1000000))⟩,
    ⟨469, false, ((mkRat (337781) 1000000))⟩,
    ⟨46, true, ((mkRat (76103) 250000))⟩,
    ⟨26, true, ((mkRat (15351) 125000))⟩,
    ⟨126, true, ((mkRat (108557) 1000000))⟩,
    ⟨129, true, ((mkRat (145211) 500000))⟩,
    ⟨268, true, ((mkRat (27947) 200000))⟩,
    ⟨347, true, ((mkRat (178101) 1000000))⟩,
    ⟨147, true, ((mkRat (141519) 1000000))⟩,
    ⟨348, true, ((mkRat (90323) 250000))⟩,
    ⟨49, true, ((mkRat (280007) 1000000))⟩,
    ⟨347, true, ((mkRat (40143) 200000))⟩,
    ⟨78, true, ((mkRat (326379) 1000000))⟩,
    ⟨79, true, ((mkRat (251359) 1000000))⟩,
    ⟨289, true, ((mkRat (133743) 1000000))⟩,
    ⟨489, true, ((mkRat (93263) 1000000))⟩,
    ⟨36, true, ((mkRat (139677) 1000000))⟩,
    ⟨68, true, ((mkRat (113171) 500000))⟩,
    ⟨169, true, ((mkRat (40417) 200000))⟩,
    ⟨469, true, ((mkRat (45603) 200000))⟩,
    ⟨267, true, ((mkRat (24787) 250000))⟩,
    ⟨19, true, ((mkRat (318203) 1000000))⟩,
    ⟨349, true, ((mkRat (31517) 200000))⟩,
    ⟨28, true, ((mkRat (97777) 200000))⟩,
    ⟨49, true, ((mkRat (288001) 1000000))⟩,
    ⟨129, true, ((mkRat (201821) 500000))⟩,
    ⟨249, true, ((mkRat (82803) 200000))⟩,
    ⟨124, true, ((mkRat (144849) 1000000))⟩,
    ⟨249, false, ((mkRat (458467) 1000000))⟩,
    ⟨289, true, ((mkRat (15067) 100000))⟩,
    ⟨689, true, ((mkRat (3233) 31250))⟩,
    ⟨289, true, ((mkRat (151919) 1000000))⟩,
    ⟨489, true, ((mkRat (95311) 1000000))⟩,
    ⟨289, false, ((mkRat (40091) 200000))⟩,
    ⟨689, false, ((mkRat (99797) 1000000))⟩]
theorem ppmp_node_rppmmmmmmEndRecords_eq : ppmp_node_rppmmmmmmEndRecords = ppmp_node_rppmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmmmmmmEndArea0_checked :
    ppmp_node_rppmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 ppmp_node_rppmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndArea1_checked :
    ppmp_node_rppmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 ppmp_node_rppmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndArea2_checked :
    ppmp_node_rppmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 ppmp_node_rppmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndArea3_checked :
    ppmp_node_rppmmmmmmEnd.area.checkSlice .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 ppmp_node_rppmmmmmmEndRecords (36,2) = true := by
  decide +kernel

theorem ppmp_node_rppmmmmmmEndArea_checked :
    ppmp_node_rppmmmmmmEnd.area.check .ppmp ppmp_node_rppmmmmmmEndInput ppmp_node_rppmmmmmmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 2)] ppmp_node_rppmmmmmmEndRecords_eq (by decide +kernel) ppmp_node_rppmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmmmmmmEndArea0_checked, ppmp_node_rppmmmmmmEndArea1_checked, ppmp_node_rppmmmmmmEndArea2_checked, ppmp_node_rppmmmmmmEndArea3_checked]

theorem ppmp_node_rppmmmmmmEnd_checked : ppmp_node_rppmmmmmmEnd.check .ppmp ppmp_node_rppmmmmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rppmmmmmmEndSigns_checked ppmp_node_rppmmmmmmEndArea_checked
  rw [← ppmp_node_rppmmmmmmEndRecords_eq]
  decide +kernel

def ppmp_node_rppmmmmmm : Branch :=
  .area ppmp_node_rppmmmmmmEnd

theorem ppmp_node_rppmmmmmm_checked : ppmp_node_rppmmmmmm.check .ppmp [((mkRat (153967) 250000), (mkRat (179583) 200000)), ((mkRat (408613) 1000000), (mkRat (845083) 1000000)), ((mkRat (2197) 20000), (mkRat (28411) 125000)), ((mkRat (51677) 500000), (mkRat (221649) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (359777) 1000000), (mkRat (162581) 200000)), ((mkRat (132521) 1000000), (mkRat (464639) 1000000)), ((mkRat (861681) 1000000), 1), ((mkRat (450823) 1000000), (mkRat (303461) 500000)), ((mkRat (61057) 100000), (mkRat (162627) 200000)), ((mkRat (853067) 1000000), 1), ((mkRat (453061) 1000000), (mkRat (173809) 250000)), ((mkRat (138541) 200000), (mkRat (434487) 500000))] (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rppmmmmmmEnd.check .ppmp ppmp_node_rppmmmmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rppmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
