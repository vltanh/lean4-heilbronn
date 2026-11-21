module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (2182945413) 28343750000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (7520372047) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3059320347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (25492797) 31250000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (8781516003) 12500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (398555638347) 500000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [25, 16, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [25, 18, 9], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [28, 18, 15], ⟨areaIndex (5, 7, 9), false, ((mkRat (165261) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [29, 19, 15], ⟨areaIndex (5, 8, 9), false, ((mkRat (53139) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [0, 6, 2, 3, 26], ⟨areaIndex (0, 3, 5), true, ((mkRat (37153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [28, 31, 18, 34, 1], ⟨areaIndex (3, 5, 9), false, ((mkRat (104949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 5, 7, 8, 9⟩), [17, 15, 19, 14, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (113521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [12, 3, 10, 4, 24], ⟨areaIndex (4, 5, 9), true, ((mkRat (204039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 9⟩), [13, 6, 34, 20, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (63827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [14, 5, 34, 21, 29], ⟨areaIndex (0, 5, 7), true, ((mkRat (115647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 9⟩), [10, 20, 13, 37, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (10701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [36, 39, 14, 9, 25], ⟨areaIndex (5, 7, 9), true, ((mkRat (250293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 5, 9⟩), [25, 32, 36, 39, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (74899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 7⟩), [36, 6, 15, 9, 32], ⟨areaIndex (0, 3, 9), true, ((mkRat (165667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 6, 7⟩), [36, 20, 15, 22, 32], ⟨areaIndex (3, 6, 9), true, ((mkRat (27611) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 5, 7, 8⟩), [19, 41, 15, 23, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (115791) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 9), [3, 44, 6, 11, 4, 13, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (110957) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 9), [1, 20, 45, 38, 9, 13, 31], ⟨areaIndex (5, 6, 7), true, ((mkRat (231847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [45, 43, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (5809) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [45, 25, 9], ⟨areaIndex (0, 3, 9), false, ((mkRat (431259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [38, 8, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (156827) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [11, 13, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (29301) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 8, 7, 9) false)) ⟨areaIndex (0, 5, 9), areaIndex (0, 7, 9), areaIndex (0, 5, 7), (mkRat (1023) 1000)⟩, [50, 42], ⟨areaIndex (0, 5, 7), true, ((mkRat (198833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [24, 51, 3, 34, 43, 26], ⟨areaIndex (0, 5, 9), false, ((mkRat (93409) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 3, 4, false⟩, [25, 45, 9, 43, 0, 27], ⟨areaIndex (3, 4, 9), false, ((mkRat (25621) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 7, true⟩, [25, 45, 9, 43, 52, 14], ⟨areaIndex (5, 7, 9), true, ((mkRat (262271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 9, true⟩, [26, 46, 50, 3, 49, 54], ⟨areaIndex (3, 5, 9), false, ((mkRat (31479) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 3, 7, false⟩, [53, 20, 8, 38, 48, 14, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (176229) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 5, 9, false⟩, [28, 47, 57, 13, 56, 55], ⟨areaIndex (5, 6, 9), false, ((mkRat (80467) 1000000))⟩⟩]⟩, .interval 20 58⟩

def bittt_node_rmmppppmmmmpmEndInput : Box := [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmmpmEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmmppppmmmmpmEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpmEndFacts1 : List SFact := bittt_node_rmmppppmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpmEndFacts0
theorem bittt_node_rmmppppmmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts0 bittt_node_rmmppppmmmmpmEndSignData1 = some bittt_node_rmmppppmmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpmEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpmEndFacts2 : List SFact := bittt_node_rmmppppmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpmEndFacts1
theorem bittt_node_rmmppppmmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts1 bittt_node_rmmppppmmmmpmEndSignData2 = some bittt_node_rmmppppmmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpmEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpmEndFacts3 : List SFact := bittt_node_rmmppppmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpmEndFacts2
theorem bittt_node_rmmppppmmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts2 bittt_node_rmmppppmmmmpmEndSignData3 = some bittt_node_rmmppppmmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpmEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpmEndFacts4 : List SFact := bittt_node_rmmppppmmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpmEndFacts3
theorem bittt_node_rmmppppmmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts3 bittt_node_rmmppppmmmmpmEndSignData4 = some bittt_node_rmmppppmmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpmEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpmEnd.signs.drop 32).take 8
def bittt_node_rmmppppmmmmpmEndFacts5 : List SFact := bittt_node_rmmppppmmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpmEndFacts4
theorem bittt_node_rmmppppmmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts4 bittt_node_rmmppppmmmmpmEndSignData5 = some bittt_node_rmmppppmmmmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts0 bittt_node_rmmppppmmmmpmEnd.signs = some bittt_node_rmmppppmmmmpmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpmEndSignData1 ++ (bittt_node_rmmppppmmmmpmEndSignData2 ++ (bittt_node_rmmppppmmmmpmEndSignData3 ++ (bittt_node_rmmppppmmmmpmEndSignData4 ++ (bittt_node_rmmppppmmmmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts0 steps = some bittt_node_rmmppppmmmmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpmEndSigns4_checked (bittt_node_rmmppppmmmmpmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpmEnd.area.seeds (24,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndSeeds_checked : bittt_node_rmmppppmmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpmEndSeeds0_checked, bittt_node_rmmppppmmmmpmEndSeeds1_checked, bittt_node_rmmppppmmmmpmEndSeeds2_checked, bittt_node_rmmppppmmmmpmEndSeeds3_checked]

def bittt_node_rmmppppmmmmpmEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨49, false, ((mkRat (25492797) 31250000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨357, false, ((mkRat (8781516003) 12500000000))⟩,
    ⟨358, false, ((mkRat (398555638347) 500000000000))⟩,
    ⟨36, false, ((mkRat (9081) 20000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨579, false, ((mkRat (165261) 500000))⟩,
    ⟨589, false, ((mkRat (53139) 125000))⟩,
    ⟨35, true, ((mkRat (37153) 125000))⟩,
    ⟨359, false, ((mkRat (104949) 250000))⟩,
    ⟨379, true, ((mkRat (113521) 1000000))⟩,
    ⟨459, true, ((mkRat (204039) 1000000))⟩,
    ⟨56, true, ((mkRat (63827) 500000))⟩,
    ⟨57, true, ((mkRat (115647) 1000000))⟩,
    ⟨456, true, ((mkRat (10701) 100000))⟩,
    ⟨579, true, ((mkRat (250293) 1000000))⟩,
    ⟨79, false, ((mkRat (74899) 200000))⟩,
    ⟨39, true, ((mkRat (165667) 500000))⟩,
    ⟨369, true, ((mkRat (27611) 250000))⟩,
    ⟨379, true, ((mkRat (115791) 1000000))⟩,
    ⟨459, true, ((mkRat (110957) 500000))⟩,
    ⟨567, true, ((mkRat (231847) 1000000))⟩,
    ⟨37, true, ((mkRat (5809) 8000))⟩,
    ⟨39, false, ((mkRat (431259) 1000000))⟩,
    ⟨59, true, ((mkRat (156827) 500000))⟩,
    ⟨345, true, ((mkRat (29301) 100000))⟩,
    ⟨57, true, ((mkRat (198833) 1000000))⟩,
    ⟨59, false, ((mkRat (93409) 200000))⟩,
    ⟨349, false, ((mkRat (25621) 100000))⟩,
    ⟨579, true, ((mkRat (262271) 1000000))⟩,
    ⟨359, false, ((mkRat (31479) 100000))⟩,
    ⟨367, true, ((mkRat (176229) 500000))⟩,
    ⟨569, false, ((mkRat (80467) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpmEndRecords_eq : bittt_node_rmmppppmmmmpmEndRecords = bittt_node_rmmppppmmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpmEndArea0_checked :
    bittt_node_rmmppppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 bittt_node_rmmppppmmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndArea1_checked :
    bittt_node_rmmppppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 bittt_node_rmmppppmmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndArea2_checked :
    bittt_node_rmmppppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 bittt_node_rmmppppmmmmpmEndRecords (24,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpmEndArea_checked :
    bittt_node_rmmppppmmmmpmEnd.area.check .bittt bittt_node_rmmppppmmmmpmEndInput bittt_node_rmmppppmmmmpmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpmEndRecords [(0, 12), (12, 12), (24, 5)] bittt_node_rmmppppmmmmpmEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpmEndArea0_checked, bittt_node_rmmppppmmmmpmEndArea1_checked, bittt_node_rmmppppmmmmpmEndArea2_checked]

theorem bittt_node_rmmppppmmmmpmEnd_checked : bittt_node_rmmppppmmmmpmEnd.check .bittt bittt_node_rmmppppmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpmEndSigns_checked bittt_node_rmmppppmmmmpmEndArea_checked
  rw [← bittt_node_rmmppppmmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpm : Branch :=
  .area bittt_node_rmmppppmmmmpmEnd

theorem bittt_node_rmmppppmmmmpm_checked : bittt_node_rmmppppmmmmpm.check .bittt [((mkRat (327159) 1000000), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (319973) 500000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (823453) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (206091) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (68301) 200000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpmEnd.check .bittt bittt_node_rmmppppmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
