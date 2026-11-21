module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (1504201609) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1529819173) 113375000000)),
    .box (0, 4, 5) false ((mkRat (17463743057) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-4344731661) 56687500000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 2, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((5, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (815771597) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (19927823611) 25000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (70251672811) 100000000000)))], #[⟨.relation (.fan (0, 4, 8) 6), [26, 16, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [26, 19, 9], ⟨areaIndex (0, 4, 9), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [27, 18, 15], ⟨areaIndex (5, 7, 9), false, ((mkRat (425113) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [28, 19, 15], ⟨areaIndex (5, 8, 9), false, ((mkRat (330517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [0, 6, 1, 4, 25], ⟨areaIndex (0, 4, 5), true, ((mkRat (37153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [12, 1, 10, 2, 24], ⟨areaIndex (3, 5, 9), true, ((mkRat (204039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 8, 9⟩), [28, 30, 19, 33, 3], ⟨areaIndex (4, 5, 9), false, ((mkRat (419787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [17, 15, 18, 14, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (1419) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [13, 6, 33, 20, 35], ⟨areaIndex (0, 5, 6), true, ((mkRat (127657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 7, 8⟩), [14, 5, 33, 21, 27], ⟨areaIndex (0, 5, 8), true, ((mkRat (115647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 9⟩), [10, 20, 34, 13, 35], ⟨areaIndex (3, 5, 6), true, ((mkRat (26753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 9⟩), [36, 38, 14, 9, 26], ⟨areaIndex (5, 8, 9), true, ((mkRat (125147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 9⟩), [26, 32, 36, 38, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (187243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 5, 8⟩), [36, 6, 15, 9, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (165669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [36, 20, 15, 22, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (55223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 7, 8⟩), [18, 40, 15, 23, 31], ⟨areaIndex (4, 8, 9), true, ((mkRat (115791) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 9), [1, 43, 6, 11, 2, 13, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (221917) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [3, 20, 44, 37, 9, 13, 30], ⟨areaIndex (5, 6, 8), true, ((mkRat (4637) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [44, 42, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (726129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [37, 8, 20], ⟨areaIndex (0, 5, 9), true, ((mkRat (313657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [11, 39, 13], ⟨areaIndex (3, 4, 5), true, ((mkRat (73253) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 7, 8, 9) true)) ⟨areaIndex (0, 5, 9), areaIndex (0, 8, 9), areaIndex (0, 5, 8), (mkRat (1023) 1000)⟩, [48, 41], ⟨areaIndex (0, 5, 8), true, ((mkRat (198837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, false⟩, [24, 49, 33, 1, 25, 42], ⟨areaIndex (0, 5, 9), false, ((mkRat (116761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [25, 45, 48, 1, 0, 42], ⟨areaIndex (0, 4, 5), true, ((mkRat (179999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 5, true⟩, [26, 44, 9, 42, 52, 28], ⟨areaIndex (4, 5, 9), false, ((mkRat (3163) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 5, 8, false⟩, [26, 44, 9, 42, 50, 14], ⟨areaIndex (5, 8, 9), true, ((mkRat (262273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 9), 6, 4, 8, true⟩, [51, 20, 8, 37, 47, 14, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (17623) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 9, true⟩, [28, 46, 55, 13, 53, 54], ⟨areaIndex (5, 6, 9), false, ((mkRat (81017) 1000000))⟩⟩]⟩, .interval 20 56⟩

def bittt_node_rpmpmmpppmmpEndInput : Box := [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))]

def bittt_node_rpmpmmpppmmpEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpppmmpEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmpEndFacts1 : List SFact := bittt_node_rpmpmmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts0
theorem bittt_node_rpmpmmpppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts0 bittt_node_rpmpmmpppmmpEndSignData1 = some bittt_node_rpmpmmpppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmpEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmpEndFacts2 : List SFact := bittt_node_rpmpmmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts1
theorem bittt_node_rpmpmmpppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts1 bittt_node_rpmpmmpppmmpEndSignData2 = some bittt_node_rpmpmmpppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmpEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmpEndFacts3 : List SFact := bittt_node_rpmpmmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts2
theorem bittt_node_rpmpmmpppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts2 bittt_node_rpmpmmpppmmpEndSignData3 = some bittt_node_rpmpmmpppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmpEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmpEndFacts4 : List SFact := bittt_node_rpmpmmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts3
theorem bittt_node_rpmpmmpppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts3 bittt_node_rpmpmmpppmmpEndSignData4 = some bittt_node_rpmpmmpppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmpEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmpEndFacts5 : List SFact := bittt_node_rpmpmmpppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts4
theorem bittt_node_rpmpmmpppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts4 bittt_node_rpmpmmpppmmpEndSignData5 = some bittt_node_rpmpmmpppmmpEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmpEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmpEnd.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmpEndFacts6 : List SFact := bittt_node_rpmpmmpppmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmpEndFacts5
theorem bittt_node_rpmpmmpppmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts5 bittt_node_rpmpmmpppmmpEndSignData6 = some bittt_node_rpmpmmpppmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts0 bittt_node_rpmpmmpppmmpEnd.signs = some bittt_node_rpmpmmpppmmpEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmpEndSignData1 ++ (bittt_node_rpmpmmpppmmpEndSignData2 ++ (bittt_node_rpmpmmpppmmpEndSignData3 ++ (bittt_node_rpmpmmpppmmpEndSignData4 ++ (bittt_node_rpmpmmpppmmpEndSignData5 ++ (bittt_node_rpmpmmpppmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts0 steps = some bittt_node_rpmpmmpppmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmpEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmpEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmpEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmpEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmpEndSigns5_checked (bittt_node_rpmpmmpppmmpEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmpEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmpEnd.area.seeds (24,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndSeeds_checked : bittt_node_rpmpmmpppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmpEndSeeds0_checked, bittt_node_rpmpmmpppmmpEndSeeds1_checked, bittt_node_rpmpmmpppmmpEndSeeds2_checked, bittt_node_rpmpmmpppmmpEndSeeds3_checked]

def bittt_node_rpmpmmpppmmpEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨39, false, ((mkRat (815771597) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨457, false, ((mkRat (19927823611) 25000000000))⟩,
    ⟨458, false, ((mkRat (70251672811) 100000000000))⟩,
    ⟨46, false, ((mkRat (113511) 250000))⟩,
    ⟨49, false, ((mkRat (113511) 250000))⟩,
    ⟨579, false, ((mkRat (425113) 1000000))⟩,
    ⟨589, false, ((mkRat (330517) 1000000))⟩,
    ⟨45, true, ((mkRat (37153) 125000))⟩,
    ⟨359, true, ((mkRat (204039) 1000000))⟩,
    ⟨459, false, ((mkRat (419787) 1000000))⟩,
    ⟨489, true, ((mkRat (1419) 12500))⟩,
    ⟨56, true, ((mkRat (127657) 1000000))⟩,
    ⟨58, true, ((mkRat (115647) 1000000))⟩,
    ⟨356, true, ((mkRat (26753) 250000))⟩,
    ⟨589, true, ((mkRat (125147) 500000))⟩,
    ⟨89, false, ((mkRat (187243) 500000))⟩,
    ⟨49, true, ((mkRat (165669) 500000))⟩,
    ⟨469, true, ((mkRat (55223) 500000))⟩,
    ⟨489, true, ((mkRat (115791) 1000000))⟩,
    ⟨359, true, ((mkRat (221917) 1000000))⟩,
    ⟨568, true, ((mkRat (4637) 20000))⟩,
    ⟨48, true, ((mkRat (726129) 1000000))⟩,
    ⟨59, true, ((mkRat (313657) 1000000))⟩,
    ⟨345, true, ((mkRat (73253) 250000))⟩,
    ⟨58, true, ((mkRat (198837) 1000000))⟩,
    ⟨59, false, ((mkRat (116761) 250000))⟩,
    ⟨45, true, ((mkRat (179999) 500000))⟩,
    ⟨459, false, ((mkRat (3163) 10000))⟩,
    ⟨589, true, ((mkRat (262273) 1000000))⟩,
    ⟨468, true, ((mkRat (17623) 50000))⟩,
    ⟨569, false, ((mkRat (81017) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmpEndRecords_eq : bittt_node_rpmpmmpppmmpEndRecords = bittt_node_rpmpmmpppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmpEndArea0_checked :
    bittt_node_rpmpmmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 bittt_node_rpmpmmpppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndArea1_checked :
    bittt_node_rpmpmmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 bittt_node_rpmpmmpppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndArea2_checked :
    bittt_node_rpmpmmpppmmpEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 bittt_node_rpmpmmpppmmpEndRecords (24,4) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmpEndArea_checked :
    bittt_node_rpmpmmpppmmpEnd.area.check .bittt bittt_node_rpmpmmpppmmpEndInput bittt_node_rpmpmmpppmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmpEndRecords [(0, 12), (12, 12), (24, 4)] bittt_node_rpmpmmpppmmpEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmpEndArea0_checked, bittt_node_rpmpmmpppmmpEndArea1_checked, bittt_node_rpmpmmpppmmpEndArea2_checked]

theorem bittt_node_rpmpmmpppmmpEnd_checked : bittt_node_rpmpmmpppmmpEnd.check .bittt bittt_node_rpmpmmpppmmpEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmmpEndSigns_checked bittt_node_rpmpmmpppmmpEndArea_checked
  rw [← bittt_node_rpmpmmpppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmp : Branch :=
  .area bittt_node_rpmpmmpppmmpEnd

theorem bittt_node_rpmpmmpppmmp_checked : bittt_node_rpmpmmpppmmp.check .bittt [((mkRat (163579) 500000), 1), ((mkRat (163579) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (180509) 1000000), (mkRat (159443) 200000)), ((mkRat (21957) 200000), (mkRat (639943) 1000000)), ((mkRat (103303) 500000), (mkRat (164691) 200000)), ((mkRat (298207) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (206091) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (420671) 1000000), (mkRat (441077) 500000)), ((mkRat (5336) 15625), (mkRat (427447) 500000))] (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmpmmpppmmpEnd.check .bittt bittt_node_rpmpmmpppmmpEndInput (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rpmpmmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
