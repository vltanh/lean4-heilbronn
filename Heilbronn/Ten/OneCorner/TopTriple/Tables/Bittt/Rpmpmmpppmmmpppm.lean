module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmpppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmpppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-35630285837) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-15088484491) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-17523419103) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-289561859641) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (-6191111959) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (2771016039) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-1622678527) 62500000000)),
    .box (1, 5, 7) true ((mkRat (-108279426757) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-10176165277) 50000000000)),
    .box (1, 5, 9) true ((mkRat (417424553) 125000000000)),
    .box (2, 6, 7) false ((mkRat (218604059) 15625000000)),
    .box (3, 4, 5) true ((mkRat (-24740283119) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-109760420149) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-10403472809) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-65211838933) 200000000000)),
    .box (4, 5, 9) true ((mkRat (27055045481) 500000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (534986223) 781250000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 7, 9), false),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 8, 9), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((0, 8, 9), false)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (939024834877) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (719898326803) 1000000000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (17908240429) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (221014671943) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (78314587499) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (193807) 250000))),
    (.cap (1, 7, 9) false .box, ((mkRat (32260898361) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (173493506909) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776217547149) 1000000000000))),
    (.cap (5, 6, 7) false .box, ((mkRat (548036449423) 1000000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [20, 15, 5], ⟨areaIndex (0, 1, 9), false, ((mkRat (515293) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [26, 18, 19], ⟨areaIndex (4, 7, 9), false, ((mkRat (202109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 7⟩), [6, 12, 7, 8, 21], ⟨areaIndex (1, 3, 5), true, ((mkRat (2898) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 5, 7, 9⟩), [9, 12, 30, 15, 23], ⟨areaIndex (1, 5, 9), true, ((mkRat (30001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 5, 6, 7, 9⟩), [12, 14, 31, 13, 24], ⟨areaIndex (1, 5, 6), true, ((mkRat (30413) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [17, 0, 11, 2, 22], ⟨areaIndex (0, 4, 9), true, ((mkRat (43197) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [11, 5, 15, 33, 29], ⟨areaIndex (0, 1, 9), true, ((mkRat (72469) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 5 6 7), [27, 28, 32, 5, 13, 4, 12], ⟨areaIndex (0, 6, 9), false, ((mkRat (93519) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 9), [3, 14, 5, 10, 33, 13, 29], ⟨areaIndex (0, 1, 6), true, ((mkRat (286411) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 9), [36, 17, 14, 2, 34, 16, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (197371) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [28, 25, 15, 2, 5, 37, 17], ⟨areaIndex (0, 1, 7), false, ((mkRat (126669) 200000))⟩⟩]⟩, .interval 1 38⟩

def bittt_node_rpmpmmpppmmmpppmEndInput : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))]

def bittt_node_rpmpmmpppmmmpppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmpppmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmpppmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts0
theorem bittt_node_rpmpmmpppmmmpppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts0 bittt_node_rpmpmmpppmmmpppmEndSignData1 = some bittt_node_rpmpmmpppmmmpppmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmpppmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts1
theorem bittt_node_rpmpmmpppmmmpppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts1 bittt_node_rpmpmmpppmmmpppmEndSignData2 = some bittt_node_rpmpmmpppmmmpppmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmpppmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts2
theorem bittt_node_rpmpmmpppmmmpppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts2 bittt_node_rpmpmmpppmmmpppmEndSignData3 = some bittt_node_rpmpmmpppmmmpppmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmpppmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts3
theorem bittt_node_rpmpmmpppmmmpppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts3 bittt_node_rpmpmmpppmmmpppmEndSignData4 = some bittt_node_rpmpmmpppmmmpppmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmpppmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts4
theorem bittt_node_rpmpmmpppmmmpppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts4 bittt_node_rpmpmmpppmmmpppmEndSignData5 = some bittt_node_rpmpmmpppmmmpppmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmpppmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmpppmEnd.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmpppmEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmpppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmpppmEndFacts5
theorem bittt_node_rpmpmmpppmmmpppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts5 bittt_node_rpmpmmpppmmmpppmEndSignData6 = some bittt_node_rpmpmmpppmmmpppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts0 bittt_node_rpmpmmpppmmmpppmEnd.signs = some bittt_node_rpmpmmpppmmmpppmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmpppmEndSignData1 ++ (bittt_node_rpmpmmpppmmmpppmEndSignData2 ++ (bittt_node_rpmpmmpppmmmpppmEndSignData3 ++ (bittt_node_rpmpmmpppmmmpppmEndSignData4 ++ (bittt_node_rpmpmmpppmmmpppmEndSignData5 ++ (bittt_node_rpmpmmpppmmmpppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts0 steps = some bittt_node_rpmpmmpppmmmpppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmpppmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmpppmEndSigns5_checked (bittt_node_rpmpmmpppmmmpppmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmpppmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmpppmEnd.area.seeds (24,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndSeeds_checked : bittt_node_rpmpmmpppmmmpppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppmEndSeeds0_checked, bittt_node_rpmpmmpppmmmpppmEndSeeds1_checked, bittt_node_rpmpmmpppmmmpppmEndSeeds2_checked, bittt_node_rpmpmmpppmmmpppmEndSeeds3_checked]

def bittt_node_rpmpmmpppmmmpppmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (939024834877) 1000000000000))⟩,
    ⟨47, true, ((mkRat (719898326803) 1000000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (17908240429) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨157, true, ((mkRat (347) 500))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨127, false, ((mkRat (221014671943) 250000000000))⟩,
    ⟨134, false, ((mkRat (78314587499) 125000000000))⟩,
    ⟨137, false, ((mkRat (193807) 250000))⟩,
    ⟨179, false, ((mkRat (32260898361) 62500000000))⟩,
    ⟨347, false, ((mkRat (173493506909) 250000000000))⟩,
    ⟨457, false, ((mkRat (776217547149) 1000000000000))⟩,
    ⟨567, false, ((mkRat (548036449423) 1000000000000))⟩,
    ⟨19, false, ((mkRat (515293) 1000000))⟩,
    ⟨479, false, ((mkRat (202109) 500000))⟩,
    ⟨135, true, ((mkRat (2898) 15625))⟩,
    ⟨159, true, ((mkRat (30001) 200000))⟩,
    ⟨156, true, ((mkRat (30413) 200000))⟩,
    ⟨49, true, ((mkRat (43197) 100000))⟩,
    ⟨19, true, ((mkRat (72469) 200000))⟩,
    ⟨69, false, ((mkRat (93519) 250000))⟩,
    ⟨16, true, ((mkRat (286411) 1000000))⟩,
    ⟨134, true, ((mkRat (197371) 500000))⟩,
    ⟨17, false, ((mkRat (126669) 200000))⟩]
theorem bittt_node_rpmpmmpppmmmpppmEndRecords_eq : bittt_node_rpmpmmpppmmmpppmEndRecords = bittt_node_rpmpmmpppmmmpppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmpppmEndArea0_checked :
    bittt_node_rpmpmmpppmmmpppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 bittt_node_rpmpmmpppmmmpppmEndRecords (0,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmpppmEndArea_checked :
    bittt_node_rpmpmmpppmmmpppmEnd.area.check .bittt bittt_node_rpmpmmpppmmmpppmEndInput bittt_node_rpmpmmpppmmmpppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmpppmEndRecords [(0, 11)] bittt_node_rpmpmmpppmmmpppmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmpppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmpppmEndArea0_checked]

theorem bittt_node_rpmpmmpppmmmpppmEnd_checked : bittt_node_rpmpmmpppmmmpppmEnd.check .bittt bittt_node_rpmpmmpppmmmpppmEndInput (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpppmmmpppmEndSigns_checked bittt_node_rpmpmmpppmmmpppmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmpppmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmpppm : Branch :=
  .area bittt_node_rpmpmmpppmmmpppmEnd

theorem bittt_node_rpmpmmpppmmmpppm_checked : bittt_node_rpmpmmpppmmmpppm.check .bittt [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))] (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmpppmEnd.check .bittt bittt_node_rpmpmmpppmmmpppmEndInput (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
