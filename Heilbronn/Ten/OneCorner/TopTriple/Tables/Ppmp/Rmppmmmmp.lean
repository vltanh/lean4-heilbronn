module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (2390540007) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-16672397493) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-7564721351) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-24998053957) 125000000000)),
    .box (1, 2, 9) true ((mkRat (715081273) 25000000000)),
    .box (2, 7, 9) true ((mkRat (1007794711) 20000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 9) false, ((mkRat (1028081367) 6250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (118681406527) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (276491) 1000000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4838692757) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15449041447) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236374402549) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (11353263959) 15625000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (213261695547) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (104361866263) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82618919433) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (142041) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (31628695593) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (25044527079) 50000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [20, 14, 7], ⟨areaIndex (0, 2, 9), false, ((mkRat (47849) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 3, 19, 23, 22], ⟨areaIndex (0, 2, 4), true, ((mkRat (548161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 8⟩), [1, 6, 2, 4, 22], ⟨areaIndex (0, 2, 7), true, ((mkRat (34131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 8, 9⟩), [30, 22, 1, 7, 2], ⟨areaIndex (0, 3, 9), false, ((mkRat (639427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 7, 8, 9⟩), [30, 24, 32, 7, 2], ⟨areaIndex (0, 7, 9), false, ((mkRat (569853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [3, 6, 4, 5, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (724097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [27, 30, 14, 31, 2], ⟨areaIndex (2, 4, 9), false, ((mkRat (269293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [10, 3, 15, 1, 26], ⟨areaIndex (0, 3, 7), true, ((mkRat (146679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [11, 3, 16, 1, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (213899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [11, 3, 16, 1, 26], ⟨areaIndex (0, 3, 9), true, ((mkRat (206933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [16, 37, 17, 3, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (2491) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [38, 35, 40, 31, 21], ⟨areaIndex (2, 4, 7), true, ((mkRat (5021) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [36, 29, 12, 18, 41], ⟨areaIndex (4, 8, 9), false, ((mkRat (87563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [29, 34, 18, 6, 35], ⟨areaIndex (7, 8, 9), false, ((mkRat (305059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [12, 7, 14, 5, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (166589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [12, 7, 14, 5, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (404517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [42, 25, 14, 8, 12], ⟨areaIndex (1, 8, 9), false, ((mkRat (173293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [44, 0, 9, 7, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (208039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 7, 8⟩), [30, 43, 13, 7, 14], ⟨areaIndex (0, 7, 9), false, ((mkRat (215091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [17, 47, 18, 39, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (8403) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [11, 44, 14, 49, 36], ⟨areaIndex (3, 8, 9), true, ((mkRat (19493) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [17, 44, 50, 18, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (36467) 250000))⟩⟩,
    ⟨.relation (.six 0 2 3 4 8 9), [44, 1, 50, 31, 51, 45, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (636313) 1000000))⟩⟩]⟩, .interval 52 28⟩

def ppmp_node_rmppmmmmpEndInput : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]

def ppmp_node_rmppmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmmmmpEndSignData1 : List SignStep := (ppmp_node_rmppmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rmppmmmmpEndFacts1 : List SFact := ppmp_node_rmppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmpEndFacts0
theorem ppmp_node_rmppmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts0 ppmp_node_rmppmmmmpEndSignData1 = some ppmp_node_rmppmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmmmmpEndSignData2 : List SignStep := (ppmp_node_rmppmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rmppmmmmpEndFacts2 : List SFact := ppmp_node_rmppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmpEndFacts1
theorem ppmp_node_rmppmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts1 ppmp_node_rmppmmmmpEndSignData2 = some ppmp_node_rmppmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmmmmpEndSignData3 : List SignStep := (ppmp_node_rmppmmmmpEnd.signs.drop 16).take 6
def ppmp_node_rmppmmmmpEndFacts3 : List SFact := ppmp_node_rmppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmpEndFacts2
theorem ppmp_node_rmppmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts2 ppmp_node_rmppmmmmpEndSignData3 = some ppmp_node_rmppmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts0 ppmp_node_rmppmmmmpEnd.signs = some ppmp_node_rmppmmmmpEndFacts3 := by
  let chunks := ppmp_node_rmppmmmmpEndSignData1 ++ (ppmp_node_rmppmmmmpEndSignData2 ++ (ppmp_node_rmppmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts0 steps = some ppmp_node_rmppmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmppmmmmpEndSigns2_checked (ppmp_node_rmppmmmmpEndSigns3_checked)))

theorem ppmp_node_rmppmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmppmmmmpEnd.area.seeds (24,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndSeeds_checked : ppmp_node_rmppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmpEndSeeds0_checked, ppmp_node_rmppmmmmpEndSeeds1_checked, ppmp_node_rmppmmmmpEndSeeds2_checked, ppmp_node_rmppmmmmpEndSeeds3_checked]

def ppmp_node_rmppmmmmpEndRecords : Array Endpoint := #[⟨19, true, ((mkRat (1028081367) 6250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (118681406527) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (276491) 1000000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (4838692757) 25000000000))⟩,
    ⟨28, false, ((mkRat (85049) 100000))⟩,
    ⟨34, false, ((mkRat (15449041447) 15625000000))⟩,
    ⟨38, false, ((mkRat (236374402549) 250000000000))⟩,
    ⟨48, false, ((mkRat (11353263959) 15625000000))⟩,
    ⟨78, false, ((mkRat (213261695547) 250000000000))⟩,
    ⟨128, false, ((mkRat (104361866263) 125000000000))⟩,
    ⟨234, false, ((mkRat (82618919433) 125000000000))⟩,
    ⟨248, false, ((mkRat (142041) 200000))⟩,
    ⟨348, false, ((mkRat (31628695593) 50000000000))⟩,
    ⟨478, false, ((mkRat (25044527079) 50000000000))⟩,
    ⟨29, false, ((mkRat (47849) 100000))⟩,
    ⟨24, true, ((mkRat (548161) 1000000))⟩,
    ⟨27, true, ((mkRat (34131) 250000))⟩,
    ⟨39, false, ((mkRat (639427) 1000000))⟩,
    ⟨79, false, ((mkRat (569853) 1000000))⟩,
    ⟨47, true, ((mkRat (724097) 1000000))⟩,
    ⟨249, false, ((mkRat (269293) 1000000))⟩,
    ⟨37, true, ((mkRat (146679) 1000000))⟩,
    ⟨234, true, ((mkRat (213899) 500000))⟩,
    ⟨39, true, ((mkRat (206933) 500000))⟩,
    ⟨347, true, ((mkRat (2491) 15625))⟩,
    ⟨247, true, ((mkRat (5021) 12500))⟩,
    ⟨489, false, ((mkRat (87563) 500000))⟩,
    ⟨789, false, ((mkRat (305059) 1000000))⟩,
    ⟨489, true, ((mkRat (166589) 1000000))⟩,
    ⟨28, true, ((mkRat (404517) 500000))⟩,
    ⟨189, false, ((mkRat (173293) 1000000))⟩,
    ⟨49, true, ((mkRat (208039) 1000000))⟩,
    ⟨79, false, ((mkRat (215091) 500000))⟩,
    ⟨349, true, ((mkRat (8403) 62500))⟩,
    ⟨389, true, ((mkRat (19493) 62500))⟩,
    ⟨349, true, ((mkRat (36467) 250000))⟩,
    ⟨348, true, ((mkRat (636313) 1000000))⟩]
theorem ppmp_node_rmppmmmmpEndRecords_eq : ppmp_node_rmppmmmmpEndRecords = ppmp_node_rmppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmmpEndArea0_checked :
    ppmp_node_rmppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 ppmp_node_rmppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndArea1_checked :
    ppmp_node_rmppmmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 ppmp_node_rmppmmmmpEndRecords (12,11) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmpEndArea_checked :
    ppmp_node_rmppmmmmpEnd.area.check .ppmp ppmp_node_rmppmmmmpEndInput ppmp_node_rmppmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmmpEndRecords [(0, 12), (12, 11)] ppmp_node_rmppmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rmppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmpEndArea0_checked, ppmp_node_rmppmmmmpEndArea1_checked]

theorem ppmp_node_rmppmmmmpEnd_checked : ppmp_node_rmppmmmmpEnd.check .ppmp ppmp_node_rmppmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmmmmpEndSigns_checked ppmp_node_rmppmmmmpEndArea_checked
  rw [← ppmp_node_rmppmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmmmmp : Branch :=
  .area ppmp_node_rmppmmmmpEnd

theorem ppmp_node_rmppmmmmp_checked : ppmp_node_rmppmmmmp.check .ppmp [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppmmmmpEnd.check .ppmp ppmp_node_rmppmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
