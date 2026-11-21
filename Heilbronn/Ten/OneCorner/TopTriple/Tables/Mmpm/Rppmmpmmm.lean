module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmpmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmpmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (42040747) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-142784115459) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-330672107369) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-106565837877) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-286936607369) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-137818115459) 500000000000)),
    .box (0, 6, 9) true ((mkRat (23193926221) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-93286607177) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (-60205872533) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-159888029171) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-355763846093) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-12584833169) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-13586555251) 40000000000)),
    .box (1, 6, 7) true ((mkRat (-195883502687) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-751672271) 62500000000)),
    .box (1, 6, 9) true ((mkRat (-23193920723) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-19533644053) 125000000000)),
    .box (1, 8, 9) true ((mkRat (-1836882429) 20000000000)),
    .box (2, 4, 8) false ((mkRat (-51355528291) 200000000000)),
    .box (2, 4, 9) false ((mkRat (-31258851471) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-49262120627) 250000000000)),
    .box (2, 8, 9) true ((mkRat (-17391294771) 500000000000)),
    .box (3, 6, 8) false ((mkRat (1694498043) 250000000000)),
    .box (3, 6, 9) false ((mkRat (-107802911) 25000000000)),
    .box (4, 6, 8) true ((mkRat (12276042527) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-5431622319) 200000000000)),
    .box (6, 7, 9) true ((mkRat (-30412910557) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (10716195539) 500000000000)),
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (163087) 250000)),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), false)],
    ⟨[(.floor (0, 1, 7) false, ((mkRat (462047980397) 1000000000000))),
    (.floor (0, 2, 4) true, ((mkRat (485497) 1000000))),
    (.floor (0, 2, 9) true, ((mkRat (381735124669) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (963620922711) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (330672107369) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (95121) 125000))),
    (.floor (0, 4, 8) false, ((mkRat (286936607369) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (147734491423) 200000000000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (56385841643) 500000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (147734491423) 200000000000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 7, 9) true, ((mkRat (49262120627) 250000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (31106072771) 250000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (163087) 250000))),
    (.cap (0, 2, 8) true .box, ((mkRat (53412134109) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (432222709883) 500000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (56012462433) 125000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (56012462433) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (428783) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (237688094951) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 6), [23, 14, 7], ⟨areaIndex (0, 2, 6), false, ((mkRat (120649) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [10, 16, 19], ⟨areaIndex (2, 3, 7), true, ((mkRat (298771) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [26, 16, 19], ⟨areaIndex (2, 3, 8), false, ((mkRat (2621) 10000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [27, 11, 13], ⟨areaIndex (4, 6, 7), false, ((mkRat (335783) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [28, 11, 15], ⟨areaIndex (4, 6, 9), false, ((mkRat (289377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [11, 2, 15, 1, 29], ⟨areaIndex (2, 4, 9), true, ((mkRat (83561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [11, 2, 15, 1, 28], ⟨areaIndex (0, 2, 6), true, ((mkRat (8483) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [12, 15, 11, 17, 28], ⟨areaIndex (2, 6, 7), true, ((mkRat (183059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [20, 0, 9, 5, 25], ⟨areaIndex (0, 7, 9), true, ((mkRat (63457) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [32, 22, 36, 5, 12], ⟨areaIndex (0, 6, 7), false, ((mkRat (809) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [18, 9, 20, 8, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (297341) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [11, 4, 15, 3, 33, 21, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (121079) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [30, 7, 19, 35, 16, 40, 38], ⟨areaIndex (2, 3, 8), true, ((mkRat (163373) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [30, 7, 19, 35, 16, 40, 31], ⟨areaIndex (0, 6, 7), true, ((mkRat (50427) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [11, 37, 15, 5, 34, 42, 22], ⟨areaIndex (4, 6, 9), true, ((mkRat (273857) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [33, 22, 11, 37, 15, 5, 42], ⟨areaIndex (2, 4, 9), false, ((mkRat (374397) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [33, 23, 15, 6, 34, 7, 11], ⟨areaIndex (0, 8, 9), false, ((mkRat (421453) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 7 8), [19, 2, 16, 4, 41, 37, 45], ⟨areaIndex (2, 3, 7), true, ((mkRat (65713) 200000))⟩⟩,
    ⟨.relation (.six 3 7 2 4 6 9), [11, 39, 43, 46, 15, 18, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (486581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [47, 24, 42], ⟨areaIndex (0, 3, 6), false, ((mkRat (12573) 100000))⟩⟩]⟩, .interval 40 48⟩

def mmpm_node_rppmmpmmmEndInput : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]

def mmpm_node_rppmmpmmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rppmmpmmmEndSignData1 : List SignStep := (mmpm_node_rppmmpmmmEnd.signs.drop 0).take 8
def mmpm_node_rppmmpmmmEndFacts1 : List SFact := mmpm_node_rppmmpmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmmEndFacts0
theorem mmpm_node_rppmmpmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts0 mmpm_node_rppmmpmmmEndSignData1 = some mmpm_node_rppmmpmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmpmmmEndSignData2 : List SignStep := (mmpm_node_rppmmpmmmEnd.signs.drop 8).take 8
def mmpm_node_rppmmpmmmEndFacts2 : List SFact := mmpm_node_rppmmpmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmmEndFacts1
theorem mmpm_node_rppmmpmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts1 mmpm_node_rppmmpmmmEndSignData2 = some mmpm_node_rppmmpmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmpmmmEndSignData3 : List SignStep := (mmpm_node_rppmmpmmmEnd.signs.drop 16).take 8
def mmpm_node_rppmmpmmmEndFacts3 : List SFact := mmpm_node_rppmmpmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmmEndFacts2
theorem mmpm_node_rppmmpmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts2 mmpm_node_rppmmpmmmEndSignData3 = some mmpm_node_rppmmpmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmpmmmEndSignData4 : List SignStep := (mmpm_node_rppmmpmmmEnd.signs.drop 24).take 7
def mmpm_node_rppmmpmmmEndFacts4 : List SFact := mmpm_node_rppmmpmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmmEndFacts3
theorem mmpm_node_rppmmpmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts3 mmpm_node_rppmmpmmmEndSignData4 = some mmpm_node_rppmmpmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts0 mmpm_node_rppmmpmmmEnd.signs = some mmpm_node_rppmmpmmmEndFacts4 := by
  let chunks := mmpm_node_rppmmpmmmEndSignData1 ++ (mmpm_node_rppmmpmmmEndSignData2 ++ (mmpm_node_rppmmpmmmEndSignData3 ++ (mmpm_node_rppmmpmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmpmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts0 steps = some mmpm_node_rppmmpmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmpmmmEndSigns1_checked (replaySigns_compose mmpm_node_rppmmpmmmEndSigns2_checked (replaySigns_compose mmpm_node_rppmmpmmmEndSigns3_checked (mmpm_node_rppmmpmmmEndSigns4_checked))))

theorem mmpm_node_rppmmpmmmEndSeeds0_checked :
    (listSlice mmpm_node_rppmmpmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndSeeds1_checked :
    (listSlice mmpm_node_rppmmpmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndSeeds2_checked :
    (listSlice mmpm_node_rppmmpmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndSeeds3_checked :
    (listSlice mmpm_node_rppmmpmmmEnd.area.seeds (24,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndSeeds_checked : mmpm_node_rppmmpmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmmmEndSeeds0_checked, mmpm_node_rppmmpmmmEndSeeds1_checked, mmpm_node_rppmmpmmmEndSeeds2_checked, mmpm_node_rppmmpmmmEndSeeds3_checked]

def mmpm_node_rppmmpmmmEndRecords : Array Endpoint := #[⟨17, true, ((mkRat (462047980397) 1000000000000))⟩,
    ⟨24, true, ((mkRat (485497) 1000000))⟩,
    ⟨29, true, ((mkRat (381735124669) 1000000000000))⟩,
    ⟨34, true, ((mkRat (963620922711) 1000000000000))⟩,
    ⟨39, true, ((mkRat (330672107369) 500000000000))⟩,
    ⟨47, true, ((mkRat (95121) 125000))⟩,
    ⟨48, true, ((mkRat (286936607369) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (147734491423) 200000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (56385841643) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (147734491423) 200000000000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (49262120627) 250000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (31106072771) 250000000000))⟩,
    ⟨27, false, ((mkRat (163087) 250000))⟩,
    ⟨28, false, ((mkRat (53412134109) 125000000000))⟩,
    ⟨37, false, ((mkRat (432222709883) 500000000000))⟩,
    ⟨147, false, ((mkRat (56012462433) 125000000000))⟩,
    ⟨237, false, ((mkRat (56012462433) 125000000000))⟩,
    ⟨247, false, ((mkRat (428783) 500000))⟩,
    ⟨249, false, ((mkRat (237688094951) 500000000000))⟩,
    ⟨26, false, ((mkRat (120649) 500000))⟩,
    ⟨237, true, ((mkRat (298771) 1000000))⟩,
    ⟨238, false, ((mkRat (2621) 10000))⟩,
    ⟨467, false, ((mkRat (335783) 500000))⟩,
    ⟨469, false, ((mkRat (289377) 1000000))⟩,
    ⟨249, true, ((mkRat (83561) 250000))⟩,
    ⟨26, true, ((mkRat (8483) 50000))⟩,
    ⟨267, true, ((mkRat (183059) 1000000))⟩,
    ⟨79, true, ((mkRat (63457) 250000))⟩,
    ⟨67, false, ((mkRat (809) 2000))⟩,
    ⟨379, true, ((mkRat (297341) 1000000))⟩,
    ⟨36, true, ((mkRat (121079) 500000))⟩,
    ⟨238, true, ((mkRat (163373) 1000000))⟩,
    ⟨67, true, ((mkRat (50427) 200000))⟩,
    ⟨469, true, ((mkRat (273857) 1000000))⟩,
    ⟨249, false, ((mkRat (374397) 1000000))⟩,
    ⟨89, false, ((mkRat (421453) 1000000))⟩,
    ⟨237, true, ((mkRat (65713) 200000))⟩,
    ⟨367, true, ((mkRat (486581) 1000000))⟩,
    ⟨36, false, ((mkRat (12573) 100000))⟩]
theorem mmpm_node_rppmmpmmmEndRecords_eq : mmpm_node_rppmmpmmmEndRecords = mmpm_node_rppmmpmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmpmmmEndArea0_checked :
    mmpm_node_rppmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 mmpm_node_rppmmpmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndArea1_checked :
    mmpm_node_rppmmpmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 mmpm_node_rppmmpmmmEndRecords (12,8) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmmEndArea_checked :
    mmpm_node_rppmmpmmmEnd.area.check .mmpm mmpm_node_rppmmpmmmEndInput mmpm_node_rppmmpmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmpmmmEndRecords [(0, 12), (12, 8)] mmpm_node_rppmmpmmmEndRecords_eq (by decide +kernel) mmpm_node_rppmmpmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmmmEndArea0_checked, mmpm_node_rppmmpmmmEndArea1_checked]

theorem mmpm_node_rppmmpmmmEnd_checked : mmpm_node_rppmmpmmmEnd.check .mmpm mmpm_node_rppmmpmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmpmmmEndSigns_checked mmpm_node_rppmmpmmmEndArea_checked
  rw [← mmpm_node_rppmmpmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmpmmm : Branch :=
  .area mmpm_node_rppmmpmmmEnd

theorem mmpm_node_rppmmpmmm_checked : mmpm_node_rppmmpmmm.check .mmpm [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))] (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rppmmpmmmEnd.check .mmpm mmpm_node_rppmmpmmmEndInput (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rppmmpmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
