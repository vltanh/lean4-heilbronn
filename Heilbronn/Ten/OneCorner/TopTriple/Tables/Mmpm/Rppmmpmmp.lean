module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmpmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmpmmpEnd : AreaLeaf :=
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
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (163087) 250000)),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), false),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), false)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (43275746089) 200000000000))),
    (.floor (0, 2, 4) true, ((mkRat (485497) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (381735124669) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (963620922711) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (95121) 125000))),
    (.floor (0, 3, 8) true, ((mkRat (142784115459) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (330672107369) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (137818115459) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (137677724757) 200000000000))),
    (.floor (1, 2, 9) true, ((mkRat (355763846093) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (41340167091) 100000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (147734491423) 200000000000))),
    (.floor (1, 4, 9) false, ((mkRat (54659401811) 500000000000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (56385841643) 500000000000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (31106072771) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (163087) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (31106072771) 250000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (163087) 250000))),
    (.cap (0, 2, 8) true .box, ((mkRat (53412134109) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (432222709883) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (413329324111) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (85647060469) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (56012462433) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (428783) 500000))),
    (.cap (2, 7, 9) true .box, ((mkRat (64576691401) 125000000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (194049579973) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (183854861089) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (47536169729) 100000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (233422175889) 500000000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [35, 22, 3], ⟨areaIndex (0, 6, 7), false, ((mkRat (116587) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [36, 23, 11], ⟨areaIndex (0, 2, 6), false, ((mkRat (120649) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 12, 16], ⟨areaIndex (2, 3, 6), false, ((mkRat (60559) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [39, 20, 16], ⟨areaIndex (1, 2, 6), false, ((mkRat (60559) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [30, 18, 19], ⟨areaIndex (1, 4, 7), true, ((mkRat (147659) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [21, 25, 28], ⟨areaIndex (2, 3, 7), true, ((mkRat (298771) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [42, 22, 24], ⟨areaIndex (6, 7, 9), false, ((mkRat (165307) 500000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [43, 23, 24], ⟨areaIndex (6, 8, 9), false, ((mkRat (2021) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [23, 5, 24, 4, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (158331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 9⟩), [22, 14, 24, 13, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (200437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 9⟩), [22, 14, 24, 13, 42], ⟨areaIndex (1, 2, 6), true, ((mkRat (93983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [26, 29, 27, 28, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (153969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [58, 10, 31, 6, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (79873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [59, 51, 30, 15, 44], ⟨areaIndex (1, 4, 9), true, ((mkRat (58213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 31, 58, 30, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (168923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 8, 9⟩), [48, 54, 24, 11, 23], ⟨areaIndex (0, 6, 9), false, ((mkRat (43137) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 9⟩), [52, 30, 56, 26, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (178407) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 6 7 9), [22, 9, 24, 7, 53, 34, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (35283) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [16, 2, 57, 6, 49, 32, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (458017) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [17, 10, 63, 0, 19, 6, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (377589) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [52, 11, 28, 55, 25, 64, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (126337) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [31, 64, 29, 65, 61, 11, 62], ⟨areaIndex (3, 4, 8), true, ((mkRat (173197) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [53, 39, 56, 16, 24, 17, 22], ⟨areaIndex (1, 3, 9), false, ((mkRat (191413) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [22, 66, 56, 16, 24, 17, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (213381) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [6, 19, 26, 1, 7, 60, 69], ⟨areaIndex (0, 4, 7), true, ((mkRat (428889) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [6, 19, 26, 1, 7, 60, 37], ⟨areaIndex (1, 3, 9), true, ((mkRat (379873) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 8), [38, 69, 68, 1, 8, 60, 6], ⟨areaIndex (1, 8, 9), false, ((mkRat (255021) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 7), [41, 69, 26, 14, 52, 60, 19], ⟨areaIndex (2, 3, 4), false, ((mkRat (62653) 125000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [28, 14, 25, 72, 67, 19, 73], ⟨areaIndex (2, 3, 7), true, ((mkRat (314341) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 1 4 7), [40, 34, 33, 74, 71, 70, 75], ⟨areaIndex (0, 1, 4), false, ((mkRat (53) 1000))⟩⟩]⟩, .interval 0 76⟩

def mmpm_node_rppmmpmmpEndInput : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]

def mmpm_node_rppmmpmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rppmmpmmpEndSignData1 : List SignStep := (mmpm_node_rppmmpmmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmpmmpEndFacts1 : List SFact := mmpm_node_rppmmpmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmpEndFacts0
theorem mmpm_node_rppmmpmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts0 mmpm_node_rppmmpmmpEndSignData1 = some mmpm_node_rppmmpmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmpmmpEndSignData2 : List SignStep := (mmpm_node_rppmmpmmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmpmmpEndFacts2 : List SFact := mmpm_node_rppmmpmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmpEndFacts1
theorem mmpm_node_rppmmpmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts1 mmpm_node_rppmmpmmpEndSignData2 = some mmpm_node_rppmmpmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmpmmpEndSignData3 : List SignStep := (mmpm_node_rppmmpmmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmpmmpEndFacts3 : List SFact := mmpm_node_rppmmpmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmpEndFacts2
theorem mmpm_node_rppmmpmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts2 mmpm_node_rppmmpmmpEndSignData3 = some mmpm_node_rppmmpmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmpmmpEndSignData4 : List SignStep := (mmpm_node_rppmmpmmpEnd.signs.drop 24).take 7
def mmpm_node_rppmmpmmpEndFacts4 : List SFact := mmpm_node_rppmmpmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmmpEndFacts3
theorem mmpm_node_rppmmpmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts3 mmpm_node_rppmmpmmpEndSignData4 = some mmpm_node_rppmmpmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts0 mmpm_node_rppmmpmmpEnd.signs = some mmpm_node_rppmmpmmpEndFacts4 := by
  let chunks := mmpm_node_rppmmpmmpEndSignData1 ++ (mmpm_node_rppmmpmmpEndSignData2 ++ (mmpm_node_rppmmpmmpEndSignData3 ++ (mmpm_node_rppmmpmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmpmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts0 steps = some mmpm_node_rppmmpmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmpmmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmpmmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmpmmpEndSigns3_checked (mmpm_node_rppmmpmmpEndSigns4_checked))))

theorem mmpm_node_rppmmpmmpEndSeeds0_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds1_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds2_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds3_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds4_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds5_checked :
    (listSlice mmpm_node_rppmmpmmpEnd.area.seeds (40,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndSeeds_checked : mmpm_node_rppmmpmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmmpEndSeeds0_checked, mmpm_node_rppmmpmmpEndSeeds1_checked, mmpm_node_rppmmpmmpEndSeeds2_checked, mmpm_node_rppmmpmmpEndSeeds3_checked, mmpm_node_rppmmpmmpEndSeeds4_checked, mmpm_node_rppmmpmmpEndSeeds5_checked]

def mmpm_node_rppmmpmmpEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (43275746089) 200000000000))⟩,
    ⟨24, true, ((mkRat (485497) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (381735124669) 1000000000000))⟩,
    ⟨34, true, ((mkRat (963620922711) 1000000000000))⟩,
    ⟨37, true, ((mkRat (95121) 125000))⟩,
    ⟨38, true, ((mkRat (142784115459) 500000000000))⟩,
    ⟨39, true, ((mkRat (330672107369) 500000000000))⟩,
    ⟨49, true, ((mkRat (137818115459) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (137677724757) 200000000000))⟩,
    ⟨129, true, ((mkRat (355763846093) 1000000000000))⟩,
    ⟨134, true, ((mkRat (41340167091) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (147734491423) 200000000000))⟩,
    ⟨149, true, ((mkRat (54659401811) 500000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (56385841643) 500000000000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (31106072771) 250000000000))⟩,
    ⟨17, false, ((mkRat (163087) 250000))⟩,
    ⟨23, false, ((mkRat (31106072771) 250000000000))⟩,
    ⟨27, false, ((mkRat (163087) 250000))⟩,
    ⟨28, false, ((mkRat (53412134109) 125000000000))⟩,
    ⟨47, false, ((mkRat (432222709883) 500000000000))⟩,
    ⟨48, false, ((mkRat (413329324111) 500000000000))⟩,
    ⟨123, false, ((mkRat (85647060469) 200000000000))⟩,
    ⟨147, false, ((mkRat (56012462433) 125000000000))⟩,
    ⟨247, false, ((mkRat (428783) 500000))⟩,
    ⟨279, false, ((mkRat (64576691401) 125000000000))⟩,
    ⟨289, false, ((mkRat (194049579973) 500000000000))⟩,
    ⟨347, false, ((mkRat (183854861089) 250000000000))⟩,
    ⟨379, false, ((mkRat (47536169729) 100000000000))⟩,
    ⟨478, false, ((mkRat (233422175889) 500000000000))⟩,
    ⟨67, false, ((mkRat (116587) 250000))⟩,
    ⟨26, false, ((mkRat (120649) 500000))⟩,
    ⟨236, false, ((mkRat (60559) 250000))⟩,
    ⟨126, false, ((mkRat (60559) 250000))⟩,
    ⟨147, true, ((mkRat (147659) 500000))⟩,
    ⟨237, true, ((mkRat (298771) 1000000))⟩,
    ⟨679, false, ((mkRat (165307) 500000))⟩,
    ⟨689, false, ((mkRat (2021) 10000))⟩,
    ⟨26, true, ((mkRat (158331) 1000000))⟩,
    ⟨279, true, ((mkRat (200437) 500000))⟩,
    ⟨126, true, ((mkRat (93983) 500000))⟩,
    ⟨348, true, ((mkRat (153969) 1000000))⟩,
    ⟨349, true, ((mkRat (79873) 500000))⟩,
    ⟨149, true, ((mkRat (58213) 500000))⟩,
    ⟨349, true, ((mkRat (168923) 1000000))⟩,
    ⟨69, false, ((mkRat (43137) 100000))⟩,
    ⟨379, true, ((mkRat (178407) 500000))⟩,
    ⟨36, true, ((mkRat (35283) 200000))⟩,
    ⟨46, true, ((mkRat (458017) 1000000))⟩,
    ⟨139, true, ((mkRat (377589) 1000000))⟩,
    ⟨238, true, ((mkRat (126337) 1000000))⟩,
    ⟨348, true, ((mkRat (173197) 1000000))⟩,
    ⟨139, false, ((mkRat (191413) 500000))⟩,
    ⟨123, true, ((mkRat (213381) 500000))⟩,
    ⟨47, true, ((mkRat (428889) 500000))⟩,
    ⟨139, true, ((mkRat (379873) 1000000))⟩,
    ⟨189, false, ((mkRat (255021) 1000000))⟩,
    ⟨234, false, ((mkRat (62653) 125000))⟩,
    ⟨237, true, ((mkRat (314341) 1000000))⟩,
    ⟨14, false, ((mkRat (53) 1000))⟩]
theorem mmpm_node_rppmmpmmpEndRecords_eq : mmpm_node_rppmmpmmpEndRecords = mmpm_node_rppmmpmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmpmmpEndArea0_checked :
    mmpm_node_rppmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 mmpm_node_rppmmpmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndArea1_checked :
    mmpm_node_rppmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 mmpm_node_rppmmpmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndArea2_checked :
    mmpm_node_rppmmpmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 mmpm_node_rppmmpmmpEndRecords (24,6) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmmpEndArea_checked :
    mmpm_node_rppmmpmmpEnd.area.check .mmpm mmpm_node_rppmmpmmpEndInput mmpm_node_rppmmpmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmpmmpEndRecords [(0, 12), (12, 12), (24, 6)] mmpm_node_rppmmpmmpEndRecords_eq (by decide +kernel) mmpm_node_rppmmpmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmmpEndArea0_checked, mmpm_node_rppmmpmmpEndArea1_checked, mmpm_node_rppmmpmmpEndArea2_checked]

theorem mmpm_node_rppmmpmmpEnd_checked : mmpm_node_rppmmpmmpEnd.check .mmpm mmpm_node_rppmmpmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmpmmpEndSigns_checked mmpm_node_rppmmpmmpEndArea_checked
  rw [← mmpm_node_rppmmpmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmpmmp : Branch :=
  .area mmpm_node_rppmmpmmpEnd

theorem mmpm_node_rppmmpmmp_checked : mmpm_node_rppmmpmmp.check .mmpm [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rppmmpmmpEnd.check .mmpm mmpm_node_rppmmpmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rppmmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
