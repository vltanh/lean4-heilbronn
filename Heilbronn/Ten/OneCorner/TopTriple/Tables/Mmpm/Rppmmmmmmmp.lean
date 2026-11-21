module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-9902105803) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-231442951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-515841039247) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1133488563) 3906250000)),
    .box (0, 4, 8) false ((mkRat (-135853821473) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-42574859359) 125000000000)),
    .box (0, 6, 9) true ((mkRat (244547421) 3125000000)),
    .box (0, 8, 9) true ((mkRat (609567227) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-5553196939) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-14071033151) 50000000000)),
    .box (1, 3, 8) true ((mkRat (28266723) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1007206543) 8000000000)),
    .box (1, 6, 7) true ((mkRat (-39553558271) 250000000000)),
    .box (1, 6, 8) true ((mkRat (6255622743) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-1088583419) 25000000000)),
    .box (1, 7, 8) false ((mkRat (-1434801331) 15625000000)),
    .box (1, 8, 9) true ((mkRat (18285021573) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-27812487493) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-13050369393) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-7614871131) 100000000000)),
    .box (2, 8, 9) true ((mkRat (71214159133) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (23784279) 781250000)),
    .box (3, 6, 9) false ((mkRat (27301385479) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (11458858893) 200000000000)),
    .box (4, 6, 9) true ((mkRat (2144008637) 250000000000)),
    .box (6, 7, 9) true ((mkRat (30804614853) 500000000000)),
    .box (6, 8, 9) true ((mkRat (4535544771) 200000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .mesh (1, 2, 7, 8, 6, 9) false,
    .mesh (2, 4, 7, 9, 6, 8) true],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (17223150169) 62500000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 8) false, ((mkRat (135853821473) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (42574859359) 125000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (34463028221) 250000000000))),
    (.cost (1, 2, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (31062932601) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (2, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (107671) 125000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (851497563149) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (27961140889) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (3311055513) 8000000000)))], #[⟨.relation (.fan (1, 2, 7) 8), [33, 19, 14], ⟨areaIndex (1, 2, 8), false, ((mkRat (123231) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [35, 16, 18], ⟨areaIndex (4, 6, 7), false, ((mkRat (526313) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [35, 19, 25], ⟨areaIndex (2, 4, 8), false, ((mkRat (526313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 4, 28, 31, 30], ⟨areaIndex (0, 2, 4), true, ((mkRat (265511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 7⟩), [16, 3, 18, 42, 35], ⟨areaIndex (0, 2, 6), true, ((mkRat (236773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [16, 10, 18, 9, 35], ⟨areaIndex (1, 2, 6), true, ((mkRat (128017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [20, 12, 22, 11, 34], ⟨areaIndex (3, 4, 6), true, ((mkRat (120931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 24, 21, 23, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (4421) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 1, 13, 4, 31], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [46, 7, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (4361) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [17, 45, 16, 20, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (311731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 7, 8⟩), [41, 40, 16, 25, 17], ⟨areaIndex (4, 6, 8), false, ((mkRat (305053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [25, 8, 6, 27, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (10029) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [16, 5, 18, 4, 40, 28, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (50393) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [27, 0, 51, 44, 8, 10, 39], ⟨areaIndex (0, 6, 7), true, ((mkRat (108953) 500000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 6 7), [52, 13, 22, 1, 53, 47, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (47491) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [27, 42, 51, 16, 8, 17, 41], ⟨areaIndex (0, 6, 7), true, ((mkRat (7089) 25000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 6), [47, 18, 54, 15, 12, 17, 33], ⟨areaIndex (3, 4, 6), true, ((mkRat (66897) 500000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [26, 15, 24, 17, 48, 19, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (113339) 500000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [18, 57, 27, 49, 19, 56, 37], ⟨areaIndex (2, 6, 8), true, ((mkRat (130629) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [19, 58, 27], ⟨areaIndex (2, 6, 7), true, ((mkRat (316629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 3, true⟩, [29, 59, 55, 43, 2, 30], ⟨areaIndex (0, 3, 6), false, ((mkRat (121901) 500000))⟩⟩]⟩, .interval 52 60⟩

def mmpm_node_rppmmmmmmmpEndInput : Box := [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))))

def mmpm_node_rppmmmmmmmpEndSignData1 : List SignStep := (mmpm_node_rppmmmmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmmmmmmpEndFacts1 : List SFact := mmpm_node_rppmmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmpEndFacts0
theorem mmpm_node_rppmmmmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts0 mmpm_node_rppmmmmmmmpEndSignData1 = some mmpm_node_rppmmmmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmpEndSignData2 : List SignStep := (mmpm_node_rppmmmmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmmmmmmpEndFacts2 : List SFact := mmpm_node_rppmmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmpEndFacts1
theorem mmpm_node_rppmmmmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts1 mmpm_node_rppmmmmmmmpEndSignData2 = some mmpm_node_rppmmmmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmpEndSignData3 : List SignStep := (mmpm_node_rppmmmmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmmmmmmpEndFacts3 : List SFact := mmpm_node_rppmmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmpEndFacts2
theorem mmpm_node_rppmmmmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts2 mmpm_node_rppmmmmmmmpEndSignData3 = some mmpm_node_rppmmmmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmmpEndSignData4 : List SignStep := (mmpm_node_rppmmmmmmmpEnd.signs.drop 24).take 6
def mmpm_node_rppmmmmmmmpEndFacts4 : List SFact := mmpm_node_rppmmmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmpEndFacts3
theorem mmpm_node_rppmmmmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts3 mmpm_node_rppmmmmmmmpEndSignData4 = some mmpm_node_rppmmmmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts0 mmpm_node_rppmmmmmmmpEnd.signs = some mmpm_node_rppmmmmmmmpEndFacts4 := by
  let chunks := mmpm_node_rppmmmmmmmpEndSignData1 ++ (mmpm_node_rppmmmmmmmpEndSignData2 ++ (mmpm_node_rppmmmmmmmpEndSignData3 ++ (mmpm_node_rppmmmmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts0 steps = some mmpm_node_rppmmmmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmmmmmpEndSigns3_checked (mmpm_node_rppmmmmmmmpEndSigns4_checked))))

theorem mmpm_node_rppmmmmmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rppmmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rppmmmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rppmmmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rppmmmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rppmmmmmmmpEnd.area.seeds (32,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndSeeds_checked : mmpm_node_rppmmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmpEndSeeds0_checked, mmpm_node_rppmmmmmmmpEndSeeds1_checked, mmpm_node_rppmmmmmmmpEndSeeds2_checked, mmpm_node_rppmmmmmmmpEndSeeds3_checked, mmpm_node_rppmmmmmmmpEndSeeds4_checked]

def mmpm_node_rppmmmmmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (17223150169) 62500000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (135853821473) 250000000000))⟩,
    ⟨49, true, ((mkRat (42574859359) 125000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (34463028221) 250000000000))⟩,
    ⟨127, true, ((mkRat (823) 1000))⟩,
    ⟨134, true, ((mkRat (31062932601) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (823) 1000))⟩,
    ⟨267, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨27, false, ((mkRat (107671) 125000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (851497563149) 1000000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨279, false, ((mkRat (27961140889) 62500000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨379, false, ((mkRat (3311055513) 8000000000))⟩,
    ⟨128, false, ((mkRat (123231) 200000))⟩,
    ⟨467, false, ((mkRat (526313) 1000000))⟩,
    ⟨248, false, ((mkRat (526313) 1000000))⟩,
    ⟨24, true, ((mkRat (265511) 500000))⟩,
    ⟨26, true, ((mkRat (236773) 1000000))⟩,
    ⟨126, true, ((mkRat (128017) 1000000))⟩,
    ⟨346, true, ((mkRat (120931) 1000000))⟩,
    ⟨348, true, ((mkRat (4421) 25000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨349, true, ((mkRat (4361) 25000))⟩,
    ⟨234, true, ((mkRat (311731) 1000000))⟩,
    ⟨468, false, ((mkRat (305053) 1000000))⟩,
    ⟨78, true, ((mkRat (10029) 40000))⟩,
    ⟨36, true, ((mkRat (50393) 200000))⟩,
    ⟨67, true, ((mkRat (108953) 500000))⟩,
    ⟨146, true, ((mkRat (47491) 500000))⟩,
    ⟨67, true, ((mkRat (7089) 25000))⟩,
    ⟨346, true, ((mkRat (66897) 500000))⟩,
    ⟨348, true, ((mkRat (113339) 500000))⟩,
    ⟨268, true, ((mkRat (130629) 1000000))⟩,
    ⟨267, true, ((mkRat (316629) 1000000))⟩,
    ⟨36, false, ((mkRat (121901) 500000))⟩]
theorem mmpm_node_rppmmmmmmmpEndRecords_eq : mmpm_node_rppmmmmmmmpEndRecords = mmpm_node_rppmmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmmpEndArea0_checked :
    mmpm_node_rppmmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 mmpm_node_rppmmmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndArea1_checked :
    mmpm_node_rppmmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 mmpm_node_rppmmmmmmmpEndRecords (12,10) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmpEndArea_checked :
    mmpm_node_rppmmmmmmmpEnd.area.check .mmpm mmpm_node_rppmmmmmmmpEndInput mmpm_node_rppmmmmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmmpEndRecords [(0, 12), (12, 10)] mmpm_node_rppmmmmmmmpEndRecords_eq (by decide +kernel) mmpm_node_rppmmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmpEndArea0_checked, mmpm_node_rppmmmmmmmpEndArea1_checked]

theorem mmpm_node_rppmmmmmmmpEnd_checked : mmpm_node_rppmmmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmmmpEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmmmmmmpEndSigns_checked mmpm_node_rppmmmmmmmpEndArea_checked
  rw [← mmpm_node_rppmmmmmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmmmmmmp : Branch :=
  .area mmpm_node_rppmmmmmmmpEnd

theorem mmpm_node_rppmmmmmmmp_checked : mmpm_node_rppmmmmmmmp.check .mmpm [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true := by
  change mmpm_node_rppmmmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmmmpEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true
  rw [mmpm_node_rppmmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
