module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11889439313) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-4769391337) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-3818151639) 7812500000)),
    .box (0, 4, 6) false ((mkRat (-23313257701) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-3334933311) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-107232932361) 500000000000)),
    .box (0, 7, 8) false ((mkRat (52210447481) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (-365045893) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-96180921133) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-72868434133) 500000000000)),
    .box (1, 3, 8) true ((mkRat (56121594973) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-700369711) 200000000000)),
    .box (1, 6, 7) true ((mkRat (4492940127) 250000000000)),
    .box (1, 6, 9) true ((mkRat (26636321213) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-46146597337) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-4725948543) 50000000000)),
    .box (2, 4, 9) false ((mkRat (7178667727) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-3302354913) 62500000000)),
    .box (2, 8, 9) true ((mkRat (31466929319) 500000000000)),
    .box (3, 6, 8) false ((mkRat (8019266773) 125000000000)),
    .box (4, 6, 9) true ((mkRat (5179495289) 62500000000)),
    .box (6, 8, 9) true ((mkRat (3182724781) 62500000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .capacity ⟨(0, 2, 7), [6, 8], 9, ((0, 7, 9), true)⟩ true ((mkRat (816409) 1000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .mesh (1, 2, 7, 8, 6, 9) false,
    .mesh (2, 4, 7, 9, 6, 8) true],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (59420936863) 62500000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (4769391337) 25000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (78602347331) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 7) true, ((mkRat (121060088991) 1000000000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (912637) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (816409) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494196018737) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (454823939193) 500000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (341342749) 625000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (983960939467) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449049) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (397896481263) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (105505493003) 200000000000)))], #[⟨.relation (.fan (0, 2, 7) 8), [26, 18, 7], ⟨areaIndex (0, 2, 8), false, ((mkRat (444409) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [31, 13, 17], ⟨areaIndex (4, 6, 7), false, ((mkRat (263049) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [31, 15, 18], ⟨areaIndex (4, 7, 8), false, ((mkRat (263049) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [31, 16, 23], ⟨areaIndex (2, 7, 9), false, ((mkRat (263049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [3, 6, 4, 5, 29], ⟨areaIndex (0, 3, 6), true, ((mkRat (75331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [8, 38, 9, 2, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (61417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [19, 22, 20, 21, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (138743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [19, 0, 11, 2, 28], ⟨areaIndex (1, 3, 4), true, ((mkRat (168153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [14, 39, 13, 19, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (62967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [19, 24, 40, 23, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (73603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [12, 7, 18, 3, 26], ⟨areaIndex (3, 7, 8), true, ((mkRat (120427) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 6), [41, 17, 10, 12, 9, 14, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (34227) 250000))⟩⟩,
    ⟨.relation (.six 2 7 3 4 8 9), [24, 12, 22, 14, 43, 18, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (96453) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [1, 46, 18, 2, 7, 42, 32], ⟨areaIndex (0, 2, 8), true, ((mkRat (389717) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 7 8), [1, 46, 18, 2, 7, 42, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (697857) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [5, 46, 7, 45, 6, 48, 27], ⟨areaIndex (6, 7, 8), true, ((mkRat (122459) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 2 3 4 6), [42, 49, 45, 18, 13, 44, 36], ⟨areaIndex (2, 3, 6), true, ((mkRat (118773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [5, 6, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (308459) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [50, 13, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (348681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 8, 3, 4, false⟩, [26, 18, 51, 47, 2, 52, 32], ⟨areaIndex (3, 4, 8), false, ((mkRat (164431) 1000000))⟩⟩]⟩, .interval 46 53⟩

def mmpm_node_rpmmmmmmpEndInput : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]

def mmpm_node_rpmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))

def mmpm_node_rpmmmmmmpEndSignData1 : List SignStep := (mmpm_node_rpmmmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rpmmmmmmpEndFacts1 : List SFact := mmpm_node_rpmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmpEndFacts0
theorem mmpm_node_rpmmmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts0 mmpm_node_rpmmmmmmpEndSignData1 = some mmpm_node_rpmmmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rpmmmmmmpEndSignData2 : List SignStep := (mmpm_node_rpmmmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rpmmmmmmpEndFacts2 : List SFact := mmpm_node_rpmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmpEndFacts1
theorem mmpm_node_rpmmmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts1 mmpm_node_rpmmmmmmpEndSignData2 = some mmpm_node_rpmmmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rpmmmmmmpEndSignData3 : List SignStep := (mmpm_node_rpmmmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rpmmmmmmpEndFacts3 : List SFact := mmpm_node_rpmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmpEndFacts2
theorem mmpm_node_rpmmmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts2 mmpm_node_rpmmmmmmpEndSignData3 = some mmpm_node_rpmmmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rpmmmmmmpEndSignData4 : List SignStep := (mmpm_node_rpmmmmmmpEnd.signs.drop 24).take 8
def mmpm_node_rpmmmmmmpEndFacts4 : List SFact := mmpm_node_rpmmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmpEndFacts3
theorem mmpm_node_rpmmmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts3 mmpm_node_rpmmmmmmpEndSignData4 = some mmpm_node_rpmmmmmmpEndFacts4 := by
  decide +kernel

def mmpm_node_rpmmmmmmpEndSignData5 : List SignStep := (mmpm_node_rpmmmmmmpEnd.signs.drop 32).take 1
def mmpm_node_rpmmmmmmpEndFacts5 : List SFact := mmpm_node_rpmmmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmmmpEndFacts4
theorem mmpm_node_rpmmmmmmpEndSigns5_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts4 mmpm_node_rpmmmmmmpEndSignData5 = some mmpm_node_rpmmmmmmpEndFacts5 := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts0 mmpm_node_rpmmmmmmpEnd.signs = some mmpm_node_rpmmmmmmpEndFacts5 := by
  let chunks := mmpm_node_rpmmmmmmpEndSignData1 ++ (mmpm_node_rpmmmmmmpEndSignData2 ++ (mmpm_node_rpmmmmmmpEndSignData3 ++ (mmpm_node_rpmmmmmmpEndSignData4 ++ (mmpm_node_rpmmmmmmpEndSignData5))))
  have hSteps : chunks = mmpm_node_rpmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts0 steps = some mmpm_node_rpmmmmmmpEndFacts5)
    hSteps (replaySigns_compose mmpm_node_rpmmmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rpmmmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rpmmmmmmpEndSigns3_checked (replaySigns_compose mmpm_node_rpmmmmmmpEndSigns4_checked (mmpm_node_rpmmmmmmpEndSigns5_checked)))))

theorem mmpm_node_rpmmmmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rpmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rpmmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rpmmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rpmmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rpmmmmmmpEnd.area.seeds (32,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndSeeds_checked : mmpm_node_rpmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmpEndSeeds0_checked, mmpm_node_rpmmmmmmpEndSeeds1_checked, mmpm_node_rpmmmmmmpEndSeeds2_checked, mmpm_node_rpmmmmmmpEndSeeds3_checked, mmpm_node_rpmmmmmmpEndSeeds4_checked]

def mmpm_node_rpmmmmmmpEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (59420936863) 62500000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (4769391337) 25000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (78602347331) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (121060088991) 1000000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (823) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (912637) 1000000))⟩,
    ⟨27, false, ((mkRat (816409) 1000000))⟩,
    ⟨34, false, ((mkRat (494196018737) 500000000000))⟩,
    ⟨47, false, ((mkRat (454823939193) 500000000000))⟩,
    ⟨78, false, ((mkRat (341342749) 625000000))⟩,
    ⟨127, false, ((mkRat (983960939467) 1000000000000))⟩,
    ⟨247, false, ((mkRat (449049) 500000))⟩,
    ⟨347, false, ((mkRat (397896481263) 500000000000))⟩,
    ⟨379, false, ((mkRat (105505493003) 200000000000))⟩,
    ⟨28, false, ((mkRat (444409) 1000000))⟩,
    ⟨467, false, ((mkRat (263049) 500000))⟩,
    ⟨478, false, ((mkRat (263049) 500000))⟩,
    ⟨279, false, ((mkRat (263049) 500000))⟩,
    ⟨36, true, ((mkRat (75331) 500000))⟩,
    ⟨346, true, ((mkRat (61417) 500000))⟩,
    ⟨348, true, ((mkRat (138743) 1000000))⟩,
    ⟨134, true, ((mkRat (168153) 1000000))⟩,
    ⟨234, true, ((mkRat (62967) 200000))⟩,
    ⟨349, true, ((mkRat (73603) 500000))⟩,
    ⟨378, true, ((mkRat (120427) 1000000))⟩,
    ⟨346, true, ((mkRat (34227) 250000))⟩,
    ⟨348, true, ((mkRat (96453) 500000))⟩,
    ⟨28, true, ((mkRat (389717) 1000000))⟩,
    ⟨347, true, ((mkRat (697857) 1000000))⟩,
    ⟨678, true, ((mkRat (122459) 1000000))⟩,
    ⟨236, true, ((mkRat (118773) 1000000))⟩,
    ⟨78, true, ((mkRat (308459) 1000000))⟩,
    ⟨234, true, ((mkRat (348681) 1000000))⟩,
    ⟨348, false, ((mkRat (164431) 1000000))⟩]
theorem mmpm_node_rpmmmmmmpEndRecords_eq : mmpm_node_rpmmmmmmpEndRecords = mmpm_node_rpmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmmmpEndArea0_checked :
    mmpm_node_rpmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 mmpm_node_rpmmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndArea1_checked :
    mmpm_node_rpmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 mmpm_node_rpmmmmmmpEndRecords (12,8) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmmmpEndArea_checked :
    mmpm_node_rpmmmmmmpEnd.area.check .mmpm mmpm_node_rpmmmmmmpEndInput mmpm_node_rpmmmmmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmmmpEndRecords [(0, 12), (12, 8)] mmpm_node_rpmmmmmmpEndRecords_eq (by decide +kernel) mmpm_node_rpmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmmmpEndArea0_checked, mmpm_node_rpmmmmmmpEndArea1_checked]

theorem mmpm_node_rpmmmmmmpEnd_checked : mmpm_node_rpmmmmmmpEnd.check .mmpm mmpm_node_rpmmmmmmpEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmmmmmmpEndSigns_checked mmpm_node_rpmmmmmmpEndArea_checked
  rw [← mmpm_node_rpmmmmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rpmmmmmmp : Branch :=
  .area mmpm_node_rpmmmmmmpEnd

theorem mmpm_node_rpmmmmmmp_checked : mmpm_node_rpmmmmmmp.check .mmpm [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))] (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rpmmmmmmpEnd.check .mmpm mmpm_node_rpmmmmmmpEndInput (Bracket.fact (2, 7, 8) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rpmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
