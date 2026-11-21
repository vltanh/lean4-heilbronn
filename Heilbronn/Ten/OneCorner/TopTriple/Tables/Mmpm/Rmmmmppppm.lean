module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmppppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4476120851) 15625000000)),
    .box (0, 3, 8) true ((mkRat (-21109577333) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-13432384123) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-11171980579) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-13024109123) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-14881577333) 62500000000)),
    .box (0, 8, 9) true ((mkRat (811025557) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-37914765183) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-116125776621) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-3372909151) 31250000000)),
    .box (1, 3, 9) true ((mkRat (-873050093) 7812500000)),
    .box (1, 7, 8) false ((mkRat (-7862391613) 100000000000)),
    .box (1, 8, 9) true ((mkRat (4642616491) 62500000000)),
    .box (2, 4, 8) false ((mkRat (-2474777927) 15625000000)),
    .box (2, 4, 9) false ((mkRat (-232555697) 12500000000)),
    .box (2, 6, 7) false ((mkRat (-119599859) 1250000000)),
    .box (2, 6, 8) false ((mkRat (-955562131) 25000000000)),
    .box (2, 6, 9) false ((mkRat (4710772469) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-5583105389) 100000000000)),
    .box (2, 8, 9) true ((mkRat (9044521089) 125000000000)),
    .box (3, 6, 8) false ((mkRat (4079972041) 500000000000)),
    .box (3, 6, 9) false ((mkRat (14699767881) 250000000000)),
    .box (4, 6, 8) true ((mkRat (6656309979) 250000000000)),
    .box (4, 6, 9) true ((mkRat (4020948991) 125000000000)),
    .box (6, 7, 8) false ((mkRat (7698971423) 125000000000)),
    .box (6, 8, 9) true ((mkRat (1188561943) 50000000000)),
    .support ⟨(6, 8, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .mesh (1, 3, 7, 8, 6, 9) false],
    ⟨[(.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (237781129479) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (66687) 100000))),
    (.floor (0, 3, 9) true, ((mkRat (13432384123) 25000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (47143004337) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (426483) 500000))),
    (.cap (0, 3, 7) true .box, ((mkRat (112898822669) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (112898822669) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (445487) 500000)))], #[⟨.relation (.fan (1, 3, 7) 6), [17, 7, 9], ⟨areaIndex (3, 6, 7), false, ((mkRat (259487) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [17, 11, 10], ⟨areaIndex (1, 3, 9), false, ((mkRat (259487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [1, 0, 15, 13, 16], ⟨areaIndex (0, 1, 3), true, ((mkRat (542259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [18, 19, 11, 7, 8], ⟨areaIndex (3, 6, 9), false, ((mkRat (73933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [18, 14, 9, 2, 8], ⟨areaIndex (0, 6, 7), false, ((mkRat (311799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 7⟩), [11, 5, 3, 12, 21], ⟨areaIndex (0, 7, 9), true, ((mkRat (256703) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [7, 4, 9, 1, 18, 13, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (65109) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [12, 20, 23, 7, 5, 8, 19], ⟨areaIndex (0, 6, 7), true, ((mkRat (58131) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [22, 19, 23, 7, 5, 8, 12], ⟨areaIndex (0, 1, 3), false, ((mkRat (2641) 4000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [6, 25, 1, 9, 13, 18, 26], ⟨areaIndex (4, 6, 7), true, ((mkRat (5883) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [27, 16, 25], ⟨areaIndex (0, 4, 6), false, ((mkRat (29503) 125000))⟩⟩]⟩, .interval 24 28⟩

def mmpm_node_rmmmmppppmEndInput : Box := [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))]

def mmpm_node_rmmmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))))

def mmpm_node_rmmmmppppmEndSignData1 : List SignStep := (mmpm_node_rmmmmppppmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmppppmEndFacts1 : List SFact := mmpm_node_rmmmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppmEndFacts0
theorem mmpm_node_rmmmmppppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts0 mmpm_node_rmmmmppppmEndSignData1 = some mmpm_node_rmmmmppppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmppppmEndSignData2 : List SignStep := (mmpm_node_rmmmmppppmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmppppmEndFacts2 : List SFact := mmpm_node_rmmmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppmEndFacts1
theorem mmpm_node_rmmmmppppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts1 mmpm_node_rmmmmppppmEndSignData2 = some mmpm_node_rmmmmppppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmppppmEndSignData3 : List SignStep := (mmpm_node_rmmmmppppmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmppppmEndFacts3 : List SFact := mmpm_node_rmmmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppmEndFacts2
theorem mmpm_node_rmmmmppppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts2 mmpm_node_rmmmmppppmEndSignData3 = some mmpm_node_rmmmmppppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmppppmEndSignData4 : List SignStep := (mmpm_node_rmmmmppppmEnd.signs.drop 24).take 4
def mmpm_node_rmmmmppppmEndFacts4 : List SFact := mmpm_node_rmmmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmppppmEndFacts3
theorem mmpm_node_rmmmmppppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts3 mmpm_node_rmmmmppppmEndSignData4 = some mmpm_node_rmmmmppppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmppppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts0 mmpm_node_rmmmmppppmEnd.signs = some mmpm_node_rmmmmppppmEndFacts4 := by
  let chunks := mmpm_node_rmmmmppppmEndSignData1 ++ (mmpm_node_rmmmmppppmEndSignData2 ++ (mmpm_node_rmmmmppppmEndSignData3 ++ (mmpm_node_rmmmmppppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts0 steps = some mmpm_node_rmmmmppppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmppppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmppppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmppppmEndSigns3_checked (mmpm_node_rmmmmppppmEndSigns4_checked))))

theorem mmpm_node_rmmmmppppmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppmEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmppppmEnd.area.seeds (16,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppmEndSeeds_checked : mmpm_node_rmmmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppmEndSeeds0_checked, mmpm_node_rmmmmppppmEndSeeds1_checked, mmpm_node_rmmmmppppmEndSeeds2_checked]

def mmpm_node_rmmmmppppmEndRecords : Array Endpoint := #[⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (237781129479) 250000000000))⟩,
    ⟨37, true, ((mkRat (66687) 100000))⟩,
    ⟨39, true, ((mkRat (13432384123) 25000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (47143004337) 250000000000))⟩,
    ⟨17, false, ((mkRat (426483) 500000))⟩,
    ⟨37, false, ((mkRat (112898822669) 125000000000))⟩,
    ⟨47, false, ((mkRat (112898822669) 125000000000))⟩,
    ⟨137, false, ((mkRat (445487) 500000))⟩,
    ⟨367, false, ((mkRat (259487) 500000))⟩,
    ⟨139, false, ((mkRat (259487) 500000))⟩,
    ⟨13, true, ((mkRat (542259) 1000000))⟩,
    ⟨369, false, ((mkRat (73933) 250000))⟩,
    ⟨67, false, ((mkRat (311799) 1000000))⟩,
    ⟨79, true, ((mkRat (256703) 1000000))⟩,
    ⟨46, true, ((mkRat (65109) 250000))⟩,
    ⟨67, true, ((mkRat (58131) 200000))⟩,
    ⟨13, false, ((mkRat (2641) 4000))⟩,
    ⟨467, true, ((mkRat (5883) 15625))⟩,
    ⟨46, false, ((mkRat (29503) 125000))⟩]
theorem mmpm_node_rmmmmppppmEndRecords_eq : mmpm_node_rmmmmppppmEndRecords = mmpm_node_rmmmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmppppmEndArea0_checked :
    mmpm_node_rmmmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 mmpm_node_rmmmmppppmEndRecords (0,11) = true := by
  decide +kernel

theorem mmpm_node_rmmmmppppmEndArea_checked :
    mmpm_node_rmmmmppppmEnd.area.check .mmpm mmpm_node_rmmmmppppmEndInput mmpm_node_rmmmmppppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmppppmEndRecords [(0, 11)] mmpm_node_rmmmmppppmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmppppmEndArea0_checked]

theorem mmpm_node_rmmmmppppmEnd_checked : mmpm_node_rmmmmppppmEnd.check .mmpm mmpm_node_rmmmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmppppmEndSigns_checked mmpm_node_rmmmmppppmEndArea_checked
  rw [← mmpm_node_rmmmmppppmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmppppm : Branch :=
  .area mmpm_node_rmmmmppppmEnd

theorem mmpm_node_rmmmmppppm_checked : mmpm_node_rmmmmppppm.check .mmpm [((mkRat (513653) 1000000), (mkRat (426483) 500000)), ((mkRat (210333) 500000), (mkRat (426483) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (54513) 500000), (mkRat (110539) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (45139) 250000), (mkRat (15991) 31250)), ((mkRat (999) 2500), (mkRat (715639) 1000000)), ((mkRat (221987) 250000), 1), ((mkRat (221987) 250000), 1), ((mkRat (336407) 500000), (mkRat (111953) 125000)), ((mkRat (133939) 250000), (mkRat (34343) 50000)), ((mkRat (109027) 250000), (mkRat (34343) 50000)), ((mkRat (137829) 200000), (mkRat (111953) 125000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true := by
  change mmpm_node_rmmmmppppmEnd.check .mmpm mmpm_node_rmmmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
