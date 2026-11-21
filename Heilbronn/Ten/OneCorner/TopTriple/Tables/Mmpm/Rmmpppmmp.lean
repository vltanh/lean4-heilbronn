module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpppmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-8363073499) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-178707354029) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-244068333151) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-43080490013) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-115082064317) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-178707354029) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (29157774487) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-22608519697) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-107985369) 800000000)),
    .box (1, 3, 8) true ((mkRat (1144650799) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1223681037) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-6725176231) 200000000000)),
    .box (2, 4, 8) false ((mkRat (383881463) 62500000000)),
    .box (2, 4, 9) false ((mkRat (2353727271) 31250000000)),
    .box (2, 6, 7) false ((mkRat (84259108623) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-27543433599) 500000000000)),
    .box (6, 8, 9) true ((mkRat (44986735289) 500000000000)),
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (11222484869) 20000000000)),
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (121588785561) 200000000000)),
    .capacity ⟨(2, 7, 9), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (121588785561) 200000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (176960724889) 1000000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420667) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 2, 8) true, ((mkRat (158469044903) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (133457867751) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (11222484869) 20000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (21143282489) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (21143282489) 40000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (890973) 1000000))),
    (.cap (2, 7, 9) true .box, ((mkRat (121588785561) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (555335452143) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (555335452143) 1000000000000)))], #[⟨.relation (.fan (2, 3, 9) 6), [34, 16, 20], ⟨areaIndex (2, 3, 6), false, ((mkRat (342583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [13, 16, 14, 15, 36], ⟨areaIndex (2, 4, 6), true, ((mkRat (120391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [18, 22, 19, 21, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (32949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [13, 1, 10, 3, 30], ⟨areaIndex (1, 2, 4), true, ((mkRat (100703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [40, 10, 23, 42, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (100767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [18, 27, 41, 26, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (138293) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 1 4 6 8), [43, 5, 24, 0, 11, 3, 32], ⟨areaIndex (0, 2, 6), true, ((mkRat (67679) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 9), [20, 4, 16, 8, 12, 9, 39], ⟨areaIndex (0, 7, 9), true, ((mkRat (179087) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [17, 46, 25, 8, 44, 9, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (119787) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 9), [45, 44, 16, 7, 6, 17, 33], ⟨areaIndex (0, 6, 9), true, ((mkRat (101813) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 44, 46, 17, 48, 18, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (189743) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 4), [2, 25, 7, 16, 3, 47, 33], ⟨areaIndex (0, 6, 9), true, ((mkRat (227533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [44, 7, 29], ⟨areaIndex (0, 4, 9), true, ((mkRat (117433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 50, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (127569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 26, 52, 51, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (149957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 9, false⟩, [31, 49, 50, 9, 53, 26], ⟨areaIndex (4, 6, 9), false, ((mkRat (90883) 1000000))⟩⟩]⟩, .interval 25 54⟩

def mmpm_node_rmmpppmmpEndInput : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmpppmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmpppmmpEndSignData1 : List SignStep := (mmpm_node_rmmpppmmpEnd.signs.drop 0).take 8
def mmpm_node_rmmpppmmpEndFacts1 : List SFact := mmpm_node_rmmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmpEndFacts0
theorem mmpm_node_rmmpppmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts0 mmpm_node_rmmpppmmpEndSignData1 = some mmpm_node_rmmpppmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpppmmpEndSignData2 : List SignStep := (mmpm_node_rmmpppmmpEnd.signs.drop 8).take 8
def mmpm_node_rmmpppmmpEndFacts2 : List SFact := mmpm_node_rmmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmpEndFacts1
theorem mmpm_node_rmmpppmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts1 mmpm_node_rmmpppmmpEndSignData2 = some mmpm_node_rmmpppmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpppmmpEndSignData3 : List SignStep := (mmpm_node_rmmpppmmpEnd.signs.drop 16).take 8
def mmpm_node_rmmpppmmpEndFacts3 : List SFact := mmpm_node_rmmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmpEndFacts2
theorem mmpm_node_rmmpppmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts2 mmpm_node_rmmpppmmpEndSignData3 = some mmpm_node_rmmpppmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpppmmpEndSignData4 : List SignStep := (mmpm_node_rmmpppmmpEnd.signs.drop 24).take 7
def mmpm_node_rmmpppmmpEndFacts4 : List SFact := mmpm_node_rmmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppmmpEndFacts3
theorem mmpm_node_rmmpppmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts3 mmpm_node_rmmpppmmpEndSignData4 = some mmpm_node_rmmpppmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts0 mmpm_node_rmmpppmmpEnd.signs = some mmpm_node_rmmpppmmpEndFacts4 := by
  let chunks := mmpm_node_rmmpppmmpEndSignData1 ++ (mmpm_node_rmmpppmmpEndSignData2 ++ (mmpm_node_rmmpppmmpEndSignData3 ++ (mmpm_node_rmmpppmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts0 steps = some mmpm_node_rmmpppmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppmmpEndSigns1_checked (replaySigns_compose mmpm_node_rmmpppmmpEndSigns2_checked (replaySigns_compose mmpm_node_rmmpppmmpEndSigns3_checked (mmpm_node_rmmpppmmpEndSigns4_checked))))

theorem mmpm_node_rmmpppmmpEndSeeds0_checked :
    (listSlice mmpm_node_rmmpppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSeeds1_checked :
    (listSlice mmpm_node_rmmpppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSeeds2_checked :
    (listSlice mmpm_node_rmmpppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSeeds3_checked :
    (listSlice mmpm_node_rmmpppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSeeds4_checked :
    (listSlice mmpm_node_rmmpppmmpEnd.area.seeds (32,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndSeeds_checked : mmpm_node_rmmpppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmpEndSeeds0_checked, mmpm_node_rmmpppmmpEndSeeds1_checked, mmpm_node_rmmpppmmpEndSeeds2_checked, mmpm_node_rmmpppmmpEndSeeds3_checked, mmpm_node_rmmpppmmpEndSeeds4_checked]

def mmpm_node_rmmpppmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (176960724889) 1000000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420667) 1000000))⟩,
    ⟨27, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨28, true, ((mkRat (158469044903) 1000000000000))⟩,
    ⟨29, true, ((mkRat (133457867751) 500000000000))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨79, false, ((mkRat (11222484869) 20000000000))⟩,
    ⟨148, false, ((mkRat (21143282489) 40000000000))⟩,
    ⟨234, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨239, false, ((mkRat (21143282489) 40000000000))⟩,
    ⟨247, false, ((mkRat (890973) 1000000))⟩,
    ⟨279, false, ((mkRat (121588785561) 200000000000))⟩,
    ⟨379, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨478, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨236, false, ((mkRat (342583) 1000000))⟩,
    ⟨246, true, ((mkRat (120391) 1000000))⟩,
    ⟨348, true, ((mkRat (32949) 250000))⟩,
    ⟨124, true, ((mkRat (100703) 500000))⟩,
    ⟨146, true, ((mkRat (100767) 1000000))⟩,
    ⟨349, true, ((mkRat (138293) 1000000))⟩,
    ⟨26, true, ((mkRat (67679) 500000))⟩,
    ⟨79, true, ((mkRat (179087) 500000))⟩,
    ⟨369, true, ((mkRat (119787) 1000000))⟩,
    ⟨69, true, ((mkRat (101813) 500000))⟩,
    ⟨679, true, ((mkRat (189743) 1000000))⟩,
    ⟨69, true, ((mkRat (227533) 1000000))⟩,
    ⟨49, true, ((mkRat (117433) 500000))⟩,
    ⟨79, true, ((mkRat (127569) 250000))⟩,
    ⟨49, false, ((mkRat (149957) 500000))⟩,
    ⟨469, false, ((mkRat (90883) 1000000))⟩]
theorem mmpm_node_rmmpppmmpEndRecords_eq : mmpm_node_rmmpppmmpEndRecords = mmpm_node_rmmpppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppmmpEndArea0_checked :
    mmpm_node_rmmpppmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 mmpm_node_rmmpppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndArea1_checked :
    mmpm_node_rmmpppmmpEnd.area.checkSlice .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 mmpm_node_rmmpppmmpEndRecords (12,4) = true := by
  decide +kernel

theorem mmpm_node_rmmpppmmpEndArea_checked :
    mmpm_node_rmmpppmmpEnd.area.check .mmpm mmpm_node_rmmpppmmpEndInput mmpm_node_rmmpppmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppmmpEndRecords [(0, 12), (12, 4)] mmpm_node_rmmpppmmpEndRecords_eq (by decide +kernel) mmpm_node_rmmpppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppmmpEndArea0_checked, mmpm_node_rmmpppmmpEndArea1_checked]

theorem mmpm_node_rmmpppmmpEnd_checked : mmpm_node_rmmpppmmpEnd.check .mmpm mmpm_node_rmmpppmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpppmmpEndSigns_checked mmpm_node_rmmpppmmpEndArea_checked
  rw [← mmpm_node_rmmpppmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpppmmp : Branch :=
  .area mmpm_node_rmmpppmmpEnd

theorem mmpm_node_rmmpppmmp_checked : mmpm_node_rmmpppmmp.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmpppmmpEnd.check .mmpm mmpm_node_rmmpppmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rmmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
