module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (779778553) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-228909601669) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-17623094037) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-4465426211) 15625000000)),
    .box (0, 6, 8) true ((mkRat (51759077219) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-74387629351) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-206132164963) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-881868803) 15625000000)),
    .box (1, 6, 7) true ((mkRat (463291349) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-126679414883) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (17156249) 1953125000)),
    .box (2, 4, 9) false ((mkRat (-5623965059) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-10134141037) 250000000000)),
    .box (3, 6, 8) false ((mkRat (147426587) 100000000000)),
    .box (3, 6, 9) false ((mkRat (172889121) 1953125000)),
    .box (4, 6, 7) true ((mkRat (-12239519319) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (38891437) 488281250)),
    .box (6, 7, 9) true ((mkRat (-61238817) 31250000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (29669907431) 31250000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (22609164909) 31250000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (96258265749) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (846353) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494372402827) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233385638761) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (725820838363) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (355209) 500000))),
    (.cap (4, 7, 8) true .box, ((mkRat (195250217493) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [14, 8, 5], ⟨areaIndex (0, 2, 9), false, ((mkRat (474353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [1, 2, 13, 17, 16], ⟨areaIndex (0, 2, 4), true, ((mkRat (69517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 8, 9⟩), [20, 16, 0, 5, 1], ⟨areaIndex (0, 3, 9), false, ((mkRat (31281) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [18, 20, 8, 21, 1], ⟨areaIndex (2, 4, 9), false, ((mkRat (261999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [6, 2, 9, 0, 22], ⟨areaIndex (2, 3, 4), true, ((mkRat (437233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [9, 3, 10, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (18261) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [24, 4, 25, 21, 15], ⟨areaIndex (2, 4, 7), true, ((mkRat (52831) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [26, 12, 7, 11, 19], ⟨areaIndex (2, 4, 9), true, ((mkRat (16621) 62500))⟩⟩]⟩, .interval 27 23⟩

def ppmp_node_rpmmmmmpEndInput : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]

def ppmp_node_rpmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))

def ppmp_node_rpmmmmmpEndSignData1 : List SignStep := (ppmp_node_rpmmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rpmmmmmpEndFacts1 : List SFact := ppmp_node_rpmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmpEndFacts0
theorem ppmp_node_rpmmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts0 ppmp_node_rpmmmmmpEndSignData1 = some ppmp_node_rpmmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmmmmpEndSignData2 : List SignStep := (ppmp_node_rpmmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rpmmmmmpEndFacts2 : List SFact := ppmp_node_rpmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmpEndFacts1
theorem ppmp_node_rpmmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts1 ppmp_node_rpmmmmmpEndSignData2 = some ppmp_node_rpmmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmmmmpEndSignData3 : List SignStep := (ppmp_node_rpmmmmmpEnd.signs.drop 16).take 7
def ppmp_node_rpmmmmmpEndFacts3 : List SFact := ppmp_node_rpmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmpEndFacts2
theorem ppmp_node_rpmmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts2 ppmp_node_rpmmmmmpEndSignData3 = some ppmp_node_rpmmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts0 ppmp_node_rpmmmmmpEnd.signs = some ppmp_node_rpmmmmmpEndFacts3 := by
  let chunks := ppmp_node_rpmmmmmpEndSignData1 ++ (ppmp_node_rpmmmmmpEndSignData2 ++ (ppmp_node_rpmmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rpmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts0 steps = some ppmp_node_rpmmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rpmmmmmpEndSigns2_checked (ppmp_node_rpmmmmmpEndSigns3_checked)))

theorem ppmp_node_rpmmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rpmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rpmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rpmmmmmpEnd.area.seeds (16,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmpEndSeeds_checked : ppmp_node_rpmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmpEndSeeds0_checked, ppmp_node_rpmmmmmpEndSeeds1_checked, ppmp_node_rpmmmmmpEndSeeds2_checked]

def ppmp_node_rpmmmmmpEndRecords : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (29669907431) 31250000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (22609164909) 31250000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨289, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (96258265749) 500000000000))⟩,
    ⟨28, false, ((mkRat (846353) 1000000))⟩,
    ⟨34, false, ((mkRat (494372402827) 500000000000))⟩,
    ⟨38, false, ((mkRat (233385638761) 250000000000))⟩,
    ⟨48, false, ((mkRat (725820838363) 1000000000000))⟩,
    ⟨248, false, ((mkRat (355209) 500000))⟩,
    ⟨478, false, ((mkRat (195250217493) 500000000000))⟩,
    ⟨29, false, ((mkRat (474353) 1000000))⟩,
    ⟨24, true, ((mkRat (69517) 125000))⟩,
    ⟨39, false, ((mkRat (31281) 50000))⟩,
    ⟨249, false, ((mkRat (261999) 1000000))⟩,
    ⟨234, true, ((mkRat (437233) 1000000))⟩,
    ⟨347, true, ((mkRat (18261) 100000))⟩,
    ⟨247, true, ((mkRat (52831) 125000))⟩,
    ⟨249, true, ((mkRat (16621) 62500))⟩]
theorem ppmp_node_rpmmmmmpEndRecords_eq : ppmp_node_rpmmmmmpEndRecords = ppmp_node_rpmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmmmpEndArea0_checked :
    ppmp_node_rpmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 ppmp_node_rpmmmmmpEndRecords (0,8) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmpEndArea_checked :
    ppmp_node_rpmmmmmpEnd.area.check .ppmp ppmp_node_rpmmmmmpEndInput ppmp_node_rpmmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmmmpEndRecords [(0, 8)] ppmp_node_rpmmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rpmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmpEndArea0_checked]

theorem ppmp_node_rpmmmmmpEnd_checked : ppmp_node_rpmmmmmpEnd.check .ppmp ppmp_node_rpmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmmmmpEndSigns_checked ppmp_node_rpmmmmmpEndArea_checked
  rw [← ppmp_node_rpmmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmmmmp : Branch :=
  .area ppmp_node_rpmmmmmpEnd

theorem ppmp_node_rpmmmmmp_checked : ppmp_node_rpmmmmmp.check .ppmp [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rpmmmmmpEnd.check .ppmp ppmp_node_rpmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rpmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
