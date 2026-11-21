module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmpppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmpppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-13330778583) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-23028064821) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-3237391373) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-26617779221) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-170871503631) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-208726634067) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-65283742909) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (7104786681) 250000000000)),
    .box (1, 7, 9) true ((mkRat (3845170673) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-19041571557) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (26162062407) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-45345348039) 500000000000)),
    .box (3, 6, 8) false ((mkRat (10751982067) 200000000000)),
    .box (6, 7, 9) true ((mkRat (92327044131) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (597156316357) 1000000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (429841) 1000000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 7) true, ((mkRat (86681) 500000))),
    (.floor (0, 4, 7) false, ((mkRat (16069263563) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (354787) 1000000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 3) true, ((mkRat (178494909603) 1000000000000))),
    (.floor (1, 2, 7) true, ((mkRat (183644108353) 500000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (66735213651) 250000000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.floor (2, 7, 8) true, ((mkRat (59593613973) 500000000000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (26227005123) 40000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (88754433301) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (800881) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233439935983) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193611500233) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (616984001) 781250000))),
    (.cap (1, 3, 7) true .box, ((mkRat (420091) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (813370435357) 1000000000000))),
    (.cap (2, 6, 8) false .box, ((mkRat (1529194609) 3125000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6287269681) 15625000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (235351157617) 500000000000)))], #[⟨.relation (.fan (1, 2, 8) 9), [29, 19, 13], ⟨areaIndex (1, 2, 9), false, ((mkRat (30187) 50000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [32, 19, 23], ⟨areaIndex (2, 6, 9), false, ((mkRat (303343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [1, 0, 25, 24, 27], ⟨areaIndex (0, 1, 2), true, ((mkRat (97413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 6, 7⟩), [7, 12, 8, 10, 30], ⟨areaIndex (1, 2, 6), true, ((mkRat (4833) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [17, 37, 38, 1, 29], ⟨areaIndex (0, 2, 6), true, ((mkRat (35001) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [18, 38, 17, 8, 29], ⟨areaIndex (2, 6, 7), true, ((mkRat (14799) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [15, 11, 20, 7, 30], ⟨areaIndex (2, 3, 8), true, ((mkRat (193153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 8, 9⟩), [17, 5, 39, 23, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (13919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [20, 3, 21, 2, 28], ⟨areaIndex (3, 4, 7), true, ((mkRat (158939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [41, 6, 20, 1, 27], ⟨areaIndex (2, 7, 8), true, ((mkRat (106339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [19, 42, 1, 23, 32], ⟨areaIndex (0, 8, 9), true, ((mkRat (39587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [44, 45, 19, 6, 26], ⟨areaIndex (7, 8, 9), true, ((mkRat (61319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [6, 23, 42, 46, 34], ⟨areaIndex (0, 8, 9), true, ((mkRat (173383) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [14, 6, 43, 1, 15, 4, 27], ⟨areaIndex (2, 4, 7), true, ((mkRat (351863) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [16, 6, 40, 4, 48, 42, 26], ⟨areaIndex (4, 6, 7), true, ((mkRat (2073) 10000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [23, 37, 47, 38, 5, 9, 35], ⟨areaIndex (0, 6, 8), true, ((mkRat (171613) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 8), [17, 0, 50, 7, 1, 10, 31], ⟨areaIndex (0, 2, 6), true, ((mkRat (132227) 500000))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [17, 22, 23, 48, 19, 49, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (193717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [52, 51, 5], ⟨areaIndex (0, 2, 9), true, ((mkRat (551171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [19, 53, 47], ⟨areaIndex (0, 2, 8), true, ((mkRat (408777) 500000))⟩⟩]⟩, .interval 54 26⟩

def ppmp_node_rmppmpppmEndInput : Box := [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))]

def ppmp_node_rmppmpppmEndFacts0 : List SFact := (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmpppmEndSignData1 : List SignStep := (ppmp_node_rmppmpppmEnd.signs.drop 0).take 8
def ppmp_node_rmppmpppmEndFacts1 : List SFact := ppmp_node_rmppmpppmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpppmEndFacts0
theorem ppmp_node_rmppmpppmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts0 ppmp_node_rmppmpppmEndSignData1 = some ppmp_node_rmppmpppmEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmpppmEndSignData2 : List SignStep := (ppmp_node_rmppmpppmEnd.signs.drop 8).take 8
def ppmp_node_rmppmpppmEndFacts2 : List SFact := ppmp_node_rmppmpppmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpppmEndFacts1
theorem ppmp_node_rmppmpppmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts1 ppmp_node_rmppmpppmEndSignData2 = some ppmp_node_rmppmpppmEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmpppmEndSignData3 : List SignStep := (ppmp_node_rmppmpppmEnd.signs.drop 16).take 6
def ppmp_node_rmppmpppmEndFacts3 : List SFact := ppmp_node_rmppmpppmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpppmEndFacts2
theorem ppmp_node_rmppmpppmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts2 ppmp_node_rmppmpppmEndSignData3 = some ppmp_node_rmppmpppmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts0 ppmp_node_rmppmpppmEnd.signs = some ppmp_node_rmppmpppmEndFacts3 := by
  let chunks := ppmp_node_rmppmpppmEndSignData1 ++ (ppmp_node_rmppmpppmEndSignData2 ++ (ppmp_node_rmppmpppmEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts0 steps = some ppmp_node_rmppmpppmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmpppmEndSigns1_checked (replaySigns_compose ppmp_node_rmppmpppmEndSigns2_checked (ppmp_node_rmppmpppmEndSigns3_checked)))

theorem ppmp_node_rmppmpppmEndSeeds0_checked :
    (listSlice ppmp_node_rmppmpppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSeeds1_checked :
    (listSlice ppmp_node_rmppmpppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSeeds2_checked :
    (listSlice ppmp_node_rmppmpppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSeeds3_checked :
    (listSlice ppmp_node_rmppmpppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSeeds4_checked :
    (listSlice ppmp_node_rmppmpppmEnd.area.seeds (32,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndSeeds_checked : ppmp_node_rmppmpppmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpppmEndSeeds0_checked, ppmp_node_rmppmpppmEndSeeds1_checked, ppmp_node_rmppmpppmEndSeeds2_checked, ppmp_node_rmppmpppmEndSeeds3_checked, ppmp_node_rmppmpppmEndSeeds4_checked]

def ppmp_node_rmppmpppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (429841) 1000000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨37, true, ((mkRat (86681) 500000))⟩,
    ⟨47, true, ((mkRat (16069263563) 20000000000))⟩,
    ⟨48, true, ((mkRat (354787) 1000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨123, true, ((mkRat (178494909603) 1000000000000))⟩,
    ⟨127, true, ((mkRat (183644108353) 500000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (66735213651) 250000000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (59593613973) 500000000000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (26227005123) 40000000000))⟩,
    ⟨23, false, ((mkRat (88754433301) 500000000000))⟩,
    ⟨28, false, ((mkRat (800881) 1000000))⟩,
    ⟨38, false, ((mkRat (233439935983) 250000000000))⟩,
    ⟨78, false, ((mkRat (193611500233) 250000000000))⟩,
    ⟨128, false, ((mkRat (616984001) 781250000))⟩,
    ⟨137, false, ((mkRat (420091) 1000000))⟩,
    ⟨138, false, ((mkRat (813370435357) 1000000000000))⟩,
    ⟨268, false, ((mkRat (1529194609) 3125000000))⟩,
    ⟨478, false, ((mkRat (6287269681) 15625000000))⟩,
    ⟨678, false, ((mkRat (235351157617) 500000000000))⟩,
    ⟨129, false, ((mkRat (30187) 50000))⟩,
    ⟨269, false, ((mkRat (303343) 1000000))⟩,
    ⟨12, true, ((mkRat (97413) 500000))⟩,
    ⟨126, true, ((mkRat (4833) 40000))⟩,
    ⟨26, true, ((mkRat (35001) 200000))⟩,
    ⟨267, true, ((mkRat (14799) 100000))⟩,
    ⟨238, true, ((mkRat (193153) 1000000))⟩,
    ⟨68, true, ((mkRat (13919) 100000))⟩,
    ⟨347, true, ((mkRat (158939) 1000000))⟩,
    ⟨278, true, ((mkRat (106339) 500000))⟩,
    ⟨89, true, ((mkRat (39587) 250000))⟩,
    ⟨789, true, ((mkRat (61319) 500000))⟩,
    ⟨89, true, ((mkRat (173383) 1000000))⟩,
    ⟨247, true, ((mkRat (351863) 1000000))⟩,
    ⟨467, true, ((mkRat (2073) 10000))⟩,
    ⟨68, true, ((mkRat (171613) 1000000))⟩,
    ⟨26, true, ((mkRat (132227) 500000))⟩,
    ⟨269, true, ((mkRat (193717) 1000000))⟩,
    ⟨29, true, ((mkRat (551171) 1000000))⟩,
    ⟨28, true, ((mkRat (408777) 500000))⟩]
theorem ppmp_node_rmppmpppmEndRecords_eq : ppmp_node_rmppmpppmEndRecords = ppmp_node_rmppmpppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmpppmEndArea0_checked :
    ppmp_node_rmppmpppmEnd.area.checkSlice .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 ppmp_node_rmppmpppmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndArea1_checked :
    ppmp_node_rmppmpppmEnd.area.checkSlice .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 ppmp_node_rmppmpppmEndRecords (12,8) = true := by
  decide +kernel

theorem ppmp_node_rmppmpppmEndArea_checked :
    ppmp_node_rmppmpppmEnd.area.check .ppmp ppmp_node_rmppmpppmEndInput ppmp_node_rmppmpppmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmpppmEndRecords [(0, 12), (12, 8)] ppmp_node_rmppmpppmEndRecords_eq (by decide +kernel) ppmp_node_rmppmpppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpppmEndArea0_checked, ppmp_node_rmppmpppmEndArea1_checked]

theorem ppmp_node_rmppmpppmEnd_checked : ppmp_node_rmppmpppmEnd.check .ppmp ppmp_node_rmppmpppmEndInput (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmpppmEndSigns_checked ppmp_node_rmppmpppmEndArea_checked
  rw [← ppmp_node_rmppmpppmEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmpppm : Branch :=
  .area ppmp_node_rmppmpppmEnd

theorem ppmp_node_rmppmpppm_checked : ppmp_node_rmppmpppm.check .ppmp [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))] (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppmpppmEnd.check .ppmp ppmp_node_rmppmpppmEndInput (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
