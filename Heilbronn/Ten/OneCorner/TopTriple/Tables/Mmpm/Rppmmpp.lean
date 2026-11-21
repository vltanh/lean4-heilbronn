module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmpp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmppEnd : AreaLeaf :=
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
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .capacity ⟨(0, 2, 7), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (163087) 250000)),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (235707337009) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (485497) 1000000))),
    (.floor (0, 1, 7) false, ((mkRat (462047980397) 1000000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (963620922711) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (95121) 125000))),
    (.floor (0, 4, 8) false, ((mkRat (286936607369) 500000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (56385841643) 500000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (31106072771) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (163087) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (163087) 250000))),
    (.cap (0, 3, 8) true .box, ((mkRat (138870066549) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (85647060469) 200000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (85647060469) 200000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (56012462433) 125000000000)))], #[⟨.relation (.fan (0, 2, 4) 6), [16, 12, 3], ⟨areaIndex (0, 4, 6), false, ((mkRat (116587) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 12, 9], ⟨areaIndex (1, 4, 6), false, ((mkRat (60559) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [11, 13, 14], ⟨areaIndex (2, 3, 7), true, ((mkRat (298771) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [21, 13, 14], ⟨areaIndex (2, 3, 8), false, ((mkRat (2621) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 8, 5, 7, 18], ⟨areaIndex (0, 4, 6), true, ((mkRat (257411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [18, 22, 4, 8, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (295241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [9, 1, 10, 0, 19], ⟨areaIndex (0, 1, 6), true, ((mkRat (9789) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [12, 28, 9, 26, 23], ⟨areaIndex (0, 2, 6), true, ((mkRat (158957) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [12, 1, 9, 4, 23, 15, 27], ⟨areaIndex (1, 2, 4), true, ((mkRat (354381) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [12, 1, 9, 4, 23, 15, 20], ⟨areaIndex (0, 3, 6), true, ((mkRat (244323) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [24, 8, 14, 29, 13, 31, 25], ⟨areaIndex (0, 6, 7), true, ((mkRat (124553) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [23, 17, 12, 2, 9, 6, 32], ⟨areaIndex (1, 2, 4), false, ((mkRat (177763) 1000000))⟩⟩]⟩, .interval 30 33⟩

def mmpm_node_rppmmppEndInput : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]

def mmpm_node_rppmmppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))

def mmpm_node_rppmmppEndSignData1 : List SignStep := (mmpm_node_rppmmppEnd.signs.drop 0).take 8
def mmpm_node_rppmmppEndFacts1 : List SFact := mmpm_node_rppmmppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmppEndFacts0
theorem mmpm_node_rppmmppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts0 mmpm_node_rppmmppEndSignData1 = some mmpm_node_rppmmppEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmppEndSignData2 : List SignStep := (mmpm_node_rppmmppEnd.signs.drop 8).take 8
def mmpm_node_rppmmppEndFacts2 : List SFact := mmpm_node_rppmmppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmppEndFacts1
theorem mmpm_node_rppmmppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts1 mmpm_node_rppmmppEndSignData2 = some mmpm_node_rppmmppEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmppEndSignData3 : List SignStep := (mmpm_node_rppmmppEnd.signs.drop 16).take 8
def mmpm_node_rppmmppEndFacts3 : List SFact := mmpm_node_rppmmppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmppEndFacts2
theorem mmpm_node_rppmmppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts2 mmpm_node_rppmmppEndSignData3 = some mmpm_node_rppmmppEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmppEndSignData4 : List SignStep := (mmpm_node_rppmmppEnd.signs.drop 24).take 8
def mmpm_node_rppmmppEndFacts4 : List SFact := mmpm_node_rppmmppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmppEndFacts3
theorem mmpm_node_rppmmppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts3 mmpm_node_rppmmppEndSignData4 = some mmpm_node_rppmmppEndFacts4 := by
  decide +kernel

def mmpm_node_rppmmppEndSignData5 : List SignStep := (mmpm_node_rppmmppEnd.signs.drop 32).take 1
def mmpm_node_rppmmppEndFacts5 : List SFact := mmpm_node_rppmmppEndSignData5.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmppEndFacts4
theorem mmpm_node_rppmmppEndSigns5_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts4 mmpm_node_rppmmppEndSignData5 = some mmpm_node_rppmmppEndFacts5 := by
  decide +kernel

theorem mmpm_node_rppmmppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts0 mmpm_node_rppmmppEnd.signs = some mmpm_node_rppmmppEndFacts5 := by
  let chunks := mmpm_node_rppmmppEndSignData1 ++ (mmpm_node_rppmmppEndSignData2 ++ (mmpm_node_rppmmppEndSignData3 ++ (mmpm_node_rppmmppEndSignData4 ++ (mmpm_node_rppmmppEndSignData5))))
  have hSteps : chunks = mmpm_node_rppmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts0 steps = some mmpm_node_rppmmppEndFacts5)
    hSteps (replaySigns_compose mmpm_node_rppmmppEndSigns1_checked (replaySigns_compose mmpm_node_rppmmppEndSigns2_checked (replaySigns_compose mmpm_node_rppmmppEndSigns3_checked (replaySigns_compose mmpm_node_rppmmppEndSigns4_checked (mmpm_node_rppmmppEndSigns5_checked)))))

theorem mmpm_node_rppmmppEndSeeds0_checked :
    (listSlice mmpm_node_rppmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmppEndSeeds1_checked :
    (listSlice mmpm_node_rppmmppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmppEndSeeds2_checked :
    (listSlice mmpm_node_rppmmppEnd.area.seeds (16,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmppEndSeeds_checked : mmpm_node_rppmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmppEndSeeds0_checked, mmpm_node_rppmmppEndSeeds1_checked, mmpm_node_rppmmppEndSeeds2_checked]

def mmpm_node_rppmmppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (235707337009) 1000000000000))⟩,
    ⟨13, true, ((mkRat (485497) 1000000))⟩,
    ⟨17, true, ((mkRat (462047980397) 1000000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (963620922711) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (95121) 125000))⟩,
    ⟨48, true, ((mkRat (286936607369) 500000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (56385841643) 500000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (31106072771) 250000000000))⟩,
    ⟨24, false, ((mkRat (163087) 250000))⟩,
    ⟨27, false, ((mkRat (163087) 250000))⟩,
    ⟨38, false, ((mkRat (138870066549) 250000000000))⟩,
    ⟨123, false, ((mkRat (85647060469) 200000000000))⟩,
    ⟨124, false, ((mkRat (85647060469) 200000000000))⟩,
    ⟨237, false, ((mkRat (56012462433) 125000000000))⟩,
    ⟨46, false, ((mkRat (116587) 250000))⟩,
    ⟨146, false, ((mkRat (60559) 250000))⟩,
    ⟨237, true, ((mkRat (298771) 1000000))⟩,
    ⟨238, false, ((mkRat (2621) 10000))⟩,
    ⟨46, true, ((mkRat (257411) 1000000))⟩,
    ⟨36, false, ((mkRat (295241) 1000000))⟩,
    ⟨16, true, ((mkRat (9789) 62500))⟩,
    ⟨26, true, ((mkRat (158957) 1000000))⟩,
    ⟨124, true, ((mkRat (354381) 1000000))⟩,
    ⟨36, true, ((mkRat (244323) 1000000))⟩,
    ⟨67, true, ((mkRat (124553) 500000))⟩,
    ⟨124, false, ((mkRat (177763) 1000000))⟩]
theorem mmpm_node_rppmmppEndRecords_eq : mmpm_node_rppmmppEndRecords = mmpm_node_rppmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmppEndArea0_checked :
    mmpm_node_rppmmppEnd.area.checkSlice .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 mmpm_node_rppmmppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmppEndArea_checked :
    mmpm_node_rppmmppEnd.area.check .mmpm mmpm_node_rppmmppEndInput mmpm_node_rppmmppEndFacts5 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmppEndRecords [(0, 12)] mmpm_node_rppmmppEndRecords_eq (by decide +kernel) mmpm_node_rppmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmppEndArea0_checked]

theorem mmpm_node_rppmmppEnd_checked : mmpm_node_rppmmppEnd.check .mmpm mmpm_node_rppmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmppEndSigns_checked mmpm_node_rppmmppEndArea_checked
  rw [← mmpm_node_rppmmppEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmpp : Branch :=
  .area mmpm_node_rppmmppEnd

theorem mmpm_node_rppmmpp_checked : mmpm_node_rppmmpp.check .mmpm [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true := by
  change mmpm_node_rppmmppEnd.check .mmpm mmpm_node_rppmmppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rppmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
