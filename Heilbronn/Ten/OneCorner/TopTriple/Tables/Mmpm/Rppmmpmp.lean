module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmpmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmpmpEnd : AreaLeaf :=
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
    .support ⟨(6, 7, 9), [], 2, ((2, 6, 9), true)⟩ 0 2 true,
    .capacity ⟨(2, 3, 7), [6], 8, ((2, 7, 8), true)⟩ true ((mkRat (56012462433) 125000000000)),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), true),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), true)],
    ⟨[(.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (963620922711) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (41340167091) 100000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (31106072771) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (244928138911) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (138870066549) 250000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (82807330271) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (85647060469) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (579936435179) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (19164013371) 62500000000)))], #[⟨.relation (.fan (2, 3, 8) 6), [16, 4, 6], ⟨areaIndex (3, 6, 8), false, ((mkRat (193) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [5, 1, 7, 0, 12], ⟨areaIndex (2, 3, 4), true, ((mkRat (249783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [5, 1, 7, 0, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (478499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 8⟩), [4, 19, 17, 10, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (96181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [17, 11, 7, 20, 19], ⟨areaIndex (3, 4, 6), false, ((mkRat (228283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [8, 19, 9, 1, 13], ⟨areaIndex (3, 4, 8), true, ((mkRat (80981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 6⟩), [18, 3, 4, 2, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (371933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [5, 2, 22, 23, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (151377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 6, 8⟩), [5, 3, 4, 24, 14], ⟨areaIndex (3, 6, 8), true, ((mkRat (126339) 1000000))⟩⟩]⟩, .interval 25 17⟩

def mmpm_node_rppmmpmpEndInput : Box := [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))]

def mmpm_node_rppmmpmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))

def mmpm_node_rppmmpmpEndSignData1 : List SignStep := (mmpm_node_rppmmpmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmpmpEndFacts1 : List SFact := mmpm_node_rppmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmpEndFacts0
theorem mmpm_node_rppmmpmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts0 mmpm_node_rppmmpmpEndSignData1 = some mmpm_node_rppmmpmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmpmpEndSignData2 : List SignStep := (mmpm_node_rppmmpmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmpmpEndFacts2 : List SFact := mmpm_node_rppmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmpEndFacts1
theorem mmpm_node_rppmmpmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts1 mmpm_node_rppmmpmpEndSignData2 = some mmpm_node_rppmmpmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmpmpEndSignData3 : List SignStep := (mmpm_node_rppmmpmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmpmpEndFacts3 : List SFact := mmpm_node_rppmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmpEndFacts2
theorem mmpm_node_rppmmpmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts2 mmpm_node_rppmmpmpEndSignData3 = some mmpm_node_rppmmpmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmpmpEndSignData4 : List SignStep := (mmpm_node_rppmmpmpEnd.signs.drop 24).take 8
def mmpm_node_rppmmpmpEndFacts4 : List SFact := mmpm_node_rppmmpmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmpmpEndFacts3
theorem mmpm_node_rppmmpmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts3 mmpm_node_rppmmpmpEndSignData4 = some mmpm_node_rppmmpmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmpmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts0 mmpm_node_rppmmpmpEnd.signs = some mmpm_node_rppmmpmpEndFacts4 := by
  let chunks := mmpm_node_rppmmpmpEndSignData1 ++ (mmpm_node_rppmmpmpEndSignData2 ++ (mmpm_node_rppmmpmpEndSignData3 ++ (mmpm_node_rppmmpmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts0 steps = some mmpm_node_rppmmpmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmpmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmpmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmpmpEndSigns3_checked (mmpm_node_rppmmpmpEndSigns4_checked))))

theorem mmpm_node_rppmmpmpEndSeeds0_checked :
    (listSlice mmpm_node_rppmmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmpEndSeeds1_checked :
    (listSlice mmpm_node_rppmmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmpEndSeeds2_checked :
    (listSlice mmpm_node_rppmmpmpEnd.area.seeds (16,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmpEndSeeds_checked : mmpm_node_rppmmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmpEndSeeds0_checked, mmpm_node_rppmmpmpEndSeeds1_checked, mmpm_node_rppmmpmpEndSeeds2_checked]

def mmpm_node_rppmmpmpEndRecords : Array Endpoint := #[⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (963620922711) 1000000000000))⟩,
    ⟨134, true, ((mkRat (41340167091) 100000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (31106072771) 250000000000))⟩,
    ⟨34, false, ((mkRat (244928138911) 250000000000))⟩,
    ⟨38, false, ((mkRat (138870066549) 250000000000))⟩,
    ⟨39, false, ((mkRat (82807330271) 100000000000))⟩,
    ⟨123, false, ((mkRat (85647060469) 200000000000))⟩,
    ⟨234, false, ((mkRat (579936435179) 1000000000000))⟩,
    ⟨238, false, ((mkRat (19164013371) 62500000000))⟩,
    ⟨368, false, ((mkRat (193) 1600))⟩,
    ⟨234, true, ((mkRat (249783) 500000))⟩,
    ⟨38, true, ((mkRat (478499) 1000000))⟩,
    ⟨36, true, ((mkRat (96181) 1000000))⟩,
    ⟨346, false, ((mkRat (228283) 1000000))⟩,
    ⟨348, true, ((mkRat (80981) 500000))⟩,
    ⟨123, true, ((mkRat (371933) 1000000))⟩,
    ⟨138, true, ((mkRat (151377) 500000))⟩,
    ⟨368, true, ((mkRat (126339) 1000000))⟩]
theorem mmpm_node_rppmmpmpEndRecords_eq : mmpm_node_rppmmpmpEndRecords = mmpm_node_rppmmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmpmpEndArea0_checked :
    mmpm_node_rppmmpmpEnd.area.checkSlice .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 mmpm_node_rppmmpmpEndRecords (0,9) = true := by
  decide +kernel

theorem mmpm_node_rppmmpmpEndArea_checked :
    mmpm_node_rppmmpmpEnd.area.check .mmpm mmpm_node_rppmmpmpEndInput mmpm_node_rppmmpmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmpmpEndRecords [(0, 9)] mmpm_node_rppmmpmpEndRecords_eq (by decide +kernel) mmpm_node_rppmmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmpmpEndArea0_checked]

theorem mmpm_node_rppmmpmpEnd_checked : mmpm_node_rppmmpmpEnd.check .mmpm mmpm_node_rppmmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmpmpEndSigns_checked mmpm_node_rppmmpmpEndArea_checked
  rw [← mmpm_node_rppmmpmpEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmpmp : Branch :=
  .area mmpm_node_rppmmpmpEnd

theorem mmpm_node_rppmmpmp_checked : mmpm_node_rppmmpmp.check .mmpm [((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (485497) 1000000), (mkRat (163087) 250000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (71217) 500000), (mkRat (190733) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (146969) 500000), (mkRat (37559) 50000)), ((mkRat (71217) 500000), (mkRat (211831) 500000)), ((mkRat (951701) 1000000), 1), ((mkRat (951701) 1000000), 1), ((mkRat (349403) 500000), (mkRat (445777) 500000)), ((mkRat (455617) 1000000), (mkRat (327507) 500000)), ((mkRat (89137) 200000), (mkRat (327507) 500000)), ((mkRat (786277) 1000000), (mkRat (445777) 500000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rppmmpmpEnd.check .mmpm mmpm_node_rppmmpmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rppmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
