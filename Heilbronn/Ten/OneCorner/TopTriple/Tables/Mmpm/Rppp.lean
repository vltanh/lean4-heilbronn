module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 8), [], 7, ((2, 7, 8), true)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(0, 3, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (78889992371) 125000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 7, 8, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 4, 8) false, ((mkRat (2616218543) 6250000000))),
    (.floor (0, 4, 9) false, ((mkRat (15819592657) 100000000000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (57994315693) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000)))], #[⟨.relation (.fan (0, 4, 7) 8), [7, 2, 4], ⟨areaIndex (0, 4, 7), true, ((mkRat (395297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 8), [11, 2, 4], ⟨areaIndex (4, 7, 8), false, ((mkRat (399771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 8), [11, 7, 4], ⟨areaIndex (0, 4, 8), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [15, 8, 9], ⟨areaIndex (7, 8, 9), false, ((mkRat (213771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [0, 4, 1, 2, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (196763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [16, 12, 3, 4, 14], ⟨areaIndex (0, 8, 9), false, ((mkRat (75409) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [5, 18, 6, 0, 10], ⟨areaIndex (3, 4, 8), true, ((mkRat (145131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [20, 14, 7, 0, 16], ⟨areaIndex (3, 4, 7), true, ((mkRat (175799) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [20, 14, 7, 0, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (234873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [13, 16, 7, 0, 14], ⟨areaIndex (3, 4, 8), false, ((mkRat (27029) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [21, 4, 7, 1, 11], ⟨areaIndex (3, 7, 8), true, ((mkRat (269559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [6, 22, 9, 18, 23], ⟨areaIndex (0, 8, 9), true, ((mkRat (371287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [23, 19, 9, 18, 22], ⟨areaIndex (3, 8, 9), false, ((mkRat (95651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [23, 19, 9, 18, 6], ⟨areaIndex (0, 4, 8), false, ((mkRat (483133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [23, 19, 6, 22, 9], ⟨areaIndex (0, 3, 8), false, ((mkRat (406913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [24, 25, 28, 17, 26], ⟨areaIndex (0, 7, 8), true, ((mkRat (13693) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [7, 25, 9, 29, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (10883) 20000))⟩⟩]⟩, .interval 30 27⟩

def mmpm_node_rpppEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpppEndFacts0 : List SFact := (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))

def mmpm_node_rpppEndSignData1 : List SignStep := (mmpm_node_rpppEnd.signs.drop 0).take 8
def mmpm_node_rpppEndFacts1 : List SFact := mmpm_node_rpppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpppEndFacts0
theorem mmpm_node_rpppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts0 mmpm_node_rpppEndSignData1 = some mmpm_node_rpppEndFacts1 := by
  decide +kernel

def mmpm_node_rpppEndSignData2 : List SignStep := (mmpm_node_rpppEnd.signs.drop 8).take 8
def mmpm_node_rpppEndFacts2 : List SFact := mmpm_node_rpppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpppEndFacts1
theorem mmpm_node_rpppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts1 mmpm_node_rpppEndSignData2 = some mmpm_node_rpppEndFacts2 := by
  decide +kernel

def mmpm_node_rpppEndSignData3 : List SignStep := (mmpm_node_rpppEnd.signs.drop 16).take 8
def mmpm_node_rpppEndFacts3 : List SFact := mmpm_node_rpppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpppEndFacts2
theorem mmpm_node_rpppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts2 mmpm_node_rpppEndSignData3 = some mmpm_node_rpppEndFacts3 := by
  decide +kernel

def mmpm_node_rpppEndSignData4 : List SignStep := (mmpm_node_rpppEnd.signs.drop 24).take 6
def mmpm_node_rpppEndFacts4 : List SFact := mmpm_node_rpppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpppEndFacts3
theorem mmpm_node_rpppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts3 mmpm_node_rpppEndSignData4 = some mmpm_node_rpppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts0 mmpm_node_rpppEnd.signs = some mmpm_node_rpppEndFacts4 := by
  let chunks := mmpm_node_rpppEndSignData1 ++ (mmpm_node_rpppEndSignData2 ++ (mmpm_node_rpppEndSignData3 ++ (mmpm_node_rpppEndSignData4)))
  have hSteps : chunks = mmpm_node_rpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts0 steps = some mmpm_node_rpppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpppEndSigns1_checked (replaySigns_compose mmpm_node_rpppEndSigns2_checked (replaySigns_compose mmpm_node_rpppEndSigns3_checked (mmpm_node_rpppEndSigns4_checked))))

theorem mmpm_node_rpppEndSeeds0_checked :
    (listSlice mmpm_node_rpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpppEndSeeds1_checked :
    (listSlice mmpm_node_rpppEnd.area.seeds (8,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpppEndSeeds_checked : mmpm_node_rpppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpppEndSeeds0_checked, mmpm_node_rpppEndSeeds1_checked]

def mmpm_node_rpppEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨48, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨49, true, ((mkRat (15819592657) 100000000000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨79, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨47, true, ((mkRat (395297) 500000))⟩,
    ⟨478, false, ((mkRat (399771) 1000000))⟩,
    ⟨48, false, ((mkRat (269683) 500000))⟩,
    ⟨789, false, ((mkRat (213771) 1000000))⟩,
    ⟨38, true, ((mkRat (196763) 500000))⟩,
    ⟨89, false, ((mkRat (75409) 200000))⟩,
    ⟨348, true, ((mkRat (145131) 1000000))⟩,
    ⟨347, true, ((mkRat (175799) 250000))⟩,
    ⟨48, true, ((mkRat (234873) 500000))⟩,
    ⟨348, false, ((mkRat (27029) 125000))⟩,
    ⟨378, true, ((mkRat (269559) 1000000))⟩,
    ⟨89, true, ((mkRat (371287) 1000000))⟩,
    ⟨389, false, ((mkRat (95651) 1000000))⟩,
    ⟨48, false, ((mkRat (483133) 1000000))⟩,
    ⟨38, false, ((mkRat (406913) 1000000))⟩,
    ⟨78, true, ((mkRat (13693) 100000))⟩,
    ⟨48, true, ((mkRat (10883) 20000))⟩]
theorem mmpm_node_rpppEndRecords_eq : mmpm_node_rpppEndRecords = mmpm_node_rpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpppEndArea0_checked :
    mmpm_node_rpppEnd.area.checkSlice .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 mmpm_node_rpppEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpppEndArea1_checked :
    mmpm_node_rpppEnd.area.checkSlice .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 mmpm_node_rpppEndRecords (12,5) = true := by
  decide +kernel

theorem mmpm_node_rpppEndArea_checked :
    mmpm_node_rpppEnd.area.check .mmpm mmpm_node_rpppEndInput mmpm_node_rpppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpppEndRecords [(0, 12), (12, 5)] mmpm_node_rpppEndRecords_eq (by decide +kernel) mmpm_node_rpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpppEndArea0_checked, mmpm_node_rpppEndArea1_checked]

theorem mmpm_node_rpppEnd_checked : mmpm_node_rpppEnd.check .mmpm mmpm_node_rpppEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpppEndSigns_checked mmpm_node_rpppEndArea_checked
  rw [← mmpm_node_rpppEndRecords_eq]
  decide +kernel

def mmpm_node_rppp : Branch :=
  .area mmpm_node_rpppEnd

theorem mmpm_node_rppp_checked : mmpm_node_rppp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))) = true := by
  change mmpm_node_rpppEnd.check .mmpm mmpm_node_rpppEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))) = true
  rw [mmpm_node_rpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
