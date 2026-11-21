module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmmEnd : AreaLeaf :=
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
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(0, 4, 9), [6], 8, ((0, 8, 9), true)⟩ false ((mkRat (78889992371) 125000000000)),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 8) true, ((mkRat (15819592657) 100000000000))),
    (.floor (0, 3, 9) true, ((mkRat (2616218543) 6250000000))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (57994315693) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [8, 2, 4], ⟨areaIndex (0, 3, 7), true, ((mkRat (395297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [11, 8, 4], ⟨areaIndex (0, 3, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [0, 4, 2, 3, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (196763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [16, 13, 1, 4, 15], ⟨areaIndex (0, 8, 9), false, ((mkRat (75409) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [5, 15, 7, 0, 14], ⟨areaIndex (0, 3, 8), true, ((mkRat (8011) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [6, 15, 8, 0, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (418701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [14, 16, 8, 0, 15], ⟨areaIndex (3, 4, 9), false, ((mkRat (27029) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [14, 16, 6, 15, 0], ⟨areaIndex (3, 7, 9), false, ((mkRat (47719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [6, 19, 9, 0, 16], ⟨areaIndex (3, 4, 8), true, ((mkRat (9901) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [7, 20, 9, 15, 22], ⟨areaIndex (0, 3, 8), true, ((mkRat (1473) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [23, 17, 10, 0, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (96023) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [21, 12, 10, 0, 17], ⟨areaIndex (3, 4, 8), false, ((mkRat (15521) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [9, 25, 10, 24, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (13107) 50000))⟩⟩]⟩, .interval 27 26⟩

def mmpm_node_rmmmmmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmmEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmmmmEndSignData1 : List SignStep := (mmpm_node_rmmmmmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmmEndFacts1 : List SFact := mmpm_node_rmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmmEndFacts0
theorem mmpm_node_rmmmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts0 mmpm_node_rmmmmmEndSignData1 = some mmpm_node_rmmmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmmEndSignData2 : List SignStep := (mmpm_node_rmmmmmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmmEndFacts2 : List SFact := mmpm_node_rmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmmEndFacts1
theorem mmpm_node_rmmmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts1 mmpm_node_rmmmmmEndSignData2 = some mmpm_node_rmmmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmmEndSignData3 : List SignStep := (mmpm_node_rmmmmmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmmEndFacts3 : List SFact := mmpm_node_rmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmmEndFacts2
theorem mmpm_node_rmmmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts2 mmpm_node_rmmmmmEndSignData3 = some mmpm_node_rmmmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmmEndSignData4 : List SignStep := (mmpm_node_rmmmmmEnd.signs.drop 24).take 4
def mmpm_node_rmmmmmEndFacts4 : List SFact := mmpm_node_rmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmmEndFacts3
theorem mmpm_node_rmmmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts3 mmpm_node_rmmmmmEndSignData4 = some mmpm_node_rmmmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts0 mmpm_node_rmmmmmEnd.signs = some mmpm_node_rmmmmmEndFacts4 := by
  let chunks := mmpm_node_rmmmmmEndSignData1 ++ (mmpm_node_rmmmmmEndSignData2 ++ (mmpm_node_rmmmmmEndSignData3 ++ (mmpm_node_rmmmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts0 steps = some mmpm_node_rmmmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmmEndSigns3_checked (mmpm_node_rmmmmmEndSigns4_checked))))

theorem mmpm_node_rmmmmmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmmEnd.area.seeds (8,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmmEndSeeds_checked : mmpm_node_rmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmmEndSeeds0_checked, mmpm_node_rmmmmmEndSeeds1_checked]

def mmpm_node_rmmmmmEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨38, true, ((mkRat (15819592657) 100000000000))⟩,
    ⟨39, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨78, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨37, true, ((mkRat (395297) 500000))⟩,
    ⟨39, false, ((mkRat (269683) 500000))⟩,
    ⟨49, true, ((mkRat (196763) 500000))⟩,
    ⟨89, false, ((mkRat (75409) 200000))⟩,
    ⟨38, true, ((mkRat (8011) 40000))⟩,
    ⟨39, true, ((mkRat (418701) 1000000))⟩,
    ⟨349, false, ((mkRat (27029) 125000))⟩,
    ⟨379, false, ((mkRat (47719) 125000))⟩,
    ⟨348, true, ((mkRat (9901) 50000))⟩,
    ⟨38, true, ((mkRat (1473) 5000))⟩,
    ⟨48, true, ((mkRat (96023) 125000))⟩,
    ⟨348, false, ((mkRat (15521) 62500))⟩,
    ⟨348, true, ((mkRat (13107) 50000))⟩]
theorem mmpm_node_rmmmmmEndRecords_eq : mmpm_node_rmmmmmEndRecords = mmpm_node_rmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmmEndArea0_checked :
    mmpm_node_rmmmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 mmpm_node_rmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmmEndArea1_checked :
    mmpm_node_rmmmmmEnd.area.checkSlice .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 mmpm_node_rmmmmmEndRecords (12,1) = true := by
  decide +kernel

theorem mmpm_node_rmmmmmEndArea_checked :
    mmpm_node_rmmmmmEnd.area.check .mmpm mmpm_node_rmmmmmEndInput mmpm_node_rmmmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmmEndRecords [(0, 12), (12, 1)] mmpm_node_rmmmmmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmmEndArea0_checked, mmpm_node_rmmmmmEndArea1_checked]

theorem mmpm_node_rmmmmmEnd_checked : mmpm_node_rmmmmmEnd.check .mmpm mmpm_node_rmmmmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmmEndSigns_checked mmpm_node_rmmmmmEndArea_checked
  rw [← mmpm_node_rmmmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmm : Branch :=
  .area mmpm_node_rmmmmmEnd

theorem mmpm_node_rmmmmm_checked : mmpm_node_rmmmmm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  change mmpm_node_rmmmmmEnd.check .mmpm mmpm_node_rmmmmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true
  rw [mmpm_node_rmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
