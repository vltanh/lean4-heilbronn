module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmpm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-21637402417) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-16159692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2636931043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (7712386031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2836556043) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-16797792657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-27374462469) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-31316663769) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (1273512347) 15625000000)),
    .box (1, 7, 8) false ((mkRat (-1601950839) 500000000000)),
    .box (2, 4, 8) false ((mkRat (3372635439) 62500000000)),
    .box (2, 6, 7) false ((mkRat (30474751349) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (5828427031) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2636931043) 6250000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (34946707593) 62500000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (157695943359) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (2, 4, 9) false .box, ((mkRat (139071420861) 250000000000)))], #[⟨.relation (.fan (0, 4, 9) 6), [35, 27, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (27799) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 28, 17], ⟨areaIndex (1, 4, 9), false, ((mkRat (89573) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [39, 18, 20], ⟨areaIndex (3, 4, 6), false, ((mkRat (95079) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [41, 20, 23], ⟨areaIndex (4, 6, 9), false, ((mkRat (185143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [6, 12, 8, 9, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (100999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [14, 2, 16, 1, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (181039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [47, 46, 13, 6, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (17009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [21, 2, 16, 4, 34], ⟨areaIndex (1, 2, 4), true, ((mkRat (97939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 16, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 6, 48, 4, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (323229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 6, 48, 4, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (217369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [22, 16, 28, 49, 40], ⟨areaIndex (1, 4, 9), true, ((mkRat (106901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [26, 12, 52, 29, 45], ⟨areaIndex (0, 6, 7), true, ((mkRat (62333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [28, 3, 17, 10, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (179569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [21, 54, 26, 5, 34], ⟨areaIndex (2, 6, 7), true, ((mkRat (204207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [24, 54, 26, 7, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (146367) 500000))⟩⟩,
    ⟨.relation (.six 0 1 2 4 6 7), [20, 3, 26, 0, 56, 2, 40], ⟨areaIndex (0, 1, 6), true, ((mkRat (21979) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [14, 11, 25, 2, 17, 6, 34], ⟨areaIndex (1, 3, 9), true, ((mkRat (741) 2500))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [16, 12, 28, 58, 17, 52, 43], ⟨areaIndex (0, 6, 7), true, ((mkRat (39341) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [49, 60, 20, 3, 15, 5, 34], ⟨areaIndex (1, 2, 6), true, ((mkRat (106671) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [50, 60, 15, 7, 13, 10, 44], ⟨areaIndex (0, 1, 7), true, ((mkRat (381691) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 9), [20, 59, 23, 50, 22, 13, 36], ⟨areaIndex (4, 6, 9), true, ((mkRat (17137) 125000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 7), [24, 61, 21, 13, 19, 15, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (222591) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [64, 4, 60, 49, 62, 20, 40], ⟨areaIndex (0, 1, 6), true, ((mkRat (43751) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [57, 4, 60, 51, 7, 20, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (51313) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [29, 4, 55, 20, 12, 21, 41], ⟨areaIndex (0, 6, 7), true, ((mkRat (107169) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [1, 28, 6, 17, 2, 25, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [50, 33, 31], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [63, 52, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (89493) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [28, 70, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (770461) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [28, 53, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (292901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [69, 13, 66, 65, 71, 72, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (429771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 4, false⟩, [34, 73, 67, 52, 4, 40], ⟨areaIndex (2, 4, 6), false, ((mkRat (70861) 1000000))⟩⟩]⟩, .interval 20 74⟩

def mmpm_node_rmmmmpmpmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpmpmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpmpmEndSignData1 : List SignStep := (mmpm_node_rmmmmpmpmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpmpmEndFacts1 : List SFact := mmpm_node_rmmmmpmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmpmEndFacts0
theorem mmpm_node_rmmmmpmpmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts0 mmpm_node_rmmmmpmpmEndSignData1 = some mmpm_node_rmmmmpmpmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpmpmEndSignData2 : List SignStep := (mmpm_node_rmmmmpmpmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpmpmEndFacts2 : List SFact := mmpm_node_rmmmmpmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmpmEndFacts1
theorem mmpm_node_rmmmmpmpmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts1 mmpm_node_rmmmmpmpmEndSignData2 = some mmpm_node_rmmmmpmpmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpmpmEndSignData3 : List SignStep := (mmpm_node_rmmmmpmpmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpmpmEndFacts3 : List SFact := mmpm_node_rmmmmpmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmpmEndFacts2
theorem mmpm_node_rmmmmpmpmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts2 mmpm_node_rmmmmpmpmEndSignData3 = some mmpm_node_rmmmmpmpmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpmpmEndSignData4 : List SignStep := (mmpm_node_rmmmmpmpmEnd.signs.drop 24).take 6
def mmpm_node_rmmmmpmpmEndFacts4 : List SFact := mmpm_node_rmmmmpmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpmpmEndFacts3
theorem mmpm_node_rmmmmpmpmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts3 mmpm_node_rmmmmpmpmEndSignData4 = some mmpm_node_rmmmmpmpmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts0 mmpm_node_rmmmmpmpmEnd.signs = some mmpm_node_rmmmmpmpmEndFacts4 := by
  let chunks := mmpm_node_rmmmmpmpmEndSignData1 ++ (mmpm_node_rmmmmpmpmEndSignData2 ++ (mmpm_node_rmmmmpmpmEndSignData3 ++ (mmpm_node_rmmmmpmpmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts0 steps = some mmpm_node_rmmmmpmpmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpmpmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpmpmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpmpmEndSigns3_checked (mmpm_node_rmmmmpmpmEndSigns4_checked))))

theorem mmpm_node_rmmmmpmpmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds3_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds4_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds5_checked :
    (listSlice mmpm_node_rmmmmpmpmEnd.area.seeds (40,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndSeeds_checked : mmpm_node_rmmmmpmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmpmEndSeeds0_checked, mmpm_node_rmmmmpmpmEndSeeds1_checked, mmpm_node_rmmmmpmpmEndSeeds2_checked, mmpm_node_rmmmmpmpmEndSeeds3_checked, mmpm_node_rmmmmpmpmEndSeeds4_checked, mmpm_node_rmmmmpmpmEndSeeds5_checked]

def mmpm_node_rmmmmpmpmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2636931043) 6250000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨49, false, ((mkRat (157695943359) 250000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨249, false, ((mkRat (139071420861) 250000000000))⟩,
    ⟨46, false, ((mkRat (27799) 62500))⟩,
    ⟨149, false, ((mkRat (89573) 250000))⟩,
    ⟨346, false, ((mkRat (95079) 200000))⟩,
    ⟨469, false, ((mkRat (185143) 500000))⟩,
    ⟨36, true, ((mkRat (100999) 500000))⟩,
    ⟨134, true, ((mkRat (181039) 1000000))⟩,
    ⟨346, true, ((mkRat (17009) 125000))⟩,
    ⟨124, true, ((mkRat (97939) 500000))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨234, true, ((mkRat (323229) 1000000))⟩,
    ⟨46, true, ((mkRat (217369) 1000000))⟩,
    ⟨149, true, ((mkRat (106901) 1000000))⟩,
    ⟨67, true, ((mkRat (62333) 500000))⟩,
    ⟨79, true, ((mkRat (179569) 1000000))⟩,
    ⟨267, true, ((mkRat (204207) 1000000))⟩,
    ⟨367, true, ((mkRat (146367) 500000))⟩,
    ⟨16, true, ((mkRat (21979) 200000))⟩,
    ⟨139, true, ((mkRat (741) 2500))⟩,
    ⟨67, true, ((mkRat (39341) 250000))⟩,
    ⟨126, true, ((mkRat (106671) 1000000))⟩,
    ⟨17, true, ((mkRat (381691) 1000000))⟩,
    ⟨469, true, ((mkRat (17137) 125000))⟩,
    ⟨167, true, ((mkRat (222591) 1000000))⟩,
    ⟨16, true, ((mkRat (43751) 250000))⟩,
    ⟨36, true, ((mkRat (51313) 200000))⟩,
    ⟨67, true, ((mkRat (107169) 500000))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨49, true, ((mkRat (89493) 200000))⟩,
    ⟨47, true, ((mkRat (770461) 1000000))⟩,
    ⟨147, true, ((mkRat (292901) 1000000))⟩,
    ⟨467, true, ((mkRat (429771) 1000000))⟩,
    ⟨246, false, ((mkRat (70861) 1000000))⟩]
theorem mmpm_node_rmmmmpmpmEndRecords_eq : mmpm_node_rmmmmpmpmEndRecords = mmpm_node_rmmmmpmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpmpmEndArea0_checked :
    mmpm_node_rmmmmpmpmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 mmpm_node_rmmmmpmpmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndArea1_checked :
    mmpm_node_rmmmmpmpmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 mmpm_node_rmmmmpmpmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndArea2_checked :
    mmpm_node_rmmmmpmpmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 mmpm_node_rmmmmpmpmEndRecords (24,9) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpmpmEndArea_checked :
    mmpm_node_rmmmmpmpmEnd.area.check .mmpm mmpm_node_rmmmmpmpmEndInput mmpm_node_rmmmmpmpmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpmpmEndRecords [(0, 12), (12, 12), (24, 9)] mmpm_node_rmmmmpmpmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmpmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpmpmEndArea0_checked, mmpm_node_rmmmmpmpmEndArea1_checked, mmpm_node_rmmmmpmpmEndArea2_checked]

theorem mmpm_node_rmmmmpmpmEnd_checked : mmpm_node_rmmmmpmpmEnd.check .mmpm mmpm_node_rmmmmpmpmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmpmpmEndSigns_checked mmpm_node_rmmmmpmpmEndArea_checked
  rw [← mmpm_node_rmmmmpmpmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmpmpm : Branch :=
  .area mmpm_node_rmmmmpmpmEnd

theorem mmpm_node_rmmmmpmpm_checked : mmpm_node_rmmmmpmpm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmmmpmpmEnd.check .mmpm mmpm_node_rmmmmpmpmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true
  rw [mmpm_node_rmmmmpmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
