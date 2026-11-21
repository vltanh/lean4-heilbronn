module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpppmmmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (884674861) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-1232369149) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-1975759347) 20000000000)),
    .box (1, 5, 8) true ((mkRat (24176036173) 500000000000)),
    .box (1, 6, 8) true ((mkRat (12510265503) 500000000000)),
    .box (2, 5, 7) false ((mkRat (42025850897) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (14752887619) 500000000000)),
    .box (4, 5, 7) true ((mkRat (3305495007) 40000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (8780532341) 10000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 4) true .box, ((mkRat (960089) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (960089) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (29750492873) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (3166928243) 3906250000))),
    (.cap (1, 2, 4) true .box, ((mkRat (63114923) 125000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (452777587) 500000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (154112151027) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (74229717991) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (393061) 500000))),
    (.cap (2, 5, 7) false .box, ((mkRat (96277110477) 125000000000))),
    (.cap (2, 5, 8) false .box, ((mkRat (816520949069) 1000000000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (579770942581) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (177494948831) 250000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [32, 24, 9], ⟨areaIndex (0, 2, 9), false, ((mkRat (588089) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [33, 29, 9], ⟨areaIndex (0, 3, 9), false, ((mkRat (11969) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 8, 9⟩), [1, 9, 2, 6, 33], ⟨areaIndex (0, 2, 9), true, ((mkRat (21247) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [12, 13, 11, 14, 37], ⟨areaIndex (1, 2, 4), true, ((mkRat (11873) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 8⟩), [12, 13, 11, 14, 35], ⟨areaIndex (1, 5, 8), true, ((mkRat (28991) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [21, 46, 22, 2, 42], ⟨areaIndex (0, 2, 6), true, ((mkRat (29081) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 5, 8⟩), [19, 11, 20, 47, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (32453) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 5, 7, 8⟩), [17, 20, 15, 23, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (23497) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [18, 3, 26, 1, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (331097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 14, 3, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (66363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 5⟩), [19, 48, 20, 14, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (45591) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [10, 7, 15, 0, 11, 3, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (4347) 31250))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [3, 22, 26, 49, 8, 16, 45], ⟨areaIndex (2, 4, 6), true, ((mkRat (9883) 62500))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 5), [53, 20, 13, 51, 55, 19, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (22039) 100000))⟩⟩,
    ⟨.relation (.six 2 8 3 4 5 9), [57, 24, 30, 51, 26, 20, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (87109) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [2, 26, 24, 3, 9, 52, 43], ⟨areaIndex (0, 2, 9), true, ((mkRat (119831) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 8 9), [2, 58, 24, 4, 9, 15, 44], ⟨areaIndex (3, 5, 8), true, ((mkRat (382077) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 6 8 9), [21, 58, 24, 27, 22, 60, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (65407) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 8 9), [2, 28, 24, 5, 9, 16, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (2634) 15625))⟩⟩,
    ⟨.relation (.six 3 6 2 4 5 8), [50, 62, 54, 16, 19, 27, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (33329) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [16, 56, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (96111) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [21, 22, 61], ⟨areaIndex (2, 8, 9), true, ((mkRat (158407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [32, 65, 9, 59, 3, 64, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (39971) 500000))⟩⟩]⟩, .interval 26 66⟩

def bittt_node_rmpppmmmmpppmmmmmpEndInput : Box := [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))]

def bittt_node_rmpppmmmmpppmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmpppmmmmpppmmmmmpEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmmmmpEndFacts1 : List SFact := bittt_node_rmpppmmmmpppmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmpEndFacts0
theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmmpEndSignData1 = some bittt_node_rmpppmmmmpppmmmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmpEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmmmmpEndFacts2 : List SFact := bittt_node_rmpppmmmmpppmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmpEndFacts1
theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts1 bittt_node_rmpppmmmmpppmmmmmpEndSignData2 = some bittt_node_rmpppmmmmpppmmmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmpEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmmmmpEndFacts3 : List SFact := bittt_node_rmpppmmmmpppmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmpEndFacts2
theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts2 bittt_node_rmpppmmmmpppmmmmmpEndSignData3 = some bittt_node_rmpppmmmmpppmmmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmpEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmmmmpEndFacts4 : List SFact := bittt_node_rmpppmmmmpppmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmpEndFacts3
theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts3 bittt_node_rmpppmmmmpppmmmmmpEndSignData4 = some bittt_node_rmpppmmmmpppmmmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmpEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmmmmpEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpppmmmmmpEndFacts5 : List SFact := bittt_node_rmpppmmmmpppmmmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmmmmpEndFacts4
theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts4 bittt_node_rmpppmmmmpppmmmmmpEndSignData5 = some bittt_node_rmpppmmmmpppmmmmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts0 bittt_node_rmpppmmmmpppmmmmmpEnd.signs = some bittt_node_rmpppmmmmpppmmmmmpEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmmmmpEndSignData1 ++ (bittt_node_rmpppmmmmpppmmmmmpEndSignData2 ++ (bittt_node_rmpppmmmmpppmmmmmpEndSignData3 ++ (bittt_node_rmpppmmmmpppmmmmmpEndSignData4 ++ (bittt_node_rmpppmmmmpppmmmmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts0 steps = some bittt_node_rmpppmmmmpppmmmmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmmmmpEndSigns4_checked (bittt_node_rmpppmmmmpppmmmmmpEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndSeeds_checked : bittt_node_rmpppmmmmpppmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmpEndSeeds0_checked, bittt_node_rmpppmmmmpppmmmmmpEndSeeds1_checked, bittt_node_rmpppmmmmpppmmmmmpEndSeeds2_checked, bittt_node_rmpppmmmmpppmmmmmpEndSeeds3_checked, bittt_node_rmpppmmmmpppmmmmmpEndSeeds4_checked, bittt_node_rmpppmmmmpppmmmmmpEndSeeds5_checked]

def bittt_node_rmpppmmmmpppmmmmmpEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (8780532341) 10000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨258, true, ((mkRat (347) 500))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨24, false, ((mkRat (960089) 1000000))⟩,
    ⟨28, false, ((mkRat (960089) 1000000))⟩,
    ⟨38, false, ((mkRat (29750492873) 31250000000))⟩,
    ⟨48, false, ((mkRat (3166928243) 3906250000))⟩,
    ⟨124, false, ((mkRat (63114923) 125000000))⟩,
    ⟨128, false, ((mkRat (452777587) 500000000))⟩,
    ⟨158, false, ((mkRat (154112151027) 250000000000))⟩,
    ⟨235, false, ((mkRat (74229717991) 125000000000))⟩,
    ⟨248, false, ((mkRat (393061) 500000))⟩,
    ⟨257, false, ((mkRat (96277110477) 125000000000))⟩,
    ⟨258, false, ((mkRat (816520949069) 1000000000000))⟩,
    ⟨289, false, ((mkRat (579770942581) 1000000000000))⟩,
    ⟨348, false, ((mkRat (177494948831) 250000000000))⟩,
    ⟨29, false, ((mkRat (588089) 1000000))⟩,
    ⟨39, false, ((mkRat (11969) 15625))⟩,
    ⟨29, true, ((mkRat (21247) 100000))⟩,
    ⟨124, true, ((mkRat (11873) 100000))⟩,
    ⟨158, true, ((mkRat (28991) 200000))⟩,
    ⟨26, true, ((mkRat (29081) 200000))⟩,
    ⟨245, true, ((mkRat (32453) 200000))⟩,
    ⟨238, true, ((mkRat (23497) 200000))⟩,
    ⟨234, true, ((mkRat (331097) 1000000))⟩,
    ⟨134, true, ((mkRat (66363) 500000))⟩,
    ⟨458, true, ((mkRat (45591) 250000))⟩,
    ⟨135, true, ((mkRat (4347) 31250))⟩,
    ⟨246, true, ((mkRat (9883) 62500))⟩,
    ⟨345, true, ((mkRat (22039) 100000))⟩,
    ⟨359, true, ((mkRat (87109) 500000))⟩,
    ⟨29, true, ((mkRat (119831) 250000))⟩,
    ⟨358, true, ((mkRat (382077) 1000000))⟩,
    ⟨689, true, ((mkRat (65407) 500000))⟩,
    ⟨368, true, ((mkRat (2634) 15625))⟩,
    ⟨346, true, ((mkRat (33329) 250000))⟩,
    ⟨234, true, ((mkRat (96111) 250000))⟩,
    ⟨289, true, ((mkRat (158407) 500000))⟩,
    ⟨349, false, ((mkRat (39971) 500000))⟩]
theorem bittt_node_rmpppmmmmpppmmmmmpEndRecords_eq : bittt_node_rmpppmmmmpppmmmmmpEndRecords = bittt_node_rmpppmmmmpppmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmmmmpEndArea0_checked :
    bittt_node_rmpppmmmmpppmmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 bittt_node_rmpppmmmmpppmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndArea1_checked :
    bittt_node_rmpppmmmmpppmmmmmpEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 bittt_node_rmpppmmmmpppmmmmmpEndRecords (12,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmmmmpEndArea_checked :
    bittt_node_rmpppmmmmpppmmmmmpEnd.area.check .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput bittt_node_rmpppmmmmpppmmmmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmmmmpEndRecords [(0, 12), (12, 11)] bittt_node_rmpppmmmmpppmmmmmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmmmmpEndArea0_checked, bittt_node_rmpppmmmmpppmmmmmpEndArea1_checked]

theorem bittt_node_rmpppmmmmpppmmmmmpEnd_checked : bittt_node_rmpppmmmmpppmmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmpppmmmmmpEndSigns_checked bittt_node_rmpppmmmmpppmmmmmpEndArea_checked
  rw [← bittt_node_rmpppmmmmpppmmmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpppmmmmmp : Branch :=
  .area bittt_node_rmpppmmmmpppmmmmmpEnd

theorem bittt_node_rmpppmmmmpppmmmmmp_checked : bittt_node_rmpppmmmmpppmmmmmp.check .bittt [((mkRat (347) 500), (mkRat (487437) 500000)), ((mkRat (4988) 15625), (mkRat (960089) 1000000)), ((mkRat (48429) 500000), (mkRat (100211) 250000)), ((mkRat (23847) 250000), (mkRat (12169) 40000)), ((mkRat (60363) 500000), (mkRat (530633) 1000000)), ((mkRat (290689) 1000000), (mkRat (755423) 1000000)), ((mkRat (312561) 1000000), (mkRat (857403) 1000000)), ((mkRat (61637) 500000), (mkRat (155579) 250000)), ((mkRat (203967) 250000), 1), ((mkRat (405277) 1000000), (mkRat (881701) 1000000)), ((mkRat (30963) 62500), (mkRat (88151) 100000)), ((mkRat (23187) 31250), 1), ((mkRat (355333) 1000000), (mkRat (88151) 100000)), ((mkRat (317961) 1000000), (mkRat (421637) 500000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  change bittt_node_rmpppmmmmpppmmmmmpEnd.check .bittt bittt_node_rmpppmmmmpppmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rmpppmmmmpppmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
