module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppp of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 8), [], 7, ((2, 7, 8), true)⟩ 3 7 true,
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 2, 8, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 3, 7, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 2, 3, 7, 9⟩ ((2, 8, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (48003155567) 250000000000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (7864269583) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (986153559) 2000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (565280619589) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (5572720417) 10000000000)))], #[⟨.relation (.fan (0, 4, 7) 8), [14, 9, 4], ⟨areaIndex (0, 4, 8), false, ((mkRat (725371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [0, 5, 1, 3, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (426393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [16, 19, 7, 2, 0], ⟨areaIndex (4, 7, 8), false, ((mkRat (103371) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [6, 10, 8, 9, 17], ⟨areaIndex (4, 7, 9), true, ((mkRat (129477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [6, 5, 22, 1, 14], ⟨areaIndex (3, 7, 9), true, ((mkRat (38031) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [23, 4, 1, 11, 15], ⟨areaIndex (3, 7, 8), true, ((mkRat (179249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 3, 4, 8, 9⟩), [6, 11, 24, 22, 18], ⟨areaIndex (4, 7, 8), true, ((mkRat (19683) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [7, 11, 24, 10, 21], ⟨areaIndex (3, 8, 9), true, ((mkRat (25767) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [26, 5, 20, 11, 18], ⟨areaIndex (0, 8, 9), true, ((mkRat (122759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [6, 0, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [6, 0, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [7, 0, 19], ⟨areaIndex (0, 3, 8), true, ((mkRat (2509) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [8, 0, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (31843) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [25, 14, 4], ⟨areaIndex (0, 4, 8), false, ((mkRat (660907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [10, 31, 27], ⟨areaIndex (0, 4, 8), true, ((mkRat (470503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [4, 27, 11], ⟨areaIndex (0, 7, 9), true, ((mkRat (308759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [8, 26, 10], ⟨areaIndex (3, 4, 8), true, ((mkRat (72267) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [24, 26, 11], ⟨areaIndex (3, 7, 9), true, ((mkRat (375317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 8, 3, 4, false⟩, [14, 25, 4, 33, 0, 16], ⟨areaIndex (3, 4, 8), false, ((mkRat (421703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [32, 10, 27, 31, 0, 37], ⟨areaIndex (3, 4, 9), false, ((mkRat (37653) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [32, 10, 27, 31, 30, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (124303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 4, 7, true⟩, [32, 10, 27, 31, 28, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (163529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 8, 3, 4, false⟩, [15, 11, 27, 4, 0, 16, 38], ⟨areaIndex (3, 4, 8), false, ((mkRat (70483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 8, 3, 7, false⟩, [15, 11, 27, 4, 29, 36], ⟨areaIndex (3, 7, 8), true, ((mkRat (104313) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 8, 4, 7, true⟩, [15, 11, 27, 4, 28, 40], ⟨areaIndex (4, 7, 8), true, ((mkRat (168681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, true⟩, [16, 43, 42, 35, 29, 14], ⟨areaIndex (0, 7, 8), false, ((mkRat (7563) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [41, 10, 39, 8, 29, 14, 44], ⟨areaIndex (0, 7, 9), false, ((mkRat (2411) 8000))⟩⟩]⟩, .interval 34 45⟩

def mmmm_node_rppppEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rppppEndFacts0 : List SFact := (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))

def mmmm_node_rppppEndSignData1 : List SignStep := (mmmm_node_rppppEnd.signs.drop 0).take 8
def mmmm_node_rppppEndFacts1 : List SFact := mmmm_node_rppppEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rppppEndFacts0
theorem mmmm_node_rppppEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts0 mmmm_node_rppppEndSignData1 = some mmmm_node_rppppEndFacts1 := by
  decide +kernel

def mmmm_node_rppppEndSignData2 : List SignStep := (mmmm_node_rppppEnd.signs.drop 8).take 8
def mmmm_node_rppppEndFacts2 : List SFact := mmmm_node_rppppEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rppppEndFacts1
theorem mmmm_node_rppppEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts1 mmmm_node_rppppEndSignData2 = some mmmm_node_rppppEndFacts2 := by
  decide +kernel

def mmmm_node_rppppEndSignData3 : List SignStep := (mmmm_node_rppppEnd.signs.drop 16).take 8
def mmmm_node_rppppEndFacts3 : List SFact := mmmm_node_rppppEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rppppEndFacts2
theorem mmmm_node_rppppEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts2 mmmm_node_rppppEndSignData3 = some mmmm_node_rppppEndFacts3 := by
  decide +kernel

def mmmm_node_rppppEndSignData4 : List SignStep := (mmmm_node_rppppEnd.signs.drop 24).take 3
def mmmm_node_rppppEndFacts4 : List SFact := mmmm_node_rppppEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rppppEndFacts3
theorem mmmm_node_rppppEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts3 mmmm_node_rppppEndSignData4 = some mmmm_node_rppppEndFacts4 := by
  decide +kernel

theorem mmmm_node_rppppEndSigns_checked :
    replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts0 mmmm_node_rppppEnd.signs = some mmmm_node_rppppEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts0 (mmmm_node_rppppEndSignData1 ++ (mmmm_node_rppppEndSignData2 ++ (mmmm_node_rppppEndSignData3 ++ (mmmm_node_rppppEndSignData4)))) = some mmmm_node_rppppEndFacts4
  simp only [replaySigns_append, mmmm_node_rppppEndSigns1_checked, mmmm_node_rppppEndSigns2_checked, mmmm_node_rppppEndSigns3_checked, mmmm_node_rppppEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rppppEndSeeds0_checked :
    (listSlice mmmm_node_rppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rppppEndSeeds1_checked :
    (listSlice mmmm_node_rppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rppppEndSeeds2_checked :
    (listSlice mmmm_node_rppppEnd.area.seeds (16,3)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rppppEndSeeds_checked : mmmm_node_rppppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rppppEndSeeds0_checked, mmmm_node_rppppEndSeeds1_checked, mmmm_node_rppppEndSeeds2_checked]

def mmmm_node_rppppEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (48003155567) 250000000000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (7864269583) 10000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨79, false, ((mkRat (986153559) 2000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (565280619589) 1000000000000))⟩,
    ⟨379, false, ((mkRat (5572720417) 10000000000))⟩,
    ⟨48, false, ((mkRat (725371) 1000000))⟩,
    ⟨39, true, ((mkRat (426393) 1000000))⟩,
    ⟨478, false, ((mkRat (103371) 250000))⟩,
    ⟨479, true, ((mkRat (129477) 1000000))⟩,
    ⟨379, true, ((mkRat (38031) 125000))⟩,
    ⟨378, true, ((mkRat (179249) 1000000))⟩,
    ⟨478, true, ((mkRat (19683) 125000))⟩,
    ⟨389, true, ((mkRat (25767) 250000))⟩,
    ⟨89, true, ((mkRat (122759) 1000000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (2509) 5000))⟩,
    ⟨49, true, ((mkRat (31843) 125000))⟩,
    ⟨48, false, ((mkRat (660907) 1000000))⟩,
    ⟨48, true, ((mkRat (470503) 1000000))⟩,
    ⟨79, true, ((mkRat (308759) 1000000))⟩,
    ⟨348, true, ((mkRat (72267) 250000))⟩,
    ⟨379, true, ((mkRat (375317) 1000000))⟩,
    ⟨348, false, ((mkRat (421703) 1000000))⟩,
    ⟨349, false, ((mkRat (37653) 250000))⟩,
    ⟨389, true, ((mkRat (124303) 1000000))⟩,
    ⟨479, true, ((mkRat (163529) 1000000))⟩,
    ⟨348, false, ((mkRat (70483) 200000))⟩,
    ⟨378, true, ((mkRat (104313) 500000))⟩,
    ⟨478, true, ((mkRat (168681) 1000000))⟩,
    ⟨78, false, ((mkRat (7563) 31250))⟩,
    ⟨79, false, ((mkRat (2411) 8000))⟩]
theorem mmmm_node_rppppEndRecords_eq : mmmm_node_rppppEndRecords = mmmm_node_rppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rppppEndArea0_checked :
    mmmm_node_rppppEnd.area.checkSlice .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 mmmm_node_rppppEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rppppEndArea1_checked :
    mmmm_node_rppppEnd.area.checkSlice .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 mmmm_node_rppppEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rppppEndArea2_checked :
    mmmm_node_rppppEnd.area.checkSlice .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 mmmm_node_rppppEndRecords (24,3) = true := by
  decide +kernel

theorem mmmm_node_rppppEndArea_checked :
    mmmm_node_rppppEnd.area.check .mmmm mmmm_node_rppppEndInput mmmm_node_rppppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rppppEndRecords [(0, 12), (12, 12), (24, 3)] mmmm_node_rppppEndRecords_eq (by decide +kernel) mmmm_node_rppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rppppEndArea0_checked, mmmm_node_rppppEndArea1_checked, mmmm_node_rppppEndArea2_checked]

theorem mmmm_node_rppppEnd_checked : mmmm_node_rppppEnd.check .mmmm mmmm_node_rppppEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rppppEndSigns_checked mmmm_node_rppppEndArea_checked
  rw [← mmmm_node_rppppEndRecords_eq]
  decide +kernel

def mmmm_node_rpppp : Branch :=
  .area mmmm_node_rppppEnd

theorem mmmm_node_rpppp_checked : mmmm_node_rpppp.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))) = true := by
  change mmmm_node_rppppEnd.check .mmmm mmmm_node_rppppEndInput (Bracket.fact (0, 7, 8) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))) = true
  rw [mmmm_node_rppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
