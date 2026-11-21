module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpmEnd : AreaLeaf :=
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
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 3, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 3, 8⟩ ((1, 7, 8), false),
    .plucker ⟨9, 2, 3, 7, 8⟩ ((2, 8, 9), true),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (3155608887) 3125000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [16, 11, 5], ⟨areaIndex (0, 3, 8), false, ((mkRat (539369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [18, 13, 7], ⟨areaIndex (0, 4, 9), false, ((mkRat (472223) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [19, 9, 11], ⟨areaIndex (4, 7, 8), false, ((mkRat (435421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 20, 11, 0, 1], ⟨areaIndex (3, 4, 8), false, ((mkRat (250229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [10, 2, 13, 0, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (32341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [10, 2, 13, 0, 23], ⟨areaIndex (0, 4, 9), true, ((mkRat (76291) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 5, 11, 2, 20], ⟨areaIndex (4, 7, 8), true, ((mkRat (35869) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 5, 11, 2, 22], ⟨areaIndex (0, 3, 8), true, ((mkRat (5554) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [24, 7, 13, 27, 18], ⟨areaIndex (3, 8, 9), true, ((mkRat (73019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [26, 4, 12, 5, 18], ⟨areaIndex (6, 7, 8), true, ((mkRat (24763) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [8, 0, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [24, 0, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (213679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [11, 31, 5], ⟨areaIndex (0, 3, 7), true, ((mkRat (399679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [3, 4, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (61963) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [24, 11, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (351681) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [10, 28, 13], ⟨areaIndex (3, 4, 8), true, ((mkRat (166019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [16, 11, 33, 31, 0, 19], ⟨areaIndex (3, 4, 8), false, ((mkRat (70759) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [16, 11, 33, 31, 30, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (156839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [18, 13, 7, 25, 31, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (15681) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [19, 37, 11, 35, 0, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (218967) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [19, 37, 11, 35, 15, 17], ⟨areaIndex (0, 4, 8), false, ((mkRat (843499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 7, false⟩, [19, 37, 11, 35, 16, 30], ⟨areaIndex (0, 7, 8), false, ((mkRat (347437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, true⟩, [36, 13, 38, 10, 39, 40], ⟨areaIndex (0, 8, 9), false, ((mkRat (284931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [42, 4, 14], ⟨areaIndex (0, 6, 9), false, ((mkRat (98931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [6, 4, 7, 3, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (174849) 500000))⟩⟩]⟩, .interval 44 41⟩

def mmmm_node_rpmEndInput : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rpmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))

def mmmm_node_rpmEndSignData1 : List SignStep := (mmmm_node_rpmEnd.signs.drop 0).take 8
def mmmm_node_rpmEndFacts1 : List SFact := mmmm_node_rpmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpmEndFacts0
theorem mmmm_node_rpmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts0 mmmm_node_rpmEndSignData1 = some mmmm_node_rpmEndFacts1 := by
  decide +kernel

def mmmm_node_rpmEndSignData2 : List SignStep := (mmmm_node_rpmEnd.signs.drop 8).take 8
def mmmm_node_rpmEndFacts2 : List SFact := mmmm_node_rpmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpmEndFacts1
theorem mmmm_node_rpmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts1 mmmm_node_rpmEndSignData2 = some mmmm_node_rpmEndFacts2 := by
  decide +kernel

def mmmm_node_rpmEndSignData3 : List SignStep := (mmmm_node_rpmEnd.signs.drop 16).take 8
def mmmm_node_rpmEndFacts3 : List SFact := mmmm_node_rpmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpmEndFacts2
theorem mmmm_node_rpmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts2 mmmm_node_rpmEndSignData3 = some mmmm_node_rpmEndFacts3 := by
  decide +kernel

def mmmm_node_rpmEndSignData4 : List SignStep := (mmmm_node_rpmEnd.signs.drop 24).take 5
def mmmm_node_rpmEndFacts4 : List SFact := mmmm_node_rpmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpmEndFacts3
theorem mmmm_node_rpmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts3 mmmm_node_rpmEndSignData4 = some mmmm_node_rpmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rpmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts0 mmmm_node_rpmEnd.signs = some mmmm_node_rpmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts0 (mmmm_node_rpmEndSignData1 ++ (mmmm_node_rpmEndSignData2 ++ (mmmm_node_rpmEndSignData3 ++ (mmmm_node_rpmEndSignData4)))) = some mmmm_node_rpmEndFacts4
  simp only [replaySigns_append, mmmm_node_rpmEndSigns1_checked, mmmm_node_rpmEndSigns2_checked, mmmm_node_rpmEndSigns3_checked, mmmm_node_rpmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rpmEndSeeds0_checked :
    (listSlice mmmm_node_rpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpmEndSeeds1_checked :
    (listSlice mmmm_node_rpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpmEndSeeds2_checked :
    (listSlice mmmm_node_rpmEnd.area.seeds (16,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpmEndSeeds_checked : mmmm_node_rpmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpmEndSeeds0_checked, mmmm_node_rpmEndSeeds1_checked, mmmm_node_rpmEndSeeds2_checked]

def mmmm_node_rpmEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨38, false, ((mkRat (539369) 1000000))⟩,
    ⟨49, false, ((mkRat (472223) 1000000))⟩,
    ⟨478, false, ((mkRat (435421) 1000000))⟩,
    ⟨348, false, ((mkRat (250229) 500000))⟩,
    ⟨348, true, ((mkRat (32341) 100000))⟩,
    ⟨49, true, ((mkRat (76291) 250000))⟩,
    ⟨478, true, ((mkRat (35869) 125000))⟩,
    ⟨38, true, ((mkRat (5554) 15625))⟩,
    ⟨389, true, ((mkRat (73019) 500000))⟩,
    ⟨678, true, ((mkRat (24763) 200000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨38, true, ((mkRat (213679) 500000))⟩,
    ⟨37, true, ((mkRat (399679) 500000))⟩,
    ⟨78, true, ((mkRat (61963) 200000))⟩,
    ⟨347, true, ((mkRat (351681) 500000))⟩,
    ⟨348, true, ((mkRat (166019) 500000))⟩,
    ⟨348, false, ((mkRat (70759) 200000))⟩,
    ⟨478, true, ((mkRat (156839) 500000))⟩,
    ⟨389, true, ((mkRat (15681) 100000))⟩,
    ⟨38, true, ((mkRat (218967) 500000))⟩,
    ⟨48, false, ((mkRat (843499) 1000000))⟩,
    ⟨78, false, ((mkRat (347437) 1000000))⟩,
    ⟨89, false, ((mkRat (284931) 1000000))⟩,
    ⟨69, false, ((mkRat (98931) 1000000))⟩,
    ⟨78, true, ((mkRat (174849) 500000))⟩]
theorem mmmm_node_rpmEndRecords_eq : mmmm_node_rpmEndRecords = mmmm_node_rpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpmEndArea0_checked :
    mmmm_node_rpmEnd.area.checkSlice .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 mmmm_node_rpmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpmEndArea1_checked :
    mmmm_node_rpmEnd.area.checkSlice .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 mmmm_node_rpmEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpmEndArea2_checked :
    mmmm_node_rpmEnd.area.checkSlice .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 mmmm_node_rpmEndRecords (24,1) = true := by
  decide +kernel

theorem mmmm_node_rpmEndArea_checked :
    mmmm_node_rpmEnd.area.check .mmmm mmmm_node_rpmEndInput mmmm_node_rpmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpmEndRecords [(0, 12), (12, 12), (24, 1)] mmmm_node_rpmEndRecords_eq (by decide +kernel) mmmm_node_rpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpmEndArea0_checked, mmmm_node_rpmEndArea1_checked, mmmm_node_rpmEndArea2_checked]

theorem mmmm_node_rpmEnd_checked : mmmm_node_rpmEnd.check .mmmm mmmm_node_rpmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rpmEndSigns_checked mmmm_node_rpmEndArea_checked
  rw [← mmmm_node_rpmEndRecords_eq]
  decide +kernel

def mmmm_node_rpm : Branch :=
  .area mmmm_node_rpmEnd

theorem mmmm_node_rpm_checked : mmmm_node_rpm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))) = true := by
  change mmmm_node_rpmEnd.check .mmmm mmmm_node_rpmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))) = true
  rw [mmmm_node_rpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
