module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmppppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-212433023509) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-226237041289) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-263857225663) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-67948259) 500000000)),
    .box (0, 4, 8) false ((mkRat (-361039123) 625000000)),
    .box (0, 4, 9) false ((mkRat (-32320173) 156250000)),
    .box (0, 7, 9) true ((mkRat (-2011611363) 125000000000)),
    .box (0, 8, 9) true ((mkRat (-20177174889) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-51769679291) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-73181156331) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-55763520947) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-4123916121) 100000000000)),
    .box (1, 6, 9) true ((mkRat (22340064999) 500000000000)),
    .box (1, 7, 8) false ((mkRat (52001905783) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (-29742529981) 100000000000)),
    .box (2, 4, 9) false ((mkRat (7415970019) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-25581708337) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-983151223) 100000000000)),
    .box (2, 7, 9) true ((mkRat (-81043292441) 500000000000)),
    .box (2, 8, 9) true ((mkRat (-54900799357) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-25824172249) 250000000000)),
    .box (3, 6, 9) false ((mkRat (58885835637) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-49364454089) 500000000000)),
    .box (4, 6, 9) true ((mkRat (23399320611) 500000000000)),
    .box (6, 7, 9) true ((mkRat (1324965537) 15625000000)),
    .box (6, 8, 9) true ((mkRat (19512637263) 500000000000)),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (58980573783) 125000000000)),
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (171811608489) 250000000000)),
    .capacity ⟨(1, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (75411200513) 125000000000)),
    .mesh (1, 3, 7, 8, 6, 9) false],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (18990108353) 20000000000))),
    (.floor (0, 3, 7) true, ((mkRat (657681) 1000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (489795379) 2500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (30016413709) 62500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494510630679) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113128004657) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (206533699699) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (898313) 1000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (20884623973) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (400662869321) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (77719800301) 250000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [32, 26, 10], ⟨areaIndex (0, 4, 9), false, ((mkRat (90827) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [33, 12, 15], ⟨areaIndex (3, 6, 7), false, ((mkRat (526313) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [33, 23, 16], ⟨areaIndex (1, 3, 8), false, ((mkRat (526313) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [34, 18, 27], ⟨areaIndex (1, 7, 9), false, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [34, 17, 27], ⟨areaIndex (1, 8, 9), false, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [34, 17, 18], ⟨areaIndex (7, 8, 9), false, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [35, 39, 23, 11, 13], ⟨areaIndex (3, 4, 8), false, ((mkRat (19237) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [21, 0, 14, 2, 32], ⟨areaIndex (1, 3, 4), true, ((mkRat (44009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [22, 5, 26, 2, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (67313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [22, 5, 26, 2, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (39727) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [20, 26, 22, 25, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (152187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 7, 8⟩), [17, 10, 18, 9, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (108053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [47, 18, 26, 17, 42], ⟨areaIndex (1, 4, 9), true, ((mkRat (15391) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [12, 4, 15, 2, 38, 28, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (6299) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [45, 9, 26, 3, 22, 8, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (36179) 200000))⟩⟩,
    ⟨.relation (.six 1 9 3 4 7 8), [20, 18, 23, 49, 45, 17, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (354337) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [6, 22, 9, 19, 7, 20, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (50119) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [13, 26, 23, 49, 16, 22, 39], ⟨areaIndex (4, 7, 9), true, ((mkRat (1387) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [31, 28, 1], ⟨areaIndex (1, 4, 7), false, ((mkRat (406943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 2, 31], ⟨areaIndex (0, 3, 7), true, ((mkRat (738481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [45, 2, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (91987) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [6, 7, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (143119) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 33, 55], ⟨areaIndex (1, 3, 4), false, ((mkRat (76407) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [33, 52, 17], ⟨areaIndex (3, 7, 9), false, ((mkRat (14093) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 52, 41], ⟨areaIndex (1, 3, 8), true, ((mkRat (193539) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [54, 49, 40], ⟨areaIndex (1, 4, 7), true, ((mkRat (56919) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 18, 48], ⟨areaIndex (1, 7, 8), true, ((mkRat (294053) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 51, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (73379) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [60, 51, 48], ⟨areaIndex (3, 7, 8), false, ((mkRat (40507) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [54, 24, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (207579) 500000))⟩⟩,
    ⟨.relation (.quad (0, 8, 7, 9) [6] true), [42], ⟨areaIndex (0, 8, 9), true, ((mkRat (150423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [31, 66, 6, 50, 31], ⟨areaIndex (0, 4, 6), false, ((mkRat (396867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [31, 54, 58, 46, 31], ⟨areaIndex (0, 4, 9), false, ((mkRat (396867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [31, 54, 58, 46, 56, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (200289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [32, 26, 67, 46, 57, 64], ⟨areaIndex (3, 8, 9), true, ((mkRat (23173) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [33, 23, 63, 61, 33], ⟨areaIndex (1, 3, 8), false, ((mkRat (25563) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 4, false⟩, [33, 23, 63, 61, 59, 55], ⟨areaIndex (1, 4, 8), false, ((mkRat (459937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [33, 23, 63, 61, 44, 35], ⟨areaIndex (3, 4, 8), false, ((mkRat (419613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, true⟩, [33, 23, 63, 61, 62, 20], ⟨areaIndex (4, 7, 8), true, ((mkRat (31343) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [33, 70, 17, 52, 33], ⟨areaIndex (1, 3, 9), false, ((mkRat (80947) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 7, 8, true⟩, [73, 26, 18, 49, 63, 75], ⟨areaIndex (7, 8, 9), true, ((mkRat (55079) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 7, true⟩, [34, 77, 18, 17, 33, 65], ⟨areaIndex (3, 7, 9), false, ((mkRat (443381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 8, true⟩, [34, 77, 18, 17, 72, 23], ⟨areaIndex (3, 8, 9), false, ((mkRat (40159) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [74, 26, 71, 22, 2, 5], ⟨areaIndex (0, 4, 9), true, ((mkRat (182127) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [54, 80, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (218103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [26, 80, 67], ⟨areaIndex (0, 4, 8), true, ((mkRat (7581) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [2, 58, 56, 80, 31], ⟨areaIndex (0, 3, 9), true, ((mkRat (59753) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [81, 7, 80, 6, 68], ⟨areaIndex (0, 7, 9), true, ((mkRat (144897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [22, 82, 26, 2, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (50019) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [85, 67, 26, 57, 32], ⟨areaIndex (3, 8, 9), true, ((mkRat (39499) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [79, 32, 26, 57, 85], ⟨areaIndex (0, 8, 9), false, ((mkRat (153829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 7⟩), [52, 84, 17, 83, 78], ⟨areaIndex (0, 1, 9), true, ((mkRat (356927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [86, 88, 18, 83, 87], ⟨areaIndex (1, 3, 9), true, ((mkRat (81949) 200000))⟩⟩]⟩, .interval 89 76⟩

def mmmm_node_rmmppppmEndInput : Box := [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]

def mmmm_node_rmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))))

def mmmm_node_rmmppppmEndSignData1 : List SignStep := (mmmm_node_rmmppppmEnd.signs.drop 0).take 8
def mmmm_node_rmmppppmEndFacts1 : List SFact := mmmm_node_rmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppmEndFacts0
theorem mmmm_node_rmmppppmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts0 mmmm_node_rmmppppmEndSignData1 = some mmmm_node_rmmppppmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmppppmEndSignData2 : List SignStep := (mmmm_node_rmmppppmEnd.signs.drop 8).take 8
def mmmm_node_rmmppppmEndFacts2 : List SFact := mmmm_node_rmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppmEndFacts1
theorem mmmm_node_rmmppppmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts1 mmmm_node_rmmppppmEndSignData2 = some mmmm_node_rmmppppmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmppppmEndSignData3 : List SignStep := (mmmm_node_rmmppppmEnd.signs.drop 16).take 8
def mmmm_node_rmmppppmEndFacts3 : List SFact := mmmm_node_rmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppmEndFacts2
theorem mmmm_node_rmmppppmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts2 mmmm_node_rmmppppmEndSignData3 = some mmmm_node_rmmppppmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmppppmEndSignData4 : List SignStep := (mmmm_node_rmmppppmEnd.signs.drop 24).take 6
def mmmm_node_rmmppppmEndFacts4 : List SFact := mmmm_node_rmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmppppmEndFacts3
theorem mmmm_node_rmmppppmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts3 mmmm_node_rmmppppmEndSignData4 = some mmmm_node_rmmppppmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts0 mmmm_node_rmmppppmEnd.signs = some mmmm_node_rmmppppmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts0 (mmmm_node_rmmppppmEndSignData1 ++ (mmmm_node_rmmppppmEndSignData2 ++ (mmmm_node_rmmppppmEndSignData3 ++ (mmmm_node_rmmppppmEndSignData4)))) = some mmmm_node_rmmppppmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmppppmEndSigns1_checked, mmmm_node_rmmppppmEndSigns2_checked, mmmm_node_rmmppppmEndSigns3_checked, mmmm_node_rmmppppmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmppppmEndSeeds0_checked :
    (listSlice mmmm_node_rmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSeeds1_checked :
    (listSlice mmmm_node_rmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSeeds2_checked :
    (listSlice mmmm_node_rmmppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSeeds3_checked :
    (listSlice mmmm_node_rmmppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSeeds4_checked :
    (listSlice mmmm_node_rmmppppmEnd.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndSeeds_checked : mmmm_node_rmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppmEndSeeds0_checked, mmmm_node_rmmppppmEndSeeds1_checked, mmmm_node_rmmppppmEndSeeds2_checked, mmmm_node_rmmppppmEndSeeds3_checked, mmmm_node_rmmppppmEndSeeds4_checked]

def mmmm_node_rmmppppmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (18990108353) 20000000000))⟩,
    ⟨37, true, ((mkRat (657681) 1000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (489795379) 2500000000))⟩,
    ⟨19, false, ((mkRat (30016413709) 62500000000))⟩,
    ⟨34, false, ((mkRat (494510630679) 500000000000))⟩,
    ⟨47, false, ((mkRat (113128004657) 125000000000))⟩,
    ⟨48, false, ((mkRat (206533699699) 250000000000))⟩,
    ⟨137, false, ((mkRat (898313) 1000000))⟩,
    ⟨178, false, ((mkRat (20884623973) 62500000000))⟩,
    ⟨347, false, ((mkRat (400662869321) 500000000000))⟩,
    ⟨478, false, ((mkRat (77719800301) 250000000000))⟩,
    ⟨49, false, ((mkRat (90827) 200000))⟩,
    ⟨367, false, ((mkRat (526313) 1000000))⟩,
    ⟨138, false, ((mkRat (526313) 1000000))⟩,
    ⟨179, false, ((mkRat (74077) 500000))⟩,
    ⟨189, false, ((mkRat (74077) 500000))⟩,
    ⟨789, false, ((mkRat (74077) 500000))⟩,
    ⟨348, false, ((mkRat (19237) 40000))⟩,
    ⟨134, true, ((mkRat (44009) 125000))⟩,
    ⟨348, true, ((mkRat (67313) 200000))⟩,
    ⟨49, true, ((mkRat (39727) 125000))⟩,
    ⟨479, true, ((mkRat (152187) 1000000))⟩,
    ⟨789, true, ((mkRat (108053) 1000000))⟩,
    ⟨149, true, ((mkRat (15391) 100000))⟩,
    ⟨46, true, ((mkRat (6299) 25000))⟩,
    ⟨389, true, ((mkRat (36179) 200000))⟩,
    ⟨139, true, ((mkRat (354337) 1000000))⟩,
    ⟨679, true, ((mkRat (50119) 500000))⟩,
    ⟨479, true, ((mkRat (1387) 6250))⟩,
    ⟨147, false, ((mkRat (406943) 1000000))⟩,
    ⟨37, true, ((mkRat (738481) 1000000))⟩,
    ⟨38, true, ((mkRat (91987) 200000))⟩,
    ⟨79, true, ((mkRat (143119) 500000))⟩,
    ⟨134, false, ((mkRat (76407) 125000))⟩,
    ⟨379, false, ((mkRat (14093) 31250))⟩,
    ⟨138, true, ((mkRat (193539) 500000))⟩,
    ⟨147, true, ((mkRat (56919) 250000))⟩,
    ⟨178, true, ((mkRat (294053) 1000000))⟩,
    ⟨348, true, ((mkRat (73379) 200000))⟩,
    ⟨378, false, ((mkRat (40507) 250000))⟩,
    ⟨467, true, ((mkRat (207579) 500000))⟩,
    ⟨89, true, ((mkRat (150423) 500000))⟩,
    ⟨46, false, ((mkRat (396867) 1000000))⟩,
    ⟨49, false, ((mkRat (396867) 1000000))⟩,
    ⟨379, true, ((mkRat (200289) 500000))⟩,
    ⟨389, true, ((mkRat (23173) 125000))⟩,
    ⟨138, false, ((mkRat (25563) 50000))⟩,
    ⟨148, false, ((mkRat (459937) 1000000))⟩,
    ⟨348, false, ((mkRat (419613) 1000000))⟩,
    ⟨478, true, ((mkRat (31343) 125000))⟩,
    ⟨139, false, ((mkRat (80947) 200000))⟩,
    ⟨789, true, ((mkRat (55079) 500000))⟩,
    ⟨379, false, ((mkRat (443381) 1000000))⟩,
    ⟨389, false, ((mkRat (40159) 200000))⟩,
    ⟨49, true, ((mkRat (182127) 500000))⟩,
    ⟨47, true, ((mkRat (218103) 250000))⟩,
    ⟨48, true, ((mkRat (7581) 10000))⟩,
    ⟨39, true, ((mkRat (59753) 100000))⟩,
    ⟨79, true, ((mkRat (144897) 500000))⟩,
    ⟨348, true, ((mkRat (50019) 125000))⟩,
    ⟨389, true, ((mkRat (39499) 200000))⟩,
    ⟨89, false, ((mkRat (153829) 500000))⟩,
    ⟨19, true, ((mkRat (356927) 1000000))⟩,
    ⟨139, true, ((mkRat (81949) 200000))⟩]
theorem mmmm_node_rmmppppmEndRecords_eq : mmmm_node_rmmppppmEndRecords = mmmm_node_rmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmppppmEndArea0_checked :
    mmmm_node_rmmppppmEnd.area.checkSlice .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 mmmm_node_rmmppppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndArea1_checked :
    mmmm_node_rmmppppmEnd.area.checkSlice .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 mmmm_node_rmmppppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndArea2_checked :
    mmmm_node_rmmppppmEnd.area.checkSlice .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 mmmm_node_rmmppppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndArea3_checked :
    mmmm_node_rmmppppmEnd.area.checkSlice .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 mmmm_node_rmmppppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndArea4_checked :
    mmmm_node_rmmppppmEnd.area.checkSlice .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 mmmm_node_rmmppppmEndRecords (48,5) = true := by
  decide +kernel

theorem mmmm_node_rmmppppmEndArea_checked :
    mmmm_node_rmmppppmEnd.area.check .mmmm mmmm_node_rmmppppmEndInput mmmm_node_rmmppppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 5)] mmmm_node_rmmppppmEndRecords_eq (by decide +kernel) mmmm_node_rmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmppppmEndArea0_checked, mmmm_node_rmmppppmEndArea1_checked, mmmm_node_rmmppppmEndArea2_checked, mmmm_node_rmmppppmEndArea3_checked, mmmm_node_rmmppppmEndArea4_checked]

theorem mmmm_node_rmmppppmEnd_checked : mmmm_node_rmmppppmEnd.check .mmmm mmmm_node_rmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmppppmEndSigns_checked mmmm_node_rmmppppmEndArea_checked
  rw [← mmmm_node_rmmppppmEndRecords_eq]
  decide +kernel

def mmmm_node_rmmppppm : Branch :=
  .area mmmm_node_rmmppppmEnd

theorem mmmm_node_rmmppppm_checked : mmmm_node_rmmppppm.check .mmmm [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true := by
  change mmmm_node_rmmppppmEnd.check .mmmm mmmm_node_rmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))))) = true
  rw [mmmm_node_rmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
