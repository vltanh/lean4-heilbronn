module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmppppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-8363073499) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-178707354029) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-244068333151) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-43080490013) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-115082064317) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-178707354029) 1000000000000)),
    .box (0, 8, 9) true ((mkRat (29157774487) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-22608519697) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-107985369) 800000000)),
    .box (1, 3, 8) true ((mkRat (1144650799) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1223681037) 62500000000)),
    .box (1, 7, 8) false ((mkRat (-6725176231) 200000000000)),
    .box (2, 4, 8) false ((mkRat (383881463) 62500000000)),
    .box (2, 4, 9) false ((mkRat (2353727271) 31250000000)),
    .box (2, 6, 7) false ((mkRat (84259108623) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-27543433599) 500000000000)),
    .box (6, 8, 9) true ((mkRat (44986735289) 500000000000)),
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (13249023793) 25000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .mesh (1, 3, 7, 8, 6, 9) false,
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (11222484869) 20000000000))],
    ⟨[(.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 7) false, ((mkRat (19610734311) 200000000000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (170593) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (152787014439) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890973) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793832886729) 1000000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [28, 17, 6], ⟨areaIndex (0, 1, 9), false, ((mkRat (96193) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [33, 24, 6], ⟨areaIndex (0, 4, 9), false, ((mkRat (53119) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [34, 9, 15], ⟨areaIndex (3, 6, 7), false, ((mkRat (518973) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [34, 21, 11], ⟨areaIndex (1, 7, 8), false, ((mkRat (518973) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [34, 12, 17], ⟨areaIndex (3, 7, 9), false, ((mkRat (518973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [1, 0, 31, 27, 33], ⟨areaIndex (0, 1, 3), true, ((mkRat (271131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [9, 0, 15, 41, 34], ⟨areaIndex (0, 1, 6), true, ((mkRat (60561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 9⟩), [12, 0, 17, 41, 34], ⟨areaIndex (0, 1, 9), true, ((mkRat (273921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [19, 22, 20, 21, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (14103) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [18, 15, 23, 9, 38], ⟨areaIndex (1, 4, 6), true, ((mkRat (99993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [25, 43, 14, 7, 37], ⟨areaIndex (1, 8, 9), true, ((mkRat (24201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 7, 8⟩), [17, 7, 46, 6, 36], ⟨areaIndex (7, 8, 9), true, ((mkRat (55051) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [9, 5, 16, 2, 11, 3, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (113269) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [3, 11, 26, 41, 5, 9, 34], ⟨areaIndex (0, 6, 8), true, ((mkRat (9543) 100000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [44, 17, 25, 10, 22, 13, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (7613) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [0, 50, 17, 1, 6, 8, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (187937) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [3, 50, 6, 18, 4, 19, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (10949) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [15, 50, 52, 8, 17, 18, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (29067) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [8, 47, 13, 22, 10, 25, 35], ⟨areaIndex (1, 8, 9), true, ((mkRat (733) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [33, 27, 0], ⟨areaIndex (1, 4, 7), false, ((mkRat (397761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 1, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 1, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 1, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (143449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [3, 4, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (29549) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [18, 9, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (285993) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [48, 9, 16], ⟨areaIndex (1, 3, 8), true, ((mkRat (299269) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [21, 34, 61], ⟨areaIndex (1, 7, 8), false, ((mkRat (31169) 62500))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [17, 53, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (159379) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [17, 54, 47], ⟨areaIndex (1, 7, 8), true, ((mkRat (174851) 500000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [34], ⟨areaIndex (1, 4, 7), true, ((mkRat (26201) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 3, 7, false⟩, [28, 63, 3, 42, 57, 10], ⟨areaIndex (3, 6, 7), true, ((mkRat (183499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 1, false⟩, [28, 17, 59, 51, 28], ⟨areaIndex (0, 1, 9), false, ((mkRat (18579) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 1, 3, true⟩, [28, 17, 59, 51, 41, 34], ⟨areaIndex (1, 3, 9), false, ((mkRat (426049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [28, 17, 59, 51, 57, 10], ⟨areaIndex (3, 7, 9), true, ((mkRat (366003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 7, true⟩, [28, 17, 59, 51, 56, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (126277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 7, 8, true⟩, [28, 17, 59, 51, 5, 64], ⟨areaIndex (7, 8, 9), true, ((mkRat (65643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [29, 16, 49, 42, 58, 14, 25], ⟨areaIndex (4, 6, 9), true, ((mkRat (29151) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 4, true⟩, [34, 66, 63, 9, 60, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (14499) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 7, true⟩, [34, 66, 63, 9, 34], ⟨areaIndex (3, 6, 7), false, ((mkRat (95843) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 9, false⟩, [34, 21, 64, 61, 68, 17], ⟨areaIndex (1, 8, 9), false, ((mkRat (41447) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [34, 21, 64, 61, 55, 35], ⟨areaIndex (4, 7, 8), false, ((mkRat (485851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [76, 71, 25, 70, 60, 10, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (78447) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [76, 71, 25, 70, 73, 63, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (71213) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [76, 71, 25, 70, 18, 66, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (30143) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [18, 9, 73], ⟨areaIndex (1, 3, 4), true, ((mkRat (37749) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [69, 77, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (425619) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [34, 77, 17], ⟨areaIndex (3, 7, 9), false, ((mkRat (202869) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [68, 79, 9], ⟨areaIndex (1, 6, 9), false, ((mkRat (91167) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [17, 78, 52], ⟨areaIndex (1, 6, 7), true, ((mkRat (86229) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [70, 72, 52], ⟨areaIndex (4, 6, 7), true, ((mkRat (352371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [18, 84, 85, 9, 74], ⟨areaIndex (1, 4, 6), true, ((mkRat (3383) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [81, 59, 17, 57, 82], ⟨areaIndex (0, 1, 7), true, ((mkRat (394999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [22, 14, 25, 77, 75], ⟨areaIndex (3, 4, 9), true, ((mkRat (54439) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 8 9), [25, 9, 22, 86, 88, 16, 83], ⟨areaIndex (3, 4, 8), true, ((mkRat (113761) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [89, 17, 25, 81, 22, 65, 62], ⟨areaIndex (3, 4, 9), true, ((mkRat (225601) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [67, 35, 17, 1, 59, 80, 90], ⟨areaIndex (0, 1, 7), false, ((mkRat (42337) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [87, 90, 17, 1, 59, 80, 35], ⟨areaIndex (0, 1, 9), true, ((mkRat (448349) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [87, 90, 17, 1, 59, 80, 67], ⟨areaIndex (3, 4, 7), true, ((mkRat (11973) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [3, 90, 59, 18, 4, 93, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (24233) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [17, 91, 92], ⟨areaIndex (0, 7, 9), false, ((mkRat (305391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [95, 4, 94], ⟨areaIndex (0, 6, 7), false, ((mkRat (45613) 500000))⟩⟩]⟩, .interval 3 96⟩

def mmpm_node_rmmppppmEndInput : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmppppmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))

def mmpm_node_rmmppppmEndSignData1 : List SignStep := (mmpm_node_rmmppppmEnd.signs.drop 0).take 8
def mmpm_node_rmmppppmEndFacts1 : List SFact := mmpm_node_rmmppppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppmEndFacts0
theorem mmpm_node_rmmppppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts0 mmpm_node_rmmppppmEndSignData1 = some mmpm_node_rmmppppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmppppmEndSignData2 : List SignStep := (mmpm_node_rmmppppmEnd.signs.drop 8).take 8
def mmpm_node_rmmppppmEndFacts2 : List SFact := mmpm_node_rmmppppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppmEndFacts1
theorem mmpm_node_rmmppppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts1 mmpm_node_rmmppppmEndSignData2 = some mmpm_node_rmmppppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmppppmEndSignData3 : List SignStep := (mmpm_node_rmmppppmEnd.signs.drop 16).take 8
def mmpm_node_rmmppppmEndFacts3 : List SFact := mmpm_node_rmmppppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppmEndFacts2
theorem mmpm_node_rmmppppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts2 mmpm_node_rmmppppmEndSignData3 = some mmpm_node_rmmppppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmppppmEndSignData4 : List SignStep := (mmpm_node_rmmppppmEnd.signs.drop 24).take 5
def mmpm_node_rmmppppmEndFacts4 : List SFact := mmpm_node_rmmppppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppmEndFacts3
theorem mmpm_node_rmmppppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts3 mmpm_node_rmmppppmEndSignData4 = some mmpm_node_rmmppppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts0 mmpm_node_rmmppppmEnd.signs = some mmpm_node_rmmppppmEndFacts4 := by
  let chunks := mmpm_node_rmmppppmEndSignData1 ++ (mmpm_node_rmmppppmEndSignData2 ++ (mmpm_node_rmmppppmEndSignData3 ++ (mmpm_node_rmmppppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts0 steps = some mmpm_node_rmmppppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmppppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmppppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmppppmEndSigns3_checked (mmpm_node_rmmppppmEndSigns4_checked))))

theorem mmpm_node_rmmppppmEndSeeds0_checked :
    (listSlice mmpm_node_rmmppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSeeds1_checked :
    (listSlice mmpm_node_rmmppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSeeds2_checked :
    (listSlice mmpm_node_rmmppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSeeds3_checked :
    (listSlice mmpm_node_rmmppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSeeds4_checked :
    (listSlice mmpm_node_rmmppppmEnd.area.seeds (32,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndSeeds_checked : mmpm_node_rmmppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppmEndSeeds0_checked, mmpm_node_rmmppppmEndSeeds1_checked, mmpm_node_rmmppppmEndSeeds2_checked, mmpm_node_rmmppppmEndSeeds3_checked, mmpm_node_rmmppppmEndSeeds4_checked]

def mmpm_node_rmmppppmEndRecords : Array Endpoint := #[⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (19610734311) 200000000000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨17, false, ((mkRat (170593) 200000))⟩,
    ⟨18, false, ((mkRat (152787014439) 200000000000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨37, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨137, false, ((mkRat (890973) 1000000))⟩,
    ⟨347, false, ((mkRat (793832886729) 1000000000000))⟩,
    ⟨19, false, ((mkRat (96193) 200000))⟩,
    ⟨49, false, ((mkRat (53119) 100000))⟩,
    ⟨367, false, ((mkRat (518973) 1000000))⟩,
    ⟨178, false, ((mkRat (518973) 1000000))⟩,
    ⟨379, false, ((mkRat (518973) 1000000))⟩,
    ⟨13, true, ((mkRat (271131) 500000))⟩,
    ⟨16, true, ((mkRat (60561) 250000))⟩,
    ⟨19, true, ((mkRat (273921) 1000000))⟩,
    ⟨348, true, ((mkRat (14103) 100000))⟩,
    ⟨146, true, ((mkRat (99993) 1000000))⟩,
    ⟨189, true, ((mkRat (24201) 250000))⟩,
    ⟨789, true, ((mkRat (55051) 500000))⟩,
    ⟨368, true, ((mkRat (113269) 1000000))⟩,
    ⟨68, true, ((mkRat (9543) 100000))⟩,
    ⟨349, true, ((mkRat (7613) 40000))⟩,
    ⟨19, true, ((mkRat (187937) 500000))⟩,
    ⟨679, true, ((mkRat (10949) 100000))⟩,
    ⟨169, true, ((mkRat (29067) 250000))⟩,
    ⟨189, true, ((mkRat (733) 5000))⟩,
    ⟨147, false, ((mkRat (397761) 1000000))⟩,
    ⟨47, true, ((mkRat (148387) 200000))⟩,
    ⟨37, true, ((mkRat (148387) 200000))⟩,
    ⟨49, true, ((mkRat (143449) 500000))⟩,
    ⟨79, true, ((mkRat (29549) 100000))⟩,
    ⟨134, true, ((mkRat (285993) 1000000))⟩,
    ⟨138, true, ((mkRat (299269) 1000000))⟩,
    ⟨178, false, ((mkRat (31169) 62500))⟩,
    ⟨167, true, ((mkRat (159379) 500000))⟩,
    ⟨178, true, ((mkRat (174851) 500000))⟩,
    ⟨147, true, ((mkRat (26201) 200000))⟩,
    ⟨367, true, ((mkRat (183499) 500000))⟩,
    ⟨19, false, ((mkRat (18579) 40000))⟩,
    ⟨139, false, ((mkRat (426049) 1000000))⟩,
    ⟨379, true, ((mkRat (366003) 1000000))⟩,
    ⟨479, true, ((mkRat (126277) 1000000))⟩,
    ⟨789, true, ((mkRat (65643) 500000))⟩,
    ⟨469, true, ((mkRat (29151) 250000))⟩,
    ⟨146, true, ((mkRat (14499) 125000))⟩,
    ⟨367, false, ((mkRat (95843) 200000))⟩,
    ⟨189, false, ((mkRat (41447) 200000))⟩,
    ⟨478, false, ((mkRat (485851) 1000000))⟩,
    ⟨139, true, ((mkRat (78447) 200000))⟩,
    ⟨169, true, ((mkRat (71213) 500000))⟩,
    ⟨369, true, ((mkRat (30143) 200000))⟩,
    ⟨134, true, ((mkRat (37749) 125000))⟩,
    ⟨137, true, ((mkRat (425619) 500000))⟩,
    ⟨379, false, ((mkRat (202869) 500000))⟩,
    ⟨169, false, ((mkRat (91167) 500000))⟩,
    ⟨167, true, ((mkRat (86229) 250000))⟩,
    ⟨467, true, ((mkRat (352371) 1000000))⟩,
    ⟨146, true, ((mkRat (3383) 25000))⟩,
    ⟨17, true, ((mkRat (394999) 500000))⟩,
    ⟨349, true, ((mkRat (54439) 250000))⟩,
    ⟨348, true, ((mkRat (113761) 500000))⟩,
    ⟨349, true, ((mkRat (225601) 1000000))⟩,
    ⟨17, false, ((mkRat (42337) 50000))⟩,
    ⟨19, true, ((mkRat (448349) 1000000))⟩,
    ⟨347, true, ((mkRat (11973) 15625))⟩,
    ⟨679, true, ((mkRat (24233) 200000))⟩,
    ⟨79, false, ((mkRat (305391) 1000000))⟩,
    ⟨67, false, ((mkRat (45613) 500000))⟩]
theorem mmpm_node_rmmppppmEndRecords_eq : mmpm_node_rmmppppmEndRecords = mmpm_node_rmmppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmppppmEndArea0_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea1_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea2_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea3_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea4_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea5_checked :
    mmpm_node_rmmppppmEnd.area.checkSlice .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 mmpm_node_rmmppppmEndRecords (60,1) = true := by
  decide +kernel

theorem mmpm_node_rmmppppmEndArea_checked :
    mmpm_node_rmmppppmEnd.area.check .mmpm mmpm_node_rmmppppmEndInput mmpm_node_rmmppppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 1)] mmpm_node_rmmppppmEndRecords_eq (by decide +kernel) mmpm_node_rmmppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppmEndArea0_checked, mmpm_node_rmmppppmEndArea1_checked, mmpm_node_rmmppppmEndArea2_checked, mmpm_node_rmmppppmEndArea3_checked, mmpm_node_rmmppppmEndArea4_checked, mmpm_node_rmmppppmEndArea5_checked]

theorem mmpm_node_rmmppppmEnd_checked : mmpm_node_rmmppppmEnd.check .mmpm mmpm_node_rmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmppppmEndSigns_checked mmpm_node_rmmppppmEndArea_checked
  rw [← mmpm_node_rmmppppmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmppppm : Branch :=
  .area mmpm_node_rmmppppmEnd

theorem mmpm_node_rmmppppm_checked : mmpm_node_rmmppppm.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rmmppppmEnd.check .mmpm mmpm_node_rmmppppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rmmppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
