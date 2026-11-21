module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-208369127831) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-86723944219) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-15700794943) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-27664445059) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-46485680367) 500000000000)),
    .box (1, 7, 9) false ((mkRat (77420602637) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (809157301) 15625000000)),
    .box (2, 5, 7) false ((mkRat (10992510277) 125000000000)),
    .box (2, 6, 7) false ((mkRat (16683528797) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (10587729753) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-7211132433) 500000000000)),
    .box (4, 6, 7) true ((mkRat (24185829353) 500000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (59863399) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (6600287) 15625000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (280999559) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (876606532663) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (931169030841) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (964971) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (386217098127) 1000000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (850692379383) 1000000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (297501524271) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (964971) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (3870021639) 3906250000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6429316029) 7812500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5965776801) 6250000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (28985056319) 31250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (50224144357) 62500000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (25462101) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (143261401) 250000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (226773197) 250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (8519063343) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (392633) 500000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13014260247) 15625000000))),
    (.cap (1, 5, 8) true .box, ((mkRat (765443034161) 1000000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (18504195483) 62500000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (37437807879) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (22176304473) 31250000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (343073817603) 500000000000)))], #[⟨.relation (.fan (0, 1, 3) 5), [48, 25, 10], ⟨areaIndex (0, 1, 5), false, ((mkRat (592971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 42, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (636953) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [58, 24, 26], ⟨areaIndex (2, 3, 6), false, ((mkRat (323243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [12, 17, 10, 20, 70], ⟨areaIndex (0, 5, 8), true, ((mkRat (28727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [24, 1, 26, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (214699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [27, 28, 25, 31, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (16949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [74, 10, 25, 9, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (266519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 74, 13, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (10333) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [36, 9, 39, 5, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (141569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [38, 11, 41, 9, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (288259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 13, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (237) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [77, 16, 38, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (117653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [38, 28, 75, 31, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (14957) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [41, 4, 33, 11, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (66109) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [22, 10, 28, 5, 23, 9, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (138261) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [21, 18, 26, 8, 24, 12, 50], ⟨areaIndex (2, 3, 6), true, ((mkRat (16781) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [21, 18, 26, 8, 24, 12, 71], ⟨areaIndex (0, 1, 8), true, ((mkRat (441633) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [25, 18, 32, 12, 26, 72, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (118933) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [14, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (138537) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [38, 73, 16, 26, 12, 29, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (151797) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 33, 78, 85, 11, 31, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (73683) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 7 9), [79, 85, 19, 89, 13, 33, 54], ⟨areaIndex (1, 8, 9), true, ((mkRat (11571) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [38, 7, 16, 34, 12, 83, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (149231) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 2 5), [0, 44, 23, 15, 7, 29, 69], ⟨areaIndex (2, 4, 6), true, ((mkRat (10471) 100000))⟩⟩,
    ⟨.relation (.six 4 6 0 1 3 5), [1, 44, 25, 15, 10, 29, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (41797) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [79, 16, 19, 38, 13, 45, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (95197) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 3 6), [84, 31, 26, 80, 24, 38, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (124571) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [1, 46, 89, 19, 85, 79, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (70097) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 38, 19, 16, 79, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (1403) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [88, 73, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (57437) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [37, 7, 87], ⟨areaIndex (0, 2, 6), true, ((mkRat (324537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [78, 9, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (341913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [86, 10, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (35047) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (324537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [95, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (310571) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [84, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (35381) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [92, 24, 29], ⟨areaIndex (1, 2, 4), true, ((mkRat (29071) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [86, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (304933) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [79, 76, 96], ⟨areaIndex (1, 3, 7), true, ((mkRat (84581) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 76, 90], ⟨areaIndex (1, 3, 8), true, ((mkRat (7801) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 79, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (3281) 10000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 43, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (281197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 106, 10, 3, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (573209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 106, 10, 3, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (442429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 106, 10, 3, 9, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (9107) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 106, 10, 3, 11, 107], ⟨areaIndex (3, 5, 7), true, ((mkRat (251911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 106, 10, 3, 12, 108], ⟨areaIndex (3, 5, 8), true, ((mkRat (124689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 106, 10, 3, 82, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (6587) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [48, 26, 101, 73, 47, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (700441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [48, 26, 101, 73, 100, 30, 109], ⟨areaIndex (4, 6, 7), true, ((mkRat (169297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [48, 26, 101, 73, 103, 31, 110], ⟨areaIndex (4, 6, 8), true, ((mkRat (155841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [52, 92, 15, 99, 13, 36, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (113183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [117, 37, 87, 7, 13, 36, 120], ⟨areaIndex (3, 5, 9), true, ((mkRat (963) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [53, 113, 102, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (9561) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [53, 113, 102, 10, 50, 63, 31], ⟨areaIndex (1, 5, 8), false, ((mkRat (189071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [53, 93, 15, 101, 82, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (49809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 79, 19, 13, 98, 108, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (159971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 79, 19, 13, 103, 110, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (13933) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 79, 19, 13, 18, 40, 124], ⟨areaIndex (6, 8, 9), true, ((mkRat (116263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [111, 44, 87, 15, 6, 83], ⟨areaIndex (2, 4, 6), true, ((mkRat (135029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [111, 44, 87, 15, 11, 109, 114], ⟨areaIndex (3, 6, 7), true, ((mkRat (342051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [111, 44, 87, 15, 13, 39, 121], ⟨areaIndex (3, 6, 9), true, ((mkRat (63809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [111, 44, 87, 15, 82, 45, 116], ⟨areaIndex (6, 7, 8), true, ((mkRat (101373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [58, 84, 26, 24, 48, 5], ⟨areaIndex (0, 3, 6), false, ((mkRat (595533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [58, 84, 26, 24, 62, 65], ⟨areaIndex (3, 6, 7), false, ((mkRat (276259) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [58, 84, 26, 24, 63, 66], ⟨areaIndex (3, 6, 8), false, ((mkRat (597063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 84, 26, 24, 123, 91, 115], ⟨areaIndex (5, 6, 8), false, ((mkRat (407257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [112, 44, 32, 29, 1, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (24003) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 3, 5, true⟩, [112, 44, 32, 29, 106, 113], ⟨areaIndex (3, 5, 6), true, ((mkRat (31339) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 6, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 6) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 6, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 6, 7) false .box), ((mkRat (766011959243) 1000000000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 6) true .box), ((mkRat (437297573031) 1000000000000))⟩⟩) ⟨areaIndex (3, 6, 7), areaIndex (2, 3, 7), areaIndex (2, 6, 7), (mkRat (20164) 15625)⟩, [129, 65], ⟨areaIndex (2, 6, 7), true, ((mkRat (263577) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [104, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (1967) 10000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [105, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (175993) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [121, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (2451) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [119, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (341841) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [128, 24, 29], ⟨areaIndex (1, 2, 4), true, ((mkRat (321029) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [137, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (77839) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 76, 125], ⟨areaIndex (1, 3, 8), true, ((mkRat (356301) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 126], ⟨areaIndex (3, 4, 8), true, ((mkRat (32533) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [43, 130, 127], ⟨areaIndex (3, 6, 8), true, ((mkRat (336881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 82, 11, 142, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (73993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [11, 18, 136, 82, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (60407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [140, 10, 144, 9, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (59961) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 140, 141, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (11957) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 141, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (97467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [139, 142, 146, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (147881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [150, 15, 44, 9, 111], ⟨areaIndex (3, 4, 6), true, ((mkRat (95433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [128, 26, 154, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (93763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [138, 26, 129, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (43561) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 149, 11, 131, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (73833) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 128, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (86251) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [104, 18, 26, 8, 24, 12, 50], ⟨areaIndex (2, 3, 6), true, ((mkRat (43997) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [104, 18, 26, 8, 24, 12, 71], ⟨areaIndex (0, 1, 8), true, ((mkRat (115789) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [109, 0, 148, 104, 11, 143, 53], ⟨areaIndex (1, 2, 7), true, ((mkRat (258253) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [102, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (145927) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [131, 0, 157, 24, 18, 161, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (381) 3125))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [150, 24, 44, 104, 154, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (137051) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [146, 73, 142, 26, 12, 155, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (168271) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 7 8), [11, 153, 41, 6, 157, 139, 55], ⟨areaIndex (2, 4, 7), true, ((mkRat (78271) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [109, 122, 148, 34, 11, 158, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (187229) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [146, 122, 142, 34, 12, 158, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (184321) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [146, 32, 31, 164, 145, 44, 135], ⟨areaIndex (1, 3, 4), true, ((mkRat (186951) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 118, 139, 163, 6, 129, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (279703) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 119, 139, 18, 6, 147, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (269077) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [1, 46, 145, 19, 160, 152, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (18703) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 146, 19, 142, 152, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (152011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [165, 73, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (47597) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (331927) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [159, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (90497) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [128, 24, 155], ⟨areaIndex (1, 2, 4), true, ((mkRat (5028) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [170, 24, 156], ⟨areaIndex (1, 2, 7), true, ((mkRat (546947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [171, 24, 165], ⟨areaIndex (1, 2, 8), true, ((mkRat (132587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [164, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (323051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [152, 151, 172], ⟨areaIndex (1, 3, 7), true, ((mkRat (366661) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 151, 125], ⟨areaIndex (1, 3, 8), true, ((mkRat (372541) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 152, 173], ⟨areaIndex (3, 4, 7), true, ((mkRat (171239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 180, 10, 3, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (34663) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 180, 10, 3, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (109861) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 180, 10, 3, 9, 169], ⟨areaIndex (3, 4, 5), true, ((mkRat (155743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 180, 10, 3, 11, 181], ⟨areaIndex (3, 5, 7), true, ((mkRat (267673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 180, 10, 3, 12, 182], ⟨areaIndex (3, 5, 8), true, ((mkRat (268239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 180, 10, 3, 157, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (1113) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [48, 26, 136, 73, 142, 31, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (84337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 158, 175, 122, 141, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (131143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [53, 186, 175, 10, 1, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (241243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [53, 186, 175, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (6019) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [53, 186, 175, 10, 50, 63, 31], ⟨areaIndex (1, 5, 8), false, ((mkRat (756151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 186, 175, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (565799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [53, 154, 15, 136, 157, 41, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (103531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 152, 19, 141, 174, 182, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (169947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 152, 19, 141, 18, 147, 196], ⟨areaIndex (6, 8, 9), true, ((mkRat (124481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [184, 44, 162, 15, 6, 158], ⟨areaIndex (2, 4, 6), true, ((mkRat (1453) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [184, 44, 162, 15, 11, 183, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (89711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [184, 44, 162, 15, 12, 146, 188], ⟨areaIndex (3, 6, 8), true, ((mkRat (177327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [184, 44, 162, 15, 141, 39, 191], ⟨areaIndex (3, 6, 9), true, ((mkRat (16897) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [184, 44, 162, 15, 157, 45, 189], ⟨areaIndex (6, 7, 8), true, ((mkRat (21047) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 190, 18, 15, 19, 173, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (99829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [58, 159, 26, 24, 30, 166, 183], ⟨areaIndex (4, 6, 7), true, ((mkRat (178753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 159, 26, 24, 31, 153, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (86229) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 159, 26, 24, 194, 168, 188], ⟨areaIndex (5, 6, 8), false, ((mkRat (9933) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [185, 44, 32, 155, 1, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (15441) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [185, 44, 32, 155, 178, 166, 167], ⟨areaIndex (2, 6, 7), true, ((mkRat (289991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [185, 44, 32, 155, 179, 153, 168], ⟨areaIndex (2, 6, 8), true, ((mkRat (56227) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 173, 152, 39, 26, 155, 156], ⟨areaIndex (1, 6, 9), true, ((mkRat (103751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [67, 173, 152, 39, 34, 158, 167], ⟨areaIndex (2, 5, 9), true, ((mkRat (29067) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [67, 173, 152, 39, 159, 199, 209], ⟨areaIndex (2, 6, 9), true, ((mkRat (34167) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [133, 204, 152, 202, 146, 206, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (74497) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 198, 43, 202, 169, 155, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (56353) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [176, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (100623) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [177, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (194809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [191, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (317143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [206, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (179229) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [209, 24, 156], ⟨areaIndex (1, 2, 7), true, ((mkRat (111447) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [213, 24, 211], ⟨areaIndex (1, 2, 9), true, ((mkRat (183793) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 151, 197], ⟨areaIndex (1, 3, 8), true, ((mkRat (382517) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (167497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 157, 11, 219, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (396233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [11, 18, 208, 157, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (25467) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [217, 10, 180, 9, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (312243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 1, 217, 218, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (63753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 218, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (24629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [216, 219, 223, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (12299) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [226, 15, 44, 9, 184], ⟨areaIndex (3, 4, 6), true, ((mkRat (199353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [199, 26, 230, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (99159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [209, 26, 200, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (7467) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [210, 26, 201, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (91461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 225, 11, 203, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (30723) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 199, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (87053) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [175, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (73563) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [203, 0, 234, 24, 18, 220, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (32189) 250000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [226, 24, 44, 176, 230, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (70887) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 175, 26, 10, 231, 195], ⟨areaIndex (0, 1, 6), true, ((mkRat (6717) 31250))⟩⟩,
    ⟨.relation (.six 2 4 0 3 7 8), [11, 229, 41, 6, 234, 216, 55], ⟨areaIndex (2, 4, 7), true, ((mkRat (161779) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [183, 193, 224, 34, 11, 235, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (96223) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [223, 193, 219, 34, 12, 235, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (47043) 250000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [176, 44, 26, 235, 24, 226, 185], ⟨areaIndex (2, 3, 6), true, ((mkRat (89767) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [176, 173, 35, 215, 220, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (29883) 200000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [223, 32, 31, 238, 222, 44, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (201131) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [5, 205, 216, 237, 6, 200, 53], ⟨areaIndex (2, 6, 7), true, ((mkRat (147151) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [5, 206, 216, 18, 6, 201, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (283513) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 203, 183, 18, 11, 206, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (102077) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [1, 46, 222, 19, 174, 228, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (15401) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 223, 19, 219, 228, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (155043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [233, 239, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (245433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 236], ⟨areaIndex (0, 4, 5), true, ((mkRat (166563) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [243, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (182767) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [199, 24, 231], ⟨areaIndex (1, 2, 4), true, ((mkRat (337459) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [246, 24, 232], ⟨areaIndex (1, 2, 7), true, ((mkRat (573977) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [247, 24, 233], ⟨areaIndex (1, 2, 8), true, ((mkRat (111887) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [238, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (163887) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [228, 227, 249], ⟨areaIndex (1, 3, 7), true, ((mkRat (5938) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 227, 197], ⟨areaIndex (1, 3, 8), true, ((mkRat (390453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 228, 250], ⟨areaIndex (3, 4, 7), true, ((mkRat (346559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 257, 10, 192, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (549759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 257, 10, 192, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (219333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 257, 10, 192, 9, 245], ⟨areaIndex (3, 4, 5), true, ((mkRat (317143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 257, 10, 192, 11, 258], ⟨areaIndex (3, 5, 7), true, ((mkRat (136179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 257, 10, 192, 12, 259], ⟨areaIndex (3, 5, 8), true, ((mkRat (136681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 257, 10, 192, 234, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (113589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [48, 26, 208, 239, 219, 31, 223], ⟨areaIndex (4, 6, 8), true, ((mkRat (172487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 235, 252, 193, 218, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (133441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [53, 263, 252, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (3013) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [53, 263, 252, 10, 50, 63, 31], ⟨areaIndex (1, 5, 8), false, ((mkRat (75613) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 263, 252, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (2823) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 228, 19, 218, 251, 259, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (174243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 228, 19, 218, 219, 223, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (1217) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 228, 19, 218, 18, 201, 203], ⟨areaIndex (6, 8, 9), true, ((mkRat (127283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [261, 44, 236, 15, 6, 235], ⟨areaIndex (2, 4, 6), true, ((mkRat (146853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [261, 44, 236, 15, 11, 260, 264], ⟨areaIndex (3, 6, 7), true, ((mkRat (181771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [261, 44, 236, 15, 12, 223, 265], ⟨areaIndex (3, 6, 8), true, ((mkRat (361013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [261, 44, 236, 15, 218, 39, 268], ⟨areaIndex (3, 6, 9), true, ((mkRat (68879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [261, 44, 236, 15, 234, 45, 266], ⟨areaIndex (6, 7, 8), true, ((mkRat (6671) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 267, 18, 15, 19, 250, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (5009) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 243, 26, 24, 31, 229, 223], ⟨areaIndex (4, 6, 8), true, ((mkRat (88181) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 243, 26, 24, 270, 242, 265], ⟨areaIndex (5, 6, 8), false, ((mkRat (98917) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [262, 44, 32, 231, 1, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (77309) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [262, 44, 32, 231, 255, 240, 241], ⟨areaIndex (2, 6, 7), true, ((mkRat (301129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [262, 44, 32, 231, 256, 229, 242], ⟨areaIndex (2, 6, 8), true, ((mkRat (11687) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [262, 44, 32, 231, 221, 244, 212], ⟨areaIndex (2, 6, 9), true, ((mkRat (2759) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 250, 228, 39, 26, 231, 232], ⟨areaIndex (1, 6, 9), true, ((mkRat (106131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 280, 228, 278, 34, 37, 241], ⟨areaIndex (2, 5, 9), true, ((mkRat (58897) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 274, 43, 278, 245, 231, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (11701) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [253, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (101609) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [254, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (102147) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 283, 239], ⟨areaIndex (0, 1, 3), true, ((mkRat (694489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [268, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (319441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [281, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (181181) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [284, 24, 232], ⟨areaIndex (1, 2, 7), true, ((mkRat (145201) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [286, 24, 287], ⟨areaIndex (1, 2, 9), true, ((mkRat (375707) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 227, 272], ⟨areaIndex (1, 3, 8), true, ((mkRat (394749) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (541) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 252, 292, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (30281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [11, 18, 283, 234, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (4057) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [291, 10, 257, 9, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (39681) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 292, 291, 293, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (65531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 293, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (4937) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [290, 294, 298, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (311183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [301, 15, 44, 9, 261], ⟨areaIndex (3, 4, 6), true, ((mkRat (25249) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [275, 26, 305, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (20073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [284, 26, 276, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (191231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [285, 26, 277, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (23491) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 300, 11, 279, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (155919) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 275, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (174349) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [252, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (147321) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [279, 0, 309, 24, 18, 295, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (66103) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [301, 24, 44, 253, 305, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (143623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 252, 26, 10, 306, 271], ⟨areaIndex (0, 1, 6), true, ((mkRat (215797) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 7 8), [11, 304, 41, 6, 309, 290, 55], ⟨areaIndex (2, 4, 7), true, ((mkRat (327061) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [260, 269, 248, 34, 11, 310, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (38837) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [298, 269, 294, 34, 12, 310, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (189051) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [253, 44, 26, 310, 24, 301, 262], ⟨areaIndex (2, 3, 6), true, ((mkRat (181759) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [253, 250, 35, 289, 295, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (77407) 500000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [298, 32, 31, 313, 297, 44, 282], ⟨areaIndex (1, 3, 4), true, ((mkRat (3219) 15625))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 279, 260, 18, 11, 281, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (83137) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [292, 46, 297, 19, 251, 303, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (78451) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 298, 19, 294, 303, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (38959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 283, 314], ⟨areaIndex (0, 1, 3), true, ((mkRat (347671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [308, 314, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (19869) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 311], ⟨areaIndex (0, 4, 5), true, ((mkRat (333321) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [318, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (367759) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [284, 24, 307], ⟨areaIndex (1, 2, 7), true, ((mkRat (7317) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [285, 24, 308], ⟨areaIndex (1, 2, 8), true, ((mkRat (573103) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [313, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (329623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [303, 302, 322], ⟨areaIndex (1, 3, 7), true, ((mkRat (24169) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 302, 272], ⟨areaIndex (1, 3, 8), true, ((mkRat (79661) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 303, 323], ⟨areaIndex (3, 4, 7), true, ((mkRat (43447) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 330, 10, 299, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (547861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 330, 10, 299, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (438361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 330, 10, 299, 9, 320], ⟨areaIndex (3, 4, 5), true, ((mkRat (319293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 330, 10, 299, 11, 331], ⟨areaIndex (3, 5, 7), true, ((mkRat (274331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 330, 10, 299, 12, 332], ⟨areaIndex (3, 5, 8), true, ((mkRat (275449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 330, 10, 299, 309, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (28623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 310, 326, 269, 293, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (16739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [53, 336, 326, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (19287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [53, 336, 326, 10, 50, 63, 31], ⟨areaIndex (1, 5, 8), false, ((mkRat (378063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 336, 326, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (112881) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 303, 19, 293, 325, 332, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (175941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 303, 19, 293, 294, 298, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (153019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 303, 19, 293, 18, 277, 279], ⟨areaIndex (6, 8, 9), true, ((mkRat (128619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [334, 44, 311, 15, 6, 310], ⟨areaIndex (2, 4, 6), true, ((mkRat (147403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [334, 44, 311, 15, 9, 336], ⟨areaIndex (3, 4, 6), true, ((mkRat (40601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [334, 44, 311, 15, 11, 333, 337], ⟨areaIndex (3, 6, 7), true, ((mkRat (182633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [334, 44, 311, 15, 12, 298, 338], ⟨areaIndex (3, 6, 8), true, ((mkRat (45419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [334, 44, 311, 15, 293, 39, 340], ⟨areaIndex (3, 6, 9), true, ((mkRat (138383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [334, 44, 311, 15, 309, 45, 339], ⟨areaIndex (6, 7, 8), true, ((mkRat (1677) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 281, 18, 15, 19, 323, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (6267) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 318, 26, 24, 31, 304, 298], ⟨areaIndex (4, 6, 8), true, ((mkRat (177611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 318, 26, 24, 342, 317, 338], ⟨areaIndex (5, 6, 8), false, ((mkRat (395123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [335, 44, 32, 306, 324, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (193517) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [335, 44, 32, 306, 328, 315, 316], ⟨areaIndex (2, 6, 7), true, ((mkRat (76341) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [335, 44, 32, 306, 329, 304, 317], ⟨areaIndex (2, 6, 8), true, ((mkRat (296439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [335, 44, 32, 306, 296, 319, 288], ⟨areaIndex (2, 6, 9), true, ((mkRat (36073) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 323, 303, 39, 26, 306, 307], ⟨areaIndex (1, 6, 9), true, ((mkRat (53449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 353, 303, 351, 34, 37, 316], ⟨areaIndex (2, 5, 9), true, ((mkRat (59171) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 346, 43, 351, 320, 306, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (118493) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [327, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (40891) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 356, 314], ⟨areaIndex (0, 1, 3), true, ((mkRat (695831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [340, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (39989) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [354, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (363611) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [357, 24, 307], ⟨areaIndex (1, 2, 7), true, ((mkRat (117919) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [359, 24, 360], ⟨areaIndex (1, 2, 9), true, ((mkRat (380263) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 302, 344], ⟨areaIndex (1, 3, 8), true, ((mkRat (400003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 345], ⟨areaIndex (3, 4, 8), true, ((mkRat (339019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 326, 364, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (60709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 364, 320, 365, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (65921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 365, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (49393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [363, 321, 333, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (16463) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [363, 366, 370, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (312519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [347, 26, 348, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (20163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [357, 26, 349, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (96473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [358, 26, 350, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (189827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 312, 11, 352, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (19633) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 347, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (34887) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [326, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (147353) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [352, 0, 379, 24, 18, 367, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (133539) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [336, 24, 44, 327, 348, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (2257) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 326, 26, 10, 376, 343], ⟨areaIndex (0, 1, 6), true, ((mkRat (215977) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [333, 341, 321, 34, 11, 380, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (48761) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [370, 341, 366, 34, 12, 380, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (94661) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [327, 44, 26, 380, 24, 336, 335], ⟨areaIndex (2, 3, 6), true, ((mkRat (182767) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [327, 323, 35, 362, 367, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (156841) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [370, 32, 31, 383, 369, 44, 355], ⟨areaIndex (1, 3, 4), true, ((mkRat (103971) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 352, 333, 18, 11, 354, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (83633) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [364, 46, 369, 19, 325, 373, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (6327) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 370, 19, 366, 373, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (15607) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 356, 384], ⟨areaIndex (0, 1, 3), true, ((mkRat (696011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [378, 384, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (124701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 381], ⟨areaIndex (0, 4, 5), true, ((mkRat (333353) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [387, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (368767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [357, 24, 377], ⟨areaIndex (1, 2, 7), true, ((mkRat (59131) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [358, 24, 378], ⟨areaIndex (1, 2, 8), true, ((mkRat (289633) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [383, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (20653) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [373, 372, 391], ⟨areaIndex (1, 3, 7), true, ((mkRat (388803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 372, 344], ⟨areaIndex (1, 3, 8), true, ((mkRat (400783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 373, 392], ⟨areaIndex (3, 4, 7), true, ((mkRat (21741) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 399, 10, 371, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (547013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 399, 10, 371, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (17529) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 399, 10, 371, 9, 389], ⟨areaIndex (3, 4, 5), true, ((mkRat (80057) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 399, 10, 371, 11, 400], ⟨areaIndex (3, 5, 7), true, ((mkRat (275127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 399, 10, 371, 12, 401], ⟨areaIndex (3, 5, 8), true, ((mkRat (276281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 399, 10, 371, 379, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (57469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 380, 395, 341, 365, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (67009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [53, 405, 395, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (48219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 405, 395, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (564373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 373, 19, 365, 394, 401, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (176493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 373, 19, 365, 366, 370, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (30657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 373, 19, 365, 18, 350, 352], ⟨areaIndex (6, 8, 9), true, ((mkRat (129121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [403, 44, 381, 15, 6, 380], ⟨areaIndex (2, 4, 6), true, ((mkRat (73823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [403, 44, 381, 15, 9, 405], ⟨areaIndex (3, 4, 6), true, ((mkRat (101739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [403, 44, 381, 15, 11, 402, 406], ⟨areaIndex (3, 6, 7), true, ((mkRat (91483) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [403, 44, 381, 15, 12, 370, 407], ⟨areaIndex (3, 6, 8), true, ((mkRat (364199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [403, 44, 381, 15, 365, 39, 409], ⟨areaIndex (3, 6, 9), true, ((mkRat (138551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [403, 44, 381, 15, 379, 45, 408], ⟨areaIndex (6, 7, 8), true, ((mkRat (107621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 354, 18, 15, 19, 392, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (100299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 387, 26, 24, 31, 375, 370], ⟨areaIndex (4, 6, 8), true, ((mkRat (89009) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 387, 26, 24, 342, 386, 407], ⟨areaIndex (5, 6, 8), false, ((mkRat (197461) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [404, 44, 32, 376, 393, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (387267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [404, 44, 32, 376, 397, 374, 385], ⟨areaIndex (2, 6, 7), true, ((mkRat (153811) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [404, 44, 32, 376, 398, 375, 386], ⟨areaIndex (2, 6, 8), true, ((mkRat (14911) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [404, 44, 32, 376, 368, 388, 361], ⟨areaIndex (2, 6, 9), true, ((mkRat (182097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 392, 373, 39, 26, 376, 377], ⟨areaIndex (1, 6, 9), true, ((mkRat (53593) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 421, 373, 419, 34, 37, 385], ⟨areaIndex (2, 5, 9), true, ((mkRat (29647) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 414, 43, 419, 389, 376, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (59537) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [396, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (41003) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 424, 384], ⟨areaIndex (0, 1, 3), true, ((mkRat (174061) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [409, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (160009) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [422, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (182009) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [425, 24, 377], ⟨areaIndex (1, 2, 7), true, ((mkRat (18549) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [427, 24, 428], ⟨areaIndex (1, 2, 9), true, ((mkRat (382283) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 372, 412], ⟨areaIndex (1, 3, 8), true, ((mkRat (80267) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 413], ⟨areaIndex (3, 4, 8), true, ((mkRat (67857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 395, 432, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (242997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [402, 432, 389, 11, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (195061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 432, 389, 433, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (33131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 433, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (24699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [431, 390, 402, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (82551) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [431, 434, 438, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (62599) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [415, 26, 416, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (101021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [425, 26, 417, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (193787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [426, 26, 418, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (23823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 382, 11, 420, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (19707) 125000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 415, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (174473) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [395, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (73679) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [420, 0, 448, 24, 18, 435, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (67081) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [405, 24, 44, 396, 416, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (3621) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 395, 26, 10, 445, 411], ⟨areaIndex (0, 1, 6), true, ((mkRat (216029) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [402, 410, 390, 34, 11, 449, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (195331) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [438, 410, 434, 34, 12, 449, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (94707) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [396, 44, 26, 449, 24, 405, 404], ⟨areaIndex (2, 3, 6), true, ((mkRat (45811) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [396, 392, 35, 430, 435, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (15769) 100000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [438, 32, 31, 452, 437, 44, 423], ⟨areaIndex (1, 3, 4), true, ((mkRat (52129) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 420, 402, 18, 11, 422, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (52389) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 438, 19, 434, 442, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (78071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 424, 453], ⟨areaIndex (0, 1, 3), true, ((mkRat (87037) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [447, 453, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (499613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 450], ⟨areaIndex (0, 4, 5), true, ((mkRat (166679) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [456, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (92311) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [425, 24, 446], ⟨areaIndex (1, 2, 7), true, ((mkRat (594409) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [426, 24, 447], ⟨areaIndex (1, 2, 8), true, ((mkRat (145451) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [452, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (8271) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 441, 412], ⟨areaIndex (1, 3, 8), true, ((mkRat (402017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 442, 460], ⟨areaIndex (3, 4, 7), true, ((mkRat (173969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 467, 10, 439, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (546611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 467, 10, 439, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (5477) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 467, 10, 439, 9, 458], ⟨areaIndex (3, 4, 5), true, ((mkRat (1002) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 467, 10, 439, 11, 440], ⟨areaIndex (3, 5, 7), true, ((mkRat (17221) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 467, 10, 439, 12, 468], ⟨areaIndex (3, 5, 8), true, ((mkRat (138341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 467, 10, 439, 448, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (115167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 449, 463, 410, 433, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (67023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [53, 472, 463, 10, 50, 63, 31], ⟨areaIndex (1, 5, 8), false, ((mkRat (6049) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 472, 463, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (35273) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 442, 19, 433, 462, 468, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (35347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 442, 19, 433, 434, 438, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (19171) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 442, 19, 433, 18, 418, 420], ⟨areaIndex (6, 8, 9), true, ((mkRat (129333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [470, 44, 450, 15, 6, 449], ⟨areaIndex (2, 4, 6), true, ((mkRat (147761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [470, 44, 450, 15, 9, 472], ⟨areaIndex (3, 4, 6), true, ((mkRat (101849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [470, 44, 450, 15, 11, 469, 473], ⟨areaIndex (3, 6, 7), true, ((mkRat (366251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [470, 44, 450, 15, 12, 438, 474], ⟨areaIndex (3, 6, 8), true, ((mkRat (4557) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [470, 44, 450, 15, 433, 39, 476], ⟨areaIndex (3, 6, 9), true, ((mkRat (8663) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [470, 44, 450, 15, 448, 45, 475], ⟨areaIndex (6, 7, 8), true, ((mkRat (26943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 422, 18, 15, 19, 460, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (100307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 456, 26, 24, 31, 444, 438], ⟨areaIndex (4, 6, 8), true, ((mkRat (89077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 456, 26, 24, 477, 455, 474], ⟨areaIndex (5, 6, 8), false, ((mkRat (394831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [471, 44, 32, 445, 461, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (387371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [471, 44, 32, 445, 465, 443, 454], ⟨areaIndex (2, 6, 7), true, ((mkRat (154331) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [471, 44, 32, 445, 466, 444, 455], ⟨areaIndex (2, 6, 8), true, ((mkRat (298929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [471, 44, 32, 445, 436, 457, 429], ⟨areaIndex (2, 6, 9), true, ((mkRat (182857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 460, 442, 39, 26, 445, 446], ⟨areaIndex (1, 6, 9), true, ((mkRat (4293) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 488, 442, 486, 34, 37, 454], ⟨areaIndex (2, 5, 9), true, ((mkRat (118671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 481, 43, 486, 458, 445, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (119271) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [464, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (1283) 6250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 491, 453], ⟨areaIndex (0, 1, 3), true, ((mkRat (1741) 2500))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [476, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (160023) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [489, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (182077) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [492, 24, 446], ⟨areaIndex (1, 2, 7), true, ((mkRat (595449) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [494, 24, 495], ⟨areaIndex (1, 2, 9), true, ((mkRat (191591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 441, 479], ⟨areaIndex (1, 3, 8), true, ((mkRat (402259) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 480], ⟨areaIndex (3, 4, 8), true, ((mkRat (42421) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 463, 499, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (243053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [469, 499, 458, 11, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (390637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 499, 458, 500, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (13273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 500, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (98799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [498, 459, 469, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (33057) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [498, 501, 505, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (313179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [482, 26, 483, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (50559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [492, 26, 484, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (97089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [493, 26, 485, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (190891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 451, 11, 487, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (157951) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 482, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (174491) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [463, 24, 44, 0, 15, 23, 59], ⟨areaIndex (0, 5, 6), true, ((mkRat (147359) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [487, 0, 515, 24, 18, 502, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (26893) 200000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [472, 24, 44, 464, 483, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (7251) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 463, 26, 10, 512, 478], ⟨areaIndex (0, 1, 6), true, ((mkRat (13503) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [469, 410, 459, 34, 11, 516, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (195441) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [505, 410, 501, 34, 12, 516, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (23681) 125000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [464, 44, 26, 516, 24, 472, 471], ⟨areaIndex (2, 3, 6), true, ((mkRat (22933) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [464, 460, 35, 497, 502, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (31613) 200000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [505, 32, 31, 519, 504, 44, 490], ⟨areaIndex (1, 3, 4), true, ((mkRat (52211) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 487, 469, 18, 11, 489, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (26219) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 505, 19, 501, 509, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (31233) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [464, 51, 48], ⟨areaIndex (0, 1, 2), false, ((mkRat (893229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 491, 520], ⟨areaIndex (0, 1, 3), true, ((mkRat (696419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [514, 520, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (499939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [37, 410, 517], ⟨areaIndex (0, 2, 6), true, ((mkRat (336797) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [44, 15, 517], ⟨areaIndex (0, 4, 5), true, ((mkRat (333359) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [523, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (46183) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [492, 24, 513], ⟨areaIndex (1, 2, 7), true, ((mkRat (1862) 3125))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [493, 24, 514], ⟨areaIndex (1, 2, 8), true, ((mkRat (29141) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [519, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (16551) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 508, 479], ⟨areaIndex (1, 3, 8), true, ((mkRat (80493) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 509, 527], ⟨areaIndex (3, 4, 7), true, ((mkRat (86991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 536, 10, 506, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (273213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 536, 10, 506, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (438131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 536, 10, 506, 9, 525], ⟨areaIndex (3, 4, 5), true, ((mkRat (64167) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 536, 10, 506, 11, 507], ⟨areaIndex (3, 5, 7), true, ((mkRat (55143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 536, 10, 506, 12, 537], ⟨areaIndex (3, 5, 8), true, ((mkRat (55371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 536, 10, 506, 515, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (1441) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 516, 532, 410, 500, 36, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (26811) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [53, 541, 532, 10, 53], ⟨areaIndex (3, 4, 5), false, ((mkRat (564367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 509, 19, 500, 530, 537, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (88413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 509, 19, 500, 501, 505, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (76697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 509, 19, 500, 18, 485, 487], ⟨areaIndex (6, 8, 9), true, ((mkRat (129433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [539, 44, 517, 15, 6, 516], ⟨areaIndex (2, 4, 6), true, ((mkRat (73907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [539, 44, 517, 15, 9, 541], ⟨areaIndex (3, 4, 6), true, ((mkRat (1019) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [539, 44, 517, 15, 11, 538, 542], ⟨areaIndex (3, 6, 7), true, ((mkRat (366389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [539, 44, 517, 15, 12, 505, 543], ⟨areaIndex (3, 6, 8), true, ((mkRat (36471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [539, 44, 517, 15, 500, 39, 545], ⟨areaIndex (3, 6, 9), true, ((mkRat (138629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [539, 44, 517, 15, 515, 45, 544], ⟨areaIndex (6, 7, 8), true, ((mkRat (53923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 489, 18, 15, 19, 527, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (10031) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [58, 523, 26, 24, 528, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (62131) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 523, 26, 24, 31, 511, 505], ⟨areaIndex (4, 6, 8), true, ((mkRat (89101) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 523, 26, 24, 477, 522, 543], ⟨areaIndex (5, 6, 8), false, ((mkRat (197397) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [540, 44, 32, 512, 529, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (387417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [540, 44, 32, 512, 534, 510, 521], ⟨areaIndex (2, 6, 7), true, ((mkRat (61823) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [540, 44, 32, 512, 535, 511, 522], ⟨areaIndex (2, 6, 8), true, ((mkRat (299211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [540, 44, 32, 512, 503, 524, 496], ⟨areaIndex (2, 6, 9), true, ((mkRat (183179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 527, 509, 39, 26, 512, 513], ⟨areaIndex (1, 6, 9), true, ((mkRat (107389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 556, 509, 554, 34, 37, 521], ⟨areaIndex (2, 5, 9), true, ((mkRat (59351) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 549, 43, 554, 525, 512, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (119377) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [533, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (205403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 560, 520], ⟨areaIndex (0, 1, 3), true, ((mkRat (139293) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [545, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (64011) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [558, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (182101) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [561, 24, 513], ⟨areaIndex (1, 2, 7), true, ((mkRat (596293) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [563, 24, 564], ⟨areaIndex (1, 2, 9), true, ((mkRat (23973) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 508, 547], ⟨areaIndex (1, 3, 8), true, ((mkRat (100639) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 548], ⟨areaIndex (3, 4, 8), true, ((mkRat (169697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 532, 568, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (60769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [538, 568, 525, 11, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (390907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 568, 525, 569, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (33211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 569, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (247) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [567, 526, 538, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (330721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [567, 570, 574, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (78313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [550, 26, 551, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (50581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [561, 26, 552, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (48587) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [562, 26, 553, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (23877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 518, 11, 555, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (31619) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 550, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (174499) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [555, 0, 584, 24, 18, 571, 60], ⟨areaIndex (0, 6, 7), true, ((mkRat (67303) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [541, 24, 44, 533, 551, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (145103) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 532, 26, 10, 581, 546], ⟨areaIndex (0, 1, 6), true, ((mkRat (43211) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [538, 410, 526, 34, 11, 585, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (97743) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [574, 410, 570, 34, 12, 585, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (9473) 50000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [533, 44, 26, 585, 24, 541, 540], ⟨areaIndex (2, 3, 6), true, ((mkRat (91783) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [533, 527, 35, 566, 571, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (19779) 125000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [574, 32, 31, 587, 573, 44, 559], ⟨areaIndex (1, 3, 4), true, ((mkRat (208959) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 555, 538, 18, 11, 558, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (419673) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 574, 19, 570, 578, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (156173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [533, 51, 48], ⟨areaIndex (0, 1, 2), false, ((mkRat (893009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 560, 588], ⟨areaIndex (0, 1, 3), true, ((mkRat (87059) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [583, 588, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (500071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [591, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (184783) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [561, 24, 582], ⟨areaIndex (1, 2, 7), true, ((mkRat (596463) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [562, 24, 583], ⟨areaIndex (1, 2, 8), true, ((mkRat (583227) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [587, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (331103) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 577, 547], ⟨areaIndex (1, 3, 8), true, ((mkRat (40267) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 578, 595], ⟨areaIndex (3, 4, 7), true, ((mkRat (347973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 602, 10, 575, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (546341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 602, 10, 575, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (438117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 602, 10, 575, 9, 593], ⟨areaIndex (3, 4, 5), true, ((mkRat (320921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 602, 10, 575, 11, 576], ⟨areaIndex (3, 5, 7), true, ((mkRat (1379) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 602, 10, 575, 12, 603], ⟨areaIndex (3, 5, 8), true, ((mkRat (138467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [48, 602, 10, 575, 584, 33, 41], ⟨areaIndex (5, 7, 8), true, ((mkRat (23067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [557, 37, 517, 410, 569, 36, 554], ⟨areaIndex (3, 5, 9), true, ((mkRat (33517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 578, 19, 569, 598, 603, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (88433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 578, 19, 569, 570, 574, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (153403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 578, 19, 569, 18, 553, 555], ⟨areaIndex (6, 8, 9), true, ((mkRat (129479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [605, 44, 517, 15, 6, 585], ⟨areaIndex (2, 4, 6), true, ((mkRat (73919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [605, 44, 517, 15, 9, 607], ⟨areaIndex (3, 4, 6), true, ((mkRat (203847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [605, 44, 517, 15, 11, 604, 608], ⟨areaIndex (3, 6, 7), true, ((mkRat (366453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [605, 44, 517, 15, 12, 574, 609], ⟨areaIndex (3, 6, 8), true, ((mkRat (14591) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [605, 44, 517, 15, 569, 39, 611], ⟨areaIndex (3, 6, 9), true, ((mkRat (1733) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [605, 44, 517, 15, 584, 45, 610], ⟨areaIndex (6, 7, 8), true, ((mkRat (53941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 558, 18, 15, 19, 595, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (100311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 2, true⟩, [58, 591, 26, 24, 596, 51], ⟨areaIndex (0, 2, 6), false, ((mkRat (62117) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 591, 26, 24, 31, 580, 574], ⟨areaIndex (4, 6, 8), true, ((mkRat (8911) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 5, 8, true⟩, [58, 591, 26, 24, 477, 590, 609], ⟨areaIndex (5, 6, 8), false, ((mkRat (394777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [606, 44, 32, 581, 597, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (193719) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [606, 44, 32, 581, 600, 579, 589], ⟨areaIndex (2, 6, 7), true, ((mkRat (77327) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [606, 44, 32, 581, 601, 580, 590], ⟨areaIndex (2, 6, 8), true, ((mkRat (299323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [606, 44, 32, 581, 572, 592, 565], ⟨areaIndex (2, 6, 9), true, ((mkRat (45829) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 595, 578, 39, 26, 581, 582], ⟨areaIndex (1, 6, 9), true, ((mkRat (53709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 621, 578, 619, 34, 37, 589], ⟨areaIndex (2, 5, 9), true, ((mkRat (29679) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [134, 614, 43, 619, 593, 581, 31], ⟨areaIndex (1, 4, 9), true, ((mkRat (59709) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [599, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (205459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 625, 588], ⟨areaIndex (0, 1, 3), true, ((mkRat (696493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [611, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (80017) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [623, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (18211) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [626, 24, 582], ⟨areaIndex (1, 2, 7), true, ((mkRat (37291) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [628, 24, 629], ⟨areaIndex (1, 2, 9), true, ((mkRat (191867) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 577, 612], ⟨areaIndex (1, 3, 8), true, ((mkRat (40271) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 613], ⟨areaIndex (3, 4, 8), true, ((mkRat (339403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 532, 633, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (48617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [604, 633, 593, 11, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (97751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 633, 593, 634, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (132887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 634, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (98801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [632, 594, 604, 6, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (165393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [632, 635, 639, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (313283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [615, 26, 616, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (101183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [626, 26, 617, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (97211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [627, 26, 618, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (191067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [41, 586, 11, 620, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (39541) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 615, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (174503) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [607, 24, 44, 599, 616, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (72571) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 532, 26, 10, 646, 546], ⟨areaIndex (0, 1, 6), true, ((mkRat (216059) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [604, 410, 594, 34, 11, 650, 53], ⟨areaIndex (2, 5, 7), true, ((mkRat (39101) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [639, 410, 635, 34, 12, 650, 53], ⟨areaIndex (2, 5, 8), true, ((mkRat (94733) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [649, 39, 46, 9, 19, 639, 67], ⟨areaIndex (0, 8, 9), true, ((mkRat (22511) 125000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [599, 44, 26, 650, 24, 607, 606], ⟨areaIndex (2, 3, 6), true, ((mkRat (183613) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [599, 595, 35, 631, 636, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (4947) 31250))⟩⟩,
    ⟨.relation (.six 5 6 1 3 4 8), [639, 32, 31, 651, 638, 44, 624], ⟨areaIndex (1, 3, 4), true, ((mkRat (26127) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 620, 604, 18, 11, 623, 134], ⟨areaIndex (0, 4, 7), true, ((mkRat (104937) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 639, 19, 635, 643, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (9761) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 625, 652], ⟨areaIndex (0, 1, 3), true, ((mkRat (696497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [648, 652, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (250063) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [656, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (369613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [626, 24, 647], ⟨areaIndex (1, 2, 7), true, ((mkRat (59673) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [627, 24, 648], ⟨areaIndex (1, 2, 8), true, ((mkRat (58339) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [651, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (165571) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 642, 612], ⟨areaIndex (1, 3, 8), true, ((mkRat (402753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 643, 660], ⟨areaIndex (3, 4, 7), true, ((mkRat (347977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 666, 10, 640, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (546301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 666, 10, 640, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (438111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [48, 666, 10, 640, 9, 658], ⟨areaIndex (3, 4, 5), true, ((mkRat (160481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 666, 10, 640, 11, 641], ⟨areaIndex (3, 5, 7), true, ((mkRat (137919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 8, false⟩, [48, 666, 10, 640, 12, 667], ⟨areaIndex (3, 5, 8), true, ((mkRat (27697) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [622, 37, 517, 410, 634, 36, 619], ⟨areaIndex (3, 5, 9), true, ((mkRat (134081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 643, 19, 634, 662, 667, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (88441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 643, 19, 634, 635, 639, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (153407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 643, 19, 634, 18, 618, 620], ⟨areaIndex (6, 8, 9), true, ((mkRat (259) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [669, 44, 517, 15, 6, 650], ⟨areaIndex (2, 4, 6), true, ((mkRat (2957) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [669, 44, 517, 15, 9, 671], ⟨areaIndex (3, 4, 6), true, ((mkRat (203869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [669, 44, 517, 15, 11, 668, 672], ⟨areaIndex (3, 6, 7), true, ((mkRat (183241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 8, false⟩, [669, 44, 517, 15, 12, 639, 673], ⟨areaIndex (3, 6, 8), true, ((mkRat (91201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [669, 44, 517, 15, 634, 39, 674], ⟨areaIndex (3, 6, 9), true, ((mkRat (17331) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 656, 26, 24, 31, 645, 639], ⟨areaIndex (4, 6, 8), true, ((mkRat (44557) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [670, 44, 32, 646, 661, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (387447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 7, false⟩, [670, 44, 32, 646, 664, 644, 653], ⟨areaIndex (2, 6, 7), true, ((mkRat (309391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 8, false⟩, [670, 44, 32, 646, 665, 645, 654], ⟨areaIndex (2, 6, 8), true, ((mkRat (299369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 2, 9, false⟩, [670, 44, 32, 646, 637, 657, 630], ⟨areaIndex (2, 6, 9), true, ((mkRat (11461) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [67, 660, 643, 39, 26, 646, 647], ⟨areaIndex (1, 6, 9), true, ((mkRat (10743) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 621, 643, 682, 34, 37, 653], ⟨areaIndex (2, 5, 9), true, ((mkRat (59361) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (7660473039) 15625000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (8519063343) 15625000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [663, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (102743) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [26, 684, 652], ⟨areaIndex (0, 1, 3), true, ((mkRat (348253) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [689, 410, 17], ⟨areaIndex (0, 2, 9), true, ((mkRat (963) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [674, 10, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (320081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [683, 15, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (91057) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [687, 24, 688], ⟨areaIndex (1, 2, 9), true, ((mkRat (191903) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 642, 675], ⟨areaIndex (1, 3, 8), true, ((mkRat (402769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 43, 676], ⟨areaIndex (3, 4, 8), true, ((mkRat (339407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [10, 2, 532, 691, 53], ⟨areaIndex (0, 1, 5), true, ((mkRat (24309) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [668, 691, 658, 11, 53], ⟨areaIndex (1, 3, 7), true, ((mkRat (391051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [41, 693, 43, 11, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (49401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [690, 694, 697, 6, 53], ⟨areaIndex (2, 4, 8), true, ((mkRat (313297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [678, 26, 679, 24, 71], ⟨areaIndex (1, 4, 6), true, ((mkRat (12649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [685, 26, 680, 24, 71], ⟨areaIndex (1, 6, 7), true, ((mkRat (97227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [686, 26, 681, 24, 71], ⟨areaIndex (1, 6, 8), true, ((mkRat (11943) 62500))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [44, 5, 37, 9, 678, 10, 132], ⟨areaIndex (2, 4, 5), true, ((mkRat (21813) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [18, 695, 677, 0, 655, 24, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (126573) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [671, 24, 44, 663, 679, 23, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (145159) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 32, 532, 26, 10, 702, 546], ⟨areaIndex (0, 1, 6), true, ((mkRat (10803) 50000))⟩⟩,
    ⟨.relation (.six 4 5 1 2 3 6), [663, 44, 26, 705, 24, 671, 670], ⟨areaIndex (2, 3, 6), true, ((mkRat (91817) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [668, 517, 659, 707, 11, 44, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (44601) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [691, 46, 696, 19, 662, 700, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (15887) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 46, 697, 19, 694, 700, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (78089) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [26, 684, 708], ⟨areaIndex (0, 1, 3), true, ((mkRat (696507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [704, 708, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (125037) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [688, 708, 706], ⟨areaIndex (0, 1, 9), true, ((mkRat (450063) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [709, 24, 26], ⟨areaIndex (1, 2, 3), true, ((mkRat (184817) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [685, 24, 703], ⟨areaIndex (1, 2, 7), true, ((mkRat (119369) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [707, 26, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (331159) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [44, 702, 32], ⟨areaIndex (1, 4, 5), true, ((mkRat (35899) 125000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [32, 703, 710], ⟨areaIndex (1, 5, 7), true, ((mkRat (232929) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 700, 712], ⟨areaIndex (3, 4, 7), true, ((mkRat (17399) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [48, 718, 10, 698, 2, 53], ⟨areaIndex (0, 4, 5), false, ((mkRat (136571) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, false⟩, [48, 718, 10, 698, 49, 61], ⟨areaIndex (1, 4, 5), false, ((mkRat (109527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, false⟩, [48, 718, 10, 698, 11, 699], ⟨areaIndex (3, 5, 7), true, ((mkRat (55171) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 700, 19, 693, 694, 697, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (2397) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [722, 44, 517, 15, 11, 721, 724], ⟨areaIndex (3, 6, 7), true, ((mkRat (11453) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [58, 709, 26, 24, 31, 701, 697], ⟨areaIndex (4, 6, 8), true, ((mkRat (178231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [723, 44, 32, 702, 713, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (387451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [67, 712, 700, 39, 718, 719, 720], ⟨areaIndex (1, 5, 9), true, ((mkRat (160141) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 713 (0, 1, 3) false, [((mkRat (-696507) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 714 (0, 1, 8) false, [((mkRat (-125037) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 716 (1, 2, 3) true, [((mkRat (-184817) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 717 (1, 2, 7) true, [((mkRat (-119369) 200000), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 45 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (1, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 31 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 724 (3, 5, 7) false, [((mkRat (-55171) 200000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 719 (1, 4, 5) false, [((mkRat (-35899) 125000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 726 (3, 6, 7) false, [((mkRat (-11453) 31250), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 727 (4, 6, 8) true, [((mkRat (-178231) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 708 (0, 1, 6) false, [((mkRat (-10803) 50000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 46 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 725 (4, 8, 9) false, [((mkRat (-2397) 15625), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 39 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 715 (0, 1, 9) false, [((mkRat (-450063) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 712 (4, 7, 9) false, [((mkRat (-78089) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 532 (0, 4, 5) false, [((mkRat (-333359) 1000000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 26 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 728 (0, 3, 6) true, [((mkRat (-387451) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 693 (0, 3, 9) true, [((mkRat (-320081) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 711 (1, 7, 9) false, [((mkRat (-15887) 100000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 718 (1, 3, 5) false, [((mkRat (-331159) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 729 (1, 5, 9) true, [((mkRat (-160141) 500000), []), (-1, [0, 4]), (1, [0, 12]), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 697 (3, 4, 8) false, [((mkRat (-1339407) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 531 (0, 2, 6) true, [((mkRat (-336797) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 692 (0, 2, 9) true, [((mkRat (-963) 3125), []), (1, [1, 13])]⟩,
    ⟨.endpoint 44 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 705 (2, 4, 5) true, [((mkRat (-21813) 125000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 695 (1, 2, 9) true, [((mkRat (-191903) 500000), []), (-1, [0, 1]), (1, [0, 12]), (1, [1, 13])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 37 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩],
    [⟨0, 2, true, ((mkRat (771) 8000))⟩,
    ⟨1, 2, false, ((mkRat (308163) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (37633) 50000))⟩,
    ⟨2, 0, true, ((mkRat (696507) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (518303) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (771) 8000))⟩,
    ⟨5, 1, false, ((mkRat (90641) 100000))⟩,
    ⟨5, 2, true, ((mkRat (1674) 15625))⟩,
    ⟨6, 8, true, ((mkRat (616077) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (879913) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (220327) 250000))⟩,
    ⟨9, 11, true, ((mkRat (203173) 250000))⟩,
    ⟨10, 0, false, ((mkRat (120301) 125000))⟩,
    ⟨11, 4, false, ((mkRat (43181) 62500))⟩,
    ⟨11, 5, false, ((mkRat (30841) 62500))⟩,
    ⟨12, 4, false, ((mkRat (321839) 500000))⟩,
    ⟨13, 3, true, ((mkRat (161043) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (467043) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (526597) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (760087) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (224499) 1000000))⟩,
    ⟨17, 8, true, ((mkRat (632919) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (786599) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (465719) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (181639) 500000))⟩,
    ⟨20, 12, true, ((mkRat (233821) 500000))⟩,
    ⟨21, 13, false, ((mkRat (770467) 1000000))⟩,
    ⟨22, 12, false, ((mkRat (861391) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (25993) 200000))⟩,
    ⟨24, 4, true, ((mkRat (22143) 62500))⟩,
    ⟨25, 7, false, ((mkRat (722531) 1000000))⟩,
    ⟨26, 7, true, ((mkRat (205751) 500000))⟩,
    ⟨27, 13, true, ((mkRat (185091) 500000))⟩,
    ⟨28, 13, false, ((mkRat (765613) 1000000))⟩,
    ⟨29, 5, false, ((mkRat (199729) 500000))⟩,
    ⟨30, 12, true, ((mkRat (93701) 200000))⟩,
    ⟨31, 3, false, ((mkRat (392961) 1000000))⟩,
    ⟨32, 12, true, ((mkRat (95547) 200000))⟩,
    ⟨33, 8, true, ((mkRat (339941) 500000))⟩,
    ⟨34, 10, false, ((mkRat (13748) 15625))⟩,
    ⟨35, 9, false, ((mkRat (870623) 1000000))⟩,
    ⟨35, 10, true, ((mkRat (537043) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (882037) 1000000))⟩,
    ⟨36, 8, true, ((mkRat (7029) 10000))⟩,
    ⟨37, 8, true, ((mkRat (746607) 1000000))⟩,
    ⟨1, 2, false, ((mkRat (29571) 125000))⟩,
    ⟨1, 9, true, ((mkRat (193497) 250000))⟩,
    ⟨5, 1, false, ((mkRat (408337) 500000))⟩,
    ⟨5, 2, true, ((mkRat (54133) 500000))⟩,
    ⟨7, 10, false, ((mkRat (87801) 100000))⟩,
    ⟨38, 10, true, ((mkRat (541657) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (870287) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (22901) 40000))⟩,
    ⟨8, 11, true, ((mkRat (882091) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (903791) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (596337) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (198917) 500000))⟩,
    ⟨13, 3, true, ((mkRat (93733) 500000))⟩,
    ⟨39, 7, true, ((mkRat (1031) 2500))⟩,
    ⟨14, 6, false, ((mkRat (64881) 125000))⟩,
    ⟨16, 6, true, ((mkRat (239059) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (252663) 500000))⟩,
    ⟨19, 13, true, ((mkRat (187421) 500000))⟩,
    ⟨40, 13, true, ((mkRat (75467) 200000))⟩,
    ⟨21, 13, false, ((mkRat (378523) 500000))⟩,
    ⟨22, 12, false, ((mkRat (8589) 10000))⟩,
    ⟨41, 6, false, ((mkRat (27311) 62500))⟩,
    ⟨23, 5, true, ((mkRat (131357) 1000000))⟩,
    ⟨24, 4, true, ((mkRat (357983) 1000000))⟩,
    ⟨25, 7, false, ((mkRat (325643) 500000))⟩,
    ⟨26, 7, true, ((mkRat (103333) 250000))⟩,
    ⟨28, 13, false, ((mkRat (727991) 1000000))⟩,
    ⟨42, 4, false, ((mkRat (586513) 1000000))⟩,
    ⟨29, 5, false, ((mkRat (166889) 500000))⟩,
    ⟨43, 12, true, ((mkRat (32133) 62500))⟩,
    ⟨31, 3, false, ((mkRat (392191) 1000000))⟩,
    ⟨44, 13, true, ((mkRat (377427) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (877957) 1000000))⟩,
    ⟨35, 9, false, ((mkRat (432657) 500000))⟩,
    ⟨35, 10, true, ((mkRat (149737) 250000))⟩,
    ⟨35, 11, true, ((mkRat (454337) 500000))⟩,
    ⟨37, 8, true, ((mkRat (381389) 500000))⟩,
    ⟨0, 2, true, ((mkRat (28469) 250000))⟩,
    ⟨1, 2, false, ((mkRat (224593) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (390431) 500000))⟩,
    ⟨5, 0, true, ((mkRat (698583) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (786453) 1000000))⟩,
    ⟨5, 2, true, ((mkRat (4191) 31250))⟩,
    ⟨7, 10, false, ((mkRat (872813) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (864303) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (38241) 62500))⟩,
    ⟨10, 0, false, ((mkRat (222321) 250000))⟩,
    ⟨11, 4, false, ((mkRat (565707) 1000000))⟩,
    ⟨13, 3, true, ((mkRat (205699) 1000000))⟩,
    ⟨39, 7, true, ((mkRat (53531) 125000))⟩,
    ⟨16, 6, true, ((mkRat (242959) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (562623) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (101253) 250000))⟩,
    ⟨22, 12, false, ((mkRat (170561) 200000))⟩,
    ⟨41, 6, false, ((mkRat (40151) 100000))⟩,
    ⟨23, 5, true, ((mkRat (141009) 1000000))⟩,
    ⟨24, 4, true, ((mkRat (90591) 250000))⟩,
    ⟨25, 7, false, ((mkRat (79349) 125000))⟩,
    ⟨28, 13, false, ((mkRat (17909) 25000))⟩,
    ⟨42, 4, false, ((mkRat (111271) 200000))⟩,
    ⟨29, 5, false, ((mkRat (63453) 200000))⟩,
    ⟨45, 4, false, ((mkRat (13861) 25000))⟩,
    ⟨31, 3, false, ((mkRat (374049) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (872637) 1000000))⟩,
    ⟨35, 9, false, ((mkRat (860557) 1000000))⟩,
    ⟨35, 10, true, ((mkRat (630089) 1000000))⟩,
    ⟨35, 11, true, ((mkRat (184061) 200000))⟩,
    ⟨37, 8, true, ((mkRat (781189) 1000000))⟩],
    [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (374049) 1000000)), ((mkRat (90591) 250000), (mkRat (13861) 25000)), ((mkRat (141009) 1000000), (mkRat (63453) 200000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (79349) 125000)), ((mkRat (781189) 1000000), 1), ((mkRat (390431) 500000), (mkRat (860557) 1000000)), ((mkRat (630089) 1000000), (mkRat (872637) 1000000)), ((mkRat (184061) 200000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (17909) 25000))]⟩⟩

def bittt_node_rpmmpmmppmmmmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-33807166457) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-42695593327) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-7366731459) 25000000000)),
    .box (0, 5, 8) true ((mkRat (-11325644643) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-29868616179) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-1708817469) 25000000000)),
    .box (1, 5, 7) true ((mkRat (-163848187329) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-32060834811) 100000000000)),
    .box (1, 5, 9) true ((mkRat (-25885385937) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-3491162553) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-94063362797) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (81981408417) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (-28515057817) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-109233028857) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (3072163353) 200000000000)),
    .box (2, 4, 6) true ((mkRat (2184946049) 125000000000)),
    .box (2, 4, 9) false ((mkRat (3550089447) 62500000000)),
    .box (2, 5, 6) false ((mkRat (16666646397) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-121271534421) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-21632208477) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-2968430163) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-66433210313) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-114304908969) 500000000000)),
    .box (2, 6, 9) false ((mkRat (-3455260239) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-240326446227) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-1076957213) 3906250000)),
    .box (3, 5, 9) false ((mkRat (-4981861037) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-264639552591) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (71432640713) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-119219102471) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-10707794791) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-71336518251) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-3461576231) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-25214746343) 1000000000000)),
    .box (5, 6, 8) false ((mkRat (-597315873) 200000000000)),
    .box (5, 6, 9) false ((mkRat (-6602371727) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (56460562783) 1000000000000)),
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .capacity ⟨(0, 2, 7), [5], 9, ((2, 7, 9), false)⟩ true ((mkRat (676787634321) 1000000000000)),
    .capacity ⟨(7, 8, 9), [], 2, ((2, 8, 9), false)⟩ true ((mkRat (29359621297) 125000000000)),
    .plucker ⟨7, 0, 2, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨8, 0, 2, 5, 9⟩ ((5, 8, 9), false)],
   .capacity (2, 3, 7) true [9] ((mkRat (15727334427) 62500000000))⟩

def bittt_node_rpmmpmmppmmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]

def bittt_node_rpmmpmmppmmmmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmmmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts0
theorem bittt_node_rpmmpmmppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts0 bittt_node_rpmmpmmppmmmmmStage0SignData1 = some bittt_node_rpmmpmmppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts1
theorem bittt_node_rpmmpmmppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts1 bittt_node_rpmmpmmppmmmmmStage0SignData2 = some bittt_node_rpmmpmmppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts2
theorem bittt_node_rpmmpmmppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts2 bittt_node_rpmmpmmppmmmmmStage0SignData3 = some bittt_node_rpmmpmmppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts3
theorem bittt_node_rpmmpmmppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts3 bittt_node_rpmmpmmppmmmmmStage0SignData4 = some bittt_node_rpmmpmmppmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts4
theorem bittt_node_rpmmpmmppmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts4 bittt_node_rpmmpmmppmmmmmStage0SignData5 = some bittt_node_rpmmpmmppmmmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0SignData6 : List SignStep := (bittt_node_rpmmpmmppmmmmmStage0.signs.drop 40).take 1
def bittt_node_rpmmpmmppmmmmmStage0Facts6 : List SFact := bittt_node_rpmmpmmppmmmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmStage0Facts5
theorem bittt_node_rpmmpmmppmmmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts5 bittt_node_rpmmpmmppmmmmmStage0SignData6 = some bittt_node_rpmmpmmppmmmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts0 bittt_node_rpmmpmmppmmmmmStage0.signs = some bittt_node_rpmmpmmppmmmmmStage0Facts6 := by
  let chunks := bittt_node_rpmmpmmppmmmmmStage0SignData1 ++ (bittt_node_rpmmpmmppmmmmmStage0SignData2 ++ (bittt_node_rpmmpmmppmmmmmStage0SignData3 ++ (bittt_node_rpmmpmmppmmmmmStage0SignData4 ++ (bittt_node_rpmmpmmppmmmmmStage0SignData5 ++ (bittt_node_rpmmpmmppmmmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts0 steps = some bittt_node_rpmmpmmppmmmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmStage0Signs5_checked (bittt_node_rpmmpmmppmmmmmStage0Signs6_checked))))))

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Seeds_checked : bittt_node_rpmmpmmppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmmStage0Seeds0_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds1_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds2_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds3_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds4_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds5_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds6_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds7_checked, bittt_node_rpmmpmmppmmmmmStage0Seeds8_checked]

def bittt_node_rpmmpmmppmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (59863399) 250000000))⟩,
    ⟨17, true, ((mkRat (6600287) 15625000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (280999559) 500000000))⟩,
    ⟨34, true, ((mkRat (876606532663) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (931169030841) 1000000000000))⟩,
    ⟨13, false, ((mkRat (964971) 1000000))⟩,
    ⟨14, false, ((mkRat (386217098127) 1000000000000))⟩,
    ⟨18, false, ((mkRat (850692379383) 1000000000000))⟩,
    ⟨23, false, ((mkRat (297501524271) 1000000000000))⟩,
    ⟨24, false, ((mkRat (964971) 1000000))⟩,
    ⟨34, false, ((mkRat (3870021639) 3906250000))⟩,
    ⟨37, false, ((mkRat (6429316029) 7812500000))⟩,
    ⟨38, false, ((mkRat (5965776801) 6250000000))⟩,
    ⟨47, false, ((mkRat (28985056319) 31250000000))⟩,
    ⟨48, false, ((mkRat (50224144357) 62500000000))⟩,
    ⟨123, false, ((mkRat (25462101) 50000000))⟩,
    ⟨124, false, ((mkRat (143261401) 250000000))⟩,
    ⟨128, false, ((mkRat (226773197) 250000000))⟩,
    ⟨134, false, ((mkRat (8519063343) 15625000000))⟩,
    ⟨137, false, ((mkRat (392633) 500000))⟩,
    ⟨138, false, ((mkRat (13014260247) 15625000000))⟩,
    ⟨158, false, ((mkRat (765443034161) 1000000000000))⟩,
    ⟨237, false, ((mkRat (18504195483) 62500000000))⟩,
    ⟨238, false, ((mkRat (37437807879) 100000000000))⟩,
    ⟨347, false, ((mkRat (22176304473) 31250000000))⟩,
    ⟨458, false, ((mkRat (343073817603) 500000000000))⟩,
    ⟨15, false, ((mkRat (592971) 1000000))⟩,
    ⟨39, false, ((mkRat (636953) 1000000))⟩,
    ⟨236, false, ((mkRat (323243) 1000000))⟩,
    ⟨58, true, ((mkRat (28727) 250000))⟩,
    ⟨16, true, ((mkRat (214699) 1000000))⟩,
    ⟨134, true, ((mkRat (16949) 125000))⟩,
    ⟨345, true, ((mkRat (266519) 1000000))⟩,
    ⟨139, true, ((mkRat (10333) 100000))⟩,
    ⟨234, true, ((mkRat (141569) 1000000))⟩,
    ⟨347, true, ((mkRat (288259) 1000000))⟩,
    ⟨379, true, ((mkRat (237) 2500))⟩,
    ⟨248, true, ((mkRat (117653) 500000))⟩,
    ⟨134, true, ((mkRat (14957) 100000))⟩,
    ⟨78, true, ((mkRat (66109) 500000))⟩,
    ⟨245, true, ((mkRat (138261) 1000000))⟩,
    ⟨236, true, ((mkRat (16781) 100000))⟩,
    ⟨18, true, ((mkRat (441633) 1000000))⟩,
    ⟨356, true, ((mkRat (118933) 1000000))⟩,
    ⟨56, true, ((mkRat (138537) 1000000))⟩,
    ⟨168, true, ((mkRat (151797) 1000000))⟩,
    ⟨138, true, ((mkRat (73683) 250000))⟩,
    ⟨189, true, ((mkRat (11571) 100000))⟩,
    ⟨258, true, ((mkRat (149231) 1000000))⟩,
    ⟨246, true, ((mkRat (10471) 100000))⟩,
    ⟨346, true, ((mkRat (41797) 250000))⟩,
    ⟨489, true, ((mkRat (95197) 1000000))⟩,
    ⟨468, true, ((mkRat (124571) 1000000))⟩,
    ⟨179, true, ((mkRat (70097) 500000))⟩,
    ⟨479, true, ((mkRat (1403) 10000))⟩,
    ⟨18, true, ((mkRat (57437) 125000))⟩,
    ⟨26, true, ((mkRat (324537) 1000000))⟩,
    ⟨47, true, ((mkRat (341913) 1000000))⟩,
    ⟨36, true, ((mkRat (35047) 100000))⟩,
    ⟨45, true, ((mkRat (324537) 1000000))⟩,
    ⟨48, true, ((mkRat (310571) 1000000))⟩,
    ⟨123, true, ((mkRat (35381) 100000))⟩,
    ⟨124, true, ((mkRat (29071) 100000))⟩,
    ⟨135, true, ((mkRat (304933) 1000000))⟩,
    ⟨137, true, ((mkRat (84581) 250000))⟩,
    ⟨138, true, ((mkRat (7801) 25000))⟩,
    ⟨347, true, ((mkRat (3281) 10000))⟩,
    ⟨348, true, ((mkRat (281197) 1000000))⟩,
    ⟨45, false, ((mkRat (573209) 1000000))⟩,
    ⟨145, false, ((mkRat (442429) 1000000))⟩,
    ⟨345, true, ((mkRat (9107) 31250))⟩,
    ⟨357, true, ((mkRat (251911) 1000000))⟩,
    ⟨358, true, ((mkRat (124689) 500000))⟩,
    ⟨578, true, ((mkRat (6587) 62500))⟩,
    ⟨26, false, ((mkRat (700441) 1000000))⟩,
    ⟨467, true, ((mkRat (169297) 1000000))⟩,
    ⟨468, true, ((mkRat (155841) 1000000))⟩,
    ⟨369, true, ((mkRat (113183) 1000000))⟩,
    ⟨359, true, ((mkRat (963) 8000))⟩,
    ⟨25, true, ((mkRat (9561) 100000))⟩,
    ⟨158, false, ((mkRat (189071) 250000))⟩,
    ⟨678, true, ((mkRat (49809) 500000))⟩,
    ⟨189, true, ((mkRat (159971) 1000000))⟩,
    ⟨489, true, ((mkRat (13933) 100000))⟩,
    ⟨689, true, ((mkRat (116263) 1000000))⟩,
    ⟨246, true, ((mkRat (135029) 1000000))⟩,
    ⟨367, true, ((mkRat (342051) 1000000))⟩,
    ⟨369, true, ((mkRat (63809) 500000))⟩,
    ⟨678, true, ((mkRat (101373) 1000000))⟩,
    ⟨36, false, ((mkRat (595533) 1000000))⟩,
    ⟨367, false, ((mkRat (276259) 500000))⟩,
    ⟨368, false, ((mkRat (597063) 1000000))⟩,
    ⟨568, false, ((mkRat (407257) 1000000))⟩,
    ⟨36, true, ((mkRat (24003) 62500))⟩,
    ⟨356, true, ((mkRat (31339) 250000))⟩,
    ⟨267, true, ((mkRat (263577) 1000000))⟩,
    ⟨234, true, ((mkRat (1967) 10000))⟩,
    ⟨134, true, ((mkRat (175993) 1000000))⟩,
    ⟨39, true, ((mkRat (2451) 8000))⟩,
    ⟨48, true, ((mkRat (341841) 1000000))⟩,
    ⟨124, true, ((mkRat (321029) 1000000))⟩,
    ⟨135, true, ((mkRat (77839) 250000))⟩,
    ⟨138, true, ((mkRat (356301) 1000000))⟩,
    ⟨348, true, ((mkRat (32533) 100000))⟩,
    ⟨368, true, ((mkRat (336881) 1000000))⟩,
    ⟨47, true, ((mkRat (73993) 200000))⟩,
    ⟨67, true, ((mkRat (60407) 500000))⟩,
    ⟨345, true, ((mkRat (59961) 200000))⟩,
    ⟨139, true, ((mkRat (11957) 100000))⟩,
    ⟨379, true, ((mkRat (97467) 1000000))⟩,
    ⟨248, true, ((mkRat (147881) 500000))⟩,
    ⟨346, true, ((mkRat (95433) 500000))⟩,
    ⟨146, true, ((mkRat (93763) 1000000))⟩,
    ⟨167, true, ((mkRat (43561) 250000))⟩,
    ⟨78, true, ((mkRat (73833) 500000))⟩,
    ⟨245, true, ((mkRat (86251) 500000))⟩,
    ⟨236, true, ((mkRat (43997) 250000))⟩,
    ⟨18, true, ((mkRat (115789) 250000))⟩,
    ⟨127, true, ((mkRat (258253) 500000))⟩,
    ⟨56, true, ((mkRat (145927) 1000000))⟩,
    ⟨67, true, ((mkRat (381) 3125))⟩,
    ⟨356, true, ((mkRat (137051) 1000000))⟩,
    ⟨168, true, ((mkRat (168271) 1000000))⟩,
    ⟨247, true, ((mkRat (78271) 250000))⟩,
    ⟨257, true, ((mkRat (187229) 1000000))⟩,
    ⟨258, true, ((mkRat (184321) 1000000))⟩,
    ⟨134, true, ((mkRat (186951) 1000000))⟩,
    ⟨267, true, ((mkRat (279703) 1000000))⟩,
    ⟨268, true, ((mkRat (269077) 1000000))⟩,
    ⟨179, true, ((mkRat (18703) 125000))⟩,
    ⟨479, true, ((mkRat (152011) 1000000))⟩,
    ⟨18, true, ((mkRat (47597) 100000))⟩,
    ⟨45, true, ((mkRat (331927) 1000000))⟩,
    ⟨123, true, ((mkRat (90497) 250000))⟩,
    ⟨124, true, ((mkRat (5028) 15625))⟩,
    ⟨127, true, ((mkRat (546947) 1000000))⟩,
    ⟨128, true, ((mkRat (132587) 250000))⟩,
    ⟨135, true, ((mkRat (323051) 1000000))⟩,
    ⟨137, true, ((mkRat (366661) 1000000))⟩,
    ⟨138, true, ((mkRat (372541) 1000000))⟩,
    ⟨347, true, ((mkRat (171239) 500000))⟩,
    ⟨45, false, ((mkRat (34663) 62500))⟩,
    ⟨145, false, ((mkRat (109861) 250000))⟩,
    ⟨345, true, ((mkRat (155743) 500000))⟩,
    ⟨357, true, ((mkRat (267673) 1000000))⟩,
    ⟨358, true, ((mkRat (268239) 1000000))⟩,
    ⟨578, true, ((mkRat (1113) 10000))⟩,
    ⟨468, true, ((mkRat (84337) 500000))⟩,
    ⟨359, true, ((mkRat (131143) 1000000))⟩,
    ⟨15, true, ((mkRat (241243) 1000000))⟩,
    ⟨25, true, ((mkRat (6019) 62500))⟩,
    ⟨158, false, ((mkRat (756151) 1000000))⟩,
    ⟨345, false, ((mkRat (565799) 1000000))⟩,
    ⟨678, true, ((mkRat (103531) 1000000))⟩,
    ⟨189, true, ((mkRat (169947) 1000000))⟩,
    ⟨689, true, ((mkRat (124481) 1000000))⟩,
    ⟨246, true, ((mkRat (1453) 10000))⟩,
    ⟨367, true, ((mkRat (89711) 250000))⟩,
    ⟨368, true, ((mkRat (177327) 500000))⟩,
    ⟨369, true, ((mkRat (16897) 125000))⟩,
    ⟨678, true, ((mkRat (21047) 200000))⟩,
    ⟨679, true, ((mkRat (99829) 1000000))⟩,
    ⟨467, true, ((mkRat (178753) 1000000))⟩,
    ⟨468, true, ((mkRat (86229) 500000))⟩,
    ⟨568, false, ((mkRat (9933) 25000))⟩,
    ⟨36, true, ((mkRat (15441) 40000))⟩,
    ⟨267, true, ((mkRat (289991) 1000000))⟩,
    ⟨268, true, ((mkRat (56227) 200000))⟩,
    ⟨169, true, ((mkRat (103751) 1000000))⟩,
    ⟨259, true, ((mkRat (29067) 250000))⟩,
    ⟨269, true, ((mkRat (34167) 200000))⟩,
    ⟨489, true, ((mkRat (74497) 500000))⟩,
    ⟨149, true, ((mkRat (56353) 500000))⟩,
    ⟨234, true, ((mkRat (100623) 500000))⟩,
    ⟨134, true, ((mkRat (194809) 1000000))⟩,
    ⟨39, true, ((mkRat (317143) 1000000))⟩,
    ⟨48, true, ((mkRat (179229) 500000))⟩,
    ⟨127, true, ((mkRat (111447) 200000))⟩,
    ⟨129, true, ((mkRat (183793) 500000))⟩,
    ⟨138, true, ((mkRat (382517) 1000000))⟩,
    ⟨348, true, ((mkRat (167497) 500000))⟩,
    ⟨47, true, ((mkRat (396233) 1000000))⟩,
    ⟨67, true, ((mkRat (25467) 200000))⟩,
    ⟨345, true, ((mkRat (312243) 1000000))⟩,
    ⟨139, true, ((mkRat (63753) 500000))⟩,
    ⟨379, true, ((mkRat (24629) 250000))⟩,
    ⟨248, true, ((mkRat (12299) 40000))⟩,
    ⟨346, true, ((mkRat (199353) 1000000))⟩,
    ⟨146, true, ((mkRat (99159) 1000000))⟩,
    ⟨167, true, ((mkRat (7467) 40000))⟩,
    ⟨168, true, ((mkRat (91461) 500000))⟩,
    ⟨78, true, ((mkRat (30723) 200000))⟩,
    ⟨245, true, ((mkRat (87053) 500000))⟩,
    ⟨56, true, ((mkRat (73563) 500000))⟩,
    ⟨67, true, ((mkRat (32189) 250000))⟩,
    ⟨356, true, ((mkRat (70887) 500000))⟩,
    ⟨16, true, ((mkRat (6717) 31250))⟩,
    ⟨247, true, ((mkRat (161779) 500000))⟩,
    ⟨257, true, ((mkRat (96223) 500000))⟩,
    ⟨258, true, ((mkRat (47043) 250000))⟩,
    ⟨236, true, ((mkRat (89767) 500000))⟩,
    ⟨249, true, ((mkRat (29883) 200000))⟩,
    ⟨134, true, ((mkRat (201131) 1000000))⟩,
    ⟨267, true, ((mkRat (147151) 500000))⟩,
    ⟨268, true, ((mkRat (283513) 1000000))⟩,
    ⟨47, true, ((mkRat (102077) 250000))⟩,
    ⟨179, true, ((mkRat (15401) 100000))⟩,
    ⟨479, true, ((mkRat (155043) 1000000))⟩,
    ⟨18, true, ((mkRat (245433) 500000))⟩,
    ⟨45, true, ((mkRat (166563) 500000))⟩,
    ⟨123, true, ((mkRat (182767) 500000))⟩,
    ⟨124, true, ((mkRat (337459) 1000000))⟩,
    ⟨127, true, ((mkRat (573977) 1000000))⟩,
    ⟨128, true, ((mkRat (111887) 200000))⟩,
    ⟨135, true, ((mkRat (163887) 500000))⟩,
    ⟨137, true, ((mkRat (5938) 15625))⟩,
    ⟨138, true, ((mkRat (390453) 1000000))⟩,
    ⟨347, true, ((mkRat (346559) 1000000))⟩,
    ⟨45, false, ((mkRat (549759) 1000000))⟩,
    ⟨145, false, ((mkRat (219333) 500000))⟩,
    ⟨345, true, ((mkRat (317143) 1000000))⟩,
    ⟨357, true, ((mkRat (136179) 500000))⟩,
    ⟨358, true, ((mkRat (136681) 500000))⟩,
    ⟨578, true, ((mkRat (113589) 1000000))⟩,
    ⟨468, true, ((mkRat (172487) 1000000))⟩,
    ⟨359, true, ((mkRat (133441) 1000000))⟩,
    ⟨25, true, ((mkRat (3013) 31250))⟩,
    ⟨158, false, ((mkRat (75613) 100000))⟩,
    ⟨345, false, ((mkRat (2823) 5000))⟩,
    ⟨189, true, ((mkRat (174243) 1000000))⟩,
    ⟨489, true, ((mkRat (1217) 8000))⟩,
    ⟨689, true, ((mkRat (127283) 1000000))⟩,
    ⟨246, true, ((mkRat (146853) 1000000))⟩,
    ⟨367, true, ((mkRat (181771) 500000))⟩,
    ⟨368, true, ((mkRat (361013) 1000000))⟩,
    ⟨369, true, ((mkRat (68879) 500000))⟩,
    ⟨678, true, ((mkRat (6671) 62500))⟩,
    ⟨679, true, ((mkRat (5009) 50000))⟩,
    ⟨468, true, ((mkRat (88181) 500000))⟩,
    ⟨568, false, ((mkRat (98917) 250000))⟩,
    ⟨36, true, ((mkRat (77309) 200000))⟩,
    ⟨267, true, ((mkRat (301129) 1000000))⟩,
    ⟨268, true, ((mkRat (11687) 40000))⟩,
    ⟨269, true, ((mkRat (2759) 15625))⟩,
    ⟨169, true, ((mkRat (106131) 1000000))⟩,
    ⟨259, true, ((mkRat (58897) 500000))⟩,
    ⟨149, true, ((mkRat (11701) 100000))⟩,
    ⟨234, true, ((mkRat (101609) 500000))⟩,
    ⟨134, true, ((mkRat (102147) 500000))⟩,
    ⟨13, true, ((mkRat (694489) 1000000))⟩,
    ⟨39, true, ((mkRat (319441) 1000000))⟩,
    ⟨48, true, ((mkRat (181181) 500000))⟩,
    ⟨127, true, ((mkRat (145201) 250000))⟩,
    ⟨129, true, ((mkRat (375707) 1000000))⟩,
    ⟨138, true, ((mkRat (394749) 1000000))⟩,
    ⟨348, true, ((mkRat (541) 1600))⟩,
    ⟨15, true, ((mkRat (30281) 125000))⟩,
    ⟨67, true, ((mkRat (4057) 31250))⟩,
    ⟨345, true, ((mkRat (39681) 125000))⟩,
    ⟨139, true, ((mkRat (65531) 500000))⟩,
    ⟨379, true, ((mkRat (4937) 50000))⟩,
    ⟨248, true, ((mkRat (311183) 1000000))⟩,
    ⟨346, true, ((mkRat (25249) 125000))⟩,
    ⟨146, true, ((mkRat (20073) 200000))⟩,
    ⟨167, true, ((mkRat (191231) 1000000))⟩,
    ⟨168, true, ((mkRat (23491) 125000))⟩,
    ⟨78, true, ((mkRat (155919) 1000000))⟩,
    ⟨245, true, ((mkRat (174349) 1000000))⟩,
    ⟨56, true, ((mkRat (147321) 1000000))⟩,
    ⟨67, true, ((mkRat (66103) 500000))⟩,
    ⟨356, true, ((mkRat (143623) 1000000))⟩,
    ⟨16, true, ((mkRat (215797) 1000000))⟩,
    ⟨247, true, ((mkRat (327061) 1000000))⟩,
    ⟨257, true, ((mkRat (38837) 200000))⟩,
    ⟨258, true, ((mkRat (189051) 1000000))⟩,
    ⟨236, true, ((mkRat (181759) 1000000))⟩,
    ⟨249, true, ((mkRat (77407) 500000))⟩,
    ⟨134, true, ((mkRat (3219) 15625))⟩,
    ⟨47, true, ((mkRat (83137) 200000))⟩,
    ⟨179, true, ((mkRat (78451) 500000))⟩,
    ⟨479, true, ((mkRat (38959) 250000))⟩,
    ⟨13, true, ((mkRat (347671) 500000))⟩,
    ⟨18, true, ((mkRat (19869) 40000))⟩,
    ⟨45, true, ((mkRat (333321) 1000000))⟩,
    ⟨123, true, ((mkRat (367759) 1000000))⟩,
    ⟨127, true, ((mkRat (7317) 12500))⟩,
    ⟨128, true, ((mkRat (573103) 1000000))⟩,
    ⟨135, true, ((mkRat (329623) 1000000))⟩,
    ⟨137, true, ((mkRat (24169) 62500))⟩,
    ⟨138, true, ((mkRat (79661) 200000))⟩,
    ⟨347, true, ((mkRat (43447) 125000))⟩,
    ⟨45, false, ((mkRat (547861) 1000000))⟩,
    ⟨145, false, ((mkRat (438361) 1000000))⟩,
    ⟨345, true, ((mkRat (319293) 1000000))⟩,
    ⟨357, true, ((mkRat (274331) 1000000))⟩,
    ⟨358, true, ((mkRat (275449) 1000000))⟩,
    ⟨578, true, ((mkRat (28623) 250000))⟩,
    ⟨359, true, ((mkRat (16739) 125000))⟩,
    ⟨25, true, ((mkRat (19287) 200000))⟩,
    ⟨158, false, ((mkRat (378063) 500000))⟩,
    ⟨345, false, ((mkRat (112881) 200000))⟩,
    ⟨189, true, ((mkRat (175941) 1000000))⟩,
    ⟨489, true, ((mkRat (153019) 1000000))⟩,
    ⟨689, true, ((mkRat (128619) 1000000))⟩,
    ⟨246, true, ((mkRat (147403) 1000000))⟩,
    ⟨346, true, ((mkRat (40601) 200000))⟩,
    ⟨367, true, ((mkRat (182633) 500000))⟩,
    ⟨368, true, ((mkRat (45419) 125000))⟩,
    ⟨369, true, ((mkRat (138383) 1000000))⟩,
    ⟨678, true, ((mkRat (1677) 15625))⟩,
    ⟨679, true, ((mkRat (6267) 62500))⟩,
    ⟨468, true, ((mkRat (177611) 1000000))⟩,
    ⟨568, false, ((mkRat (395123) 1000000))⟩,
    ⟨36, true, ((mkRat (193517) 500000))⟩,
    ⟨267, true, ((mkRat (76341) 250000))⟩,
    ⟨268, true, ((mkRat (296439) 1000000))⟩,
    ⟨269, true, ((mkRat (36073) 200000))⟩,
    ⟨169, true, ((mkRat (53449) 500000))⟩,
    ⟨259, true, ((mkRat (59171) 500000))⟩,
    ⟨149, true, ((mkRat (118493) 1000000))⟩,
    ⟨234, true, ((mkRat (40891) 200000))⟩,
    ⟨13, true, ((mkRat (695831) 1000000))⟩,
    ⟨39, true, ((mkRat (39989) 125000))⟩,
    ⟨48, true, ((mkRat (363611) 1000000))⟩,
    ⟨127, true, ((mkRat (117919) 200000))⟩,
    ⟨129, true, ((mkRat (380263) 1000000))⟩,
    ⟨138, true, ((mkRat (400003) 1000000))⟩,
    ⟨348, true, ((mkRat (339019) 1000000))⟩,
    ⟨15, true, ((mkRat (60709) 250000))⟩,
    ⟨139, true, ((mkRat (65921) 500000))⟩,
    ⟨379, true, ((mkRat (49393) 500000))⟩,
    ⟨247, true, ((mkRat (16463) 50000))⟩,
    ⟨248, true, ((mkRat (312519) 1000000))⟩,
    ⟨146, true, ((mkRat (20163) 200000))⟩,
    ⟨167, true, ((mkRat (96473) 500000))⟩,
    ⟨168, true, ((mkRat (189827) 1000000))⟩,
    ⟨78, true, ((mkRat (19633) 125000))⟩,
    ⟨245, true, ((mkRat (34887) 200000))⟩,
    ⟨56, true, ((mkRat (147353) 1000000))⟩,
    ⟨67, true, ((mkRat (133539) 1000000))⟩,
    ⟨356, true, ((mkRat (2257) 15625))⟩,
    ⟨16, true, ((mkRat (215977) 1000000))⟩,
    ⟨257, true, ((mkRat (48761) 250000))⟩,
    ⟨258, true, ((mkRat (94661) 500000))⟩,
    ⟨236, true, ((mkRat (182767) 1000000))⟩,
    ⟨249, true, ((mkRat (156841) 1000000))⟩,
    ⟨134, true, ((mkRat (103971) 500000))⟩,
    ⟨47, true, ((mkRat (83633) 200000))⟩,
    ⟨179, true, ((mkRat (6327) 40000))⟩,
    ⟨479, true, ((mkRat (15607) 100000))⟩,
    ⟨13, true, ((mkRat (696011) 1000000))⟩,
    ⟨18, true, ((mkRat (124701) 250000))⟩,
    ⟨45, true, ((mkRat (333353) 1000000))⟩,
    ⟨123, true, ((mkRat (368767) 1000000))⟩,
    ⟨127, true, ((mkRat (59131) 100000))⟩,
    ⟨128, true, ((mkRat (289633) 500000))⟩,
    ⟨135, true, ((mkRat (20653) 62500))⟩,
    ⟨137, true, ((mkRat (388803) 1000000))⟩,
    ⟨138, true, ((mkRat (400783) 1000000))⟩,
    ⟨347, true, ((mkRat (21741) 62500))⟩,
    ⟨45, false, ((mkRat (547013) 1000000))⟩,
    ⟨145, false, ((mkRat (17529) 40000))⟩,
    ⟨345, true, ((mkRat (80057) 250000))⟩,
    ⟨357, true, ((mkRat (275127) 1000000))⟩,
    ⟨358, true, ((mkRat (276281) 1000000))⟩,
    ⟨578, true, ((mkRat (57469) 500000))⟩,
    ⟨359, true, ((mkRat (67009) 500000))⟩,
    ⟨25, true, ((mkRat (48219) 500000))⟩,
    ⟨345, false, ((mkRat (564373) 1000000))⟩,
    ⟨189, true, ((mkRat (176493) 1000000))⟩,
    ⟨489, true, ((mkRat (30657) 200000))⟩,
    ⟨689, true, ((mkRat (129121) 1000000))⟩,
    ⟨246, true, ((mkRat (73823) 500000))⟩,
    ⟨346, true, ((mkRat (101739) 500000))⟩,
    ⟨367, true, ((mkRat (91483) 250000))⟩,
    ⟨368, true, ((mkRat (364199) 1000000))⟩,
    ⟨369, true, ((mkRat (138551) 1000000))⟩,
    ⟨678, true, ((mkRat (107621) 1000000))⟩,
    ⟨679, true, ((mkRat (100299) 1000000))⟩,
    ⟨468, true, ((mkRat (89009) 500000))⟩,
    ⟨568, false, ((mkRat (197461) 500000))⟩,
    ⟨36, true, ((mkRat (387267) 1000000))⟩,
    ⟨267, true, ((mkRat (153811) 500000))⟩,
    ⟨268, true, ((mkRat (14911) 50000))⟩,
    ⟨269, true, ((mkRat (182097) 1000000))⟩,
    ⟨169, true, ((mkRat (53593) 500000))⟩,
    ⟨259, true, ((mkRat (29647) 250000))⟩,
    ⟨149, true, ((mkRat (59537) 500000))⟩,
    ⟨234, true, ((mkRat (41003) 200000))⟩,
    ⟨13, true, ((mkRat (174061) 250000))⟩,
    ⟨39, true, ((mkRat (160009) 500000))⟩,
    ⟨48, true, ((mkRat (182009) 500000))⟩,
    ⟨127, true, ((mkRat (18549) 31250))⟩,
    ⟨129, true, ((mkRat (382283) 1000000))⟩,
    ⟨138, true, ((mkRat (80267) 200000))⟩,
    ⟨348, true, ((mkRat (67857) 200000))⟩,
    ⟨15, true, ((mkRat (242997) 1000000))⟩,
    ⟨137, true, ((mkRat (195061) 500000))⟩,
    ⟨139, true, ((mkRat (33131) 250000))⟩,
    ⟨379, true, ((mkRat (24699) 250000))⟩,
    ⟨247, true, ((mkRat (82551) 250000))⟩,
    ⟨248, true, ((mkRat (62599) 200000))⟩,
    ⟨146, true, ((mkRat (101021) 1000000))⟩,
    ⟨167, true, ((mkRat (193787) 1000000))⟩,
    ⟨168, true, ((mkRat (23823) 125000))⟩,
    ⟨78, true, ((mkRat (19707) 125000))⟩,
    ⟨245, true, ((mkRat (174473) 1000000))⟩,
    ⟨56, true, ((mkRat (73679) 500000))⟩,
    ⟨67, true, ((mkRat (67081) 500000))⟩,
    ⟨356, true, ((mkRat (3621) 25000))⟩,
    ⟨16, true, ((mkRat (216029) 1000000))⟩,
    ⟨257, true, ((mkRat (195331) 1000000))⟩,
    ⟨258, true, ((mkRat (94707) 500000))⟩,
    ⟨236, true, ((mkRat (45811) 250000))⟩,
    ⟨249, true, ((mkRat (15769) 100000))⟩,
    ⟨134, true, ((mkRat (52129) 250000))⟩,
    ⟨47, true, ((mkRat (52389) 125000))⟩,
    ⟨479, true, ((mkRat (78071) 500000))⟩,
    ⟨13, true, ((mkRat (87037) 125000))⟩,
    ⟨18, true, ((mkRat (499613) 1000000))⟩,
    ⟨45, true, ((mkRat (166679) 500000))⟩,
    ⟨123, true, ((mkRat (92311) 250000))⟩,
    ⟨127, true, ((mkRat (594409) 1000000))⟩,
    ⟨128, true, ((mkRat (145451) 250000))⟩,
    ⟨135, true, ((mkRat (8271) 25000))⟩,
    ⟨138, true, ((mkRat (402017) 1000000))⟩,
    ⟨347, true, ((mkRat (173969) 500000))⟩,
    ⟨45, false, ((mkRat (546611) 1000000))⟩,
    ⟨145, false, ((mkRat (5477) 12500))⟩,
    ⟨345, true, ((mkRat (1002) 3125))⟩,
    ⟨357, true, ((mkRat (17221) 62500))⟩,
    ⟨358, true, ((mkRat (138341) 500000))⟩,
    ⟨578, true, ((mkRat (115167) 1000000))⟩,
    ⟨359, true, ((mkRat (67023) 500000))⟩,
    ⟨158, false, ((mkRat (6049) 8000))⟩,
    ⟨345, false, ((mkRat (35273) 62500))⟩,
    ⟨189, true, ((mkRat (35347) 200000))⟩,
    ⟨489, true, ((mkRat (19171) 125000))⟩,
    ⟨689, true, ((mkRat (129333) 1000000))⟩,
    ⟨246, true, ((mkRat (147761) 1000000))⟩,
    ⟨346, true, ((mkRat (101849) 500000))⟩,
    ⟨367, true, ((mkRat (366251) 1000000))⟩,
    ⟨368, true, ((mkRat (4557) 12500))⟩,
    ⟨369, true, ((mkRat (8663) 62500))⟩,
    ⟨678, true, ((mkRat (26943) 250000))⟩,
    ⟨679, true, ((mkRat (100307) 1000000))⟩,
    ⟨468, true, ((mkRat (89077) 500000))⟩,
    ⟨568, false, ((mkRat (394831) 1000000))⟩,
    ⟨36, true, ((mkRat (387371) 1000000))⟩,
    ⟨267, true, ((mkRat (154331) 500000))⟩,
    ⟨268, true, ((mkRat (298929) 1000000))⟩,
    ⟨269, true, ((mkRat (182857) 1000000))⟩,
    ⟨169, true, ((mkRat (4293) 40000))⟩,
    ⟨259, true, ((mkRat (118671) 1000000))⟩,
    ⟨149, true, ((mkRat (119271) 1000000))⟩,
    ⟨234, true, ((mkRat (1283) 6250))⟩,
    ⟨13, true, ((mkRat (1741) 2500))⟩,
    ⟨39, true, ((mkRat (160023) 500000))⟩,
    ⟨48, true, ((mkRat (182077) 500000))⟩,
    ⟨127, true, ((mkRat (595449) 1000000))⟩,
    ⟨129, true, ((mkRat (191591) 500000))⟩,
    ⟨138, true, ((mkRat (402259) 1000000))⟩,
    ⟨348, true, ((mkRat (42421) 125000))⟩,
    ⟨15, true, ((mkRat (243053) 1000000))⟩,
    ⟨137, true, ((mkRat (390637) 1000000))⟩,
    ⟨139, true, ((mkRat (13273) 100000))⟩,
    ⟨379, true, ((mkRat (98799) 1000000))⟩,
    ⟨247, true, ((mkRat (33057) 100000))⟩,
    ⟨248, true, ((mkRat (313179) 1000000))⟩,
    ⟨146, true, ((mkRat (50559) 500000))⟩,
    ⟨167, true, ((mkRat (97089) 500000))⟩,
    ⟨168, true, ((mkRat (190891) 1000000))⟩,
    ⟨78, true, ((mkRat (157951) 1000000))⟩,
    ⟨245, true, ((mkRat (174491) 1000000))⟩,
    ⟨56, true, ((mkRat (147359) 1000000))⟩,
    ⟨67, true, ((mkRat (26893) 200000))⟩,
    ⟨356, true, ((mkRat (7251) 50000))⟩,
    ⟨16, true, ((mkRat (13503) 62500))⟩,
    ⟨257, true, ((mkRat (195441) 1000000))⟩,
    ⟨258, true, ((mkRat (23681) 125000))⟩,
    ⟨236, true, ((mkRat (22933) 125000))⟩,
    ⟨249, true, ((mkRat (31613) 200000))⟩,
    ⟨134, true, ((mkRat (52211) 250000))⟩,
    ⟨47, true, ((mkRat (26219) 62500))⟩,
    ⟨479, true, ((mkRat (31233) 200000))⟩,
    ⟨12, false, ((mkRat (893229) 1000000))⟩,
    ⟨13, true, ((mkRat (696419) 1000000))⟩,
    ⟨18, true, ((mkRat (499939) 1000000))⟩,
    ⟨26, true, ((mkRat (336797) 1000000))⟩,
    ⟨45, true, ((mkRat (333359) 1000000))⟩,
    ⟨123, true, ((mkRat (46183) 125000))⟩,
    ⟨127, true, ((mkRat (1862) 3125))⟩,
    ⟨128, true, ((mkRat (29141) 50000))⟩,
    ⟨135, true, ((mkRat (16551) 50000))⟩,
    ⟨138, true, ((mkRat (80493) 200000))⟩,
    ⟨347, true, ((mkRat (86991) 250000))⟩,
    ⟨45, false, ((mkRat (273213) 500000))⟩,
    ⟨145, false, ((mkRat (438131) 1000000))⟩,
    ⟨345, true, ((mkRat (64167) 200000))⟩,
    ⟨357, true, ((mkRat (55143) 200000))⟩,
    ⟨358, true, ((mkRat (55371) 200000))⟩,
    ⟨578, true, ((mkRat (1441) 12500))⟩,
    ⟨359, true, ((mkRat (26811) 200000))⟩,
    ⟨345, false, ((mkRat (564367) 1000000))⟩,
    ⟨189, true, ((mkRat (88413) 500000))⟩,
    ⟨489, true, ((mkRat (76697) 500000))⟩,
    ⟨689, true, ((mkRat (129433) 1000000))⟩,
    ⟨246, true, ((mkRat (73907) 500000))⟩,
    ⟨346, true, ((mkRat (1019) 5000))⟩,
    ⟨367, true, ((mkRat (366389) 1000000))⟩,
    ⟨368, true, ((mkRat (36471) 100000))⟩,
    ⟨369, true, ((mkRat (138629) 1000000))⟩,
    ⟨678, true, ((mkRat (53923) 500000))⟩,
    ⟨679, true, ((mkRat (10031) 100000))⟩,
    ⟨26, false, ((mkRat (62131) 100000))⟩,
    ⟨468, true, ((mkRat (89101) 500000))⟩,
    ⟨568, false, ((mkRat (197397) 500000))⟩,
    ⟨36, true, ((mkRat (387417) 1000000))⟩,
    ⟨267, true, ((mkRat (61823) 200000))⟩,
    ⟨268, true, ((mkRat (299211) 1000000))⟩,
    ⟨269, true, ((mkRat (183179) 1000000))⟩,
    ⟨169, true, ((mkRat (107389) 1000000))⟩,
    ⟨259, true, ((mkRat (59351) 500000))⟩,
    ⟨149, true, ((mkRat (119377) 1000000))⟩,
    ⟨234, true, ((mkRat (205403) 1000000))⟩,
    ⟨13, true, ((mkRat (139293) 200000))⟩,
    ⟨39, true, ((mkRat (64011) 200000))⟩,
    ⟨48, true, ((mkRat (182101) 500000))⟩,
    ⟨127, true, ((mkRat (596293) 1000000))⟩,
    ⟨129, true, ((mkRat (23973) 62500))⟩,
    ⟨138, true, ((mkRat (100639) 250000))⟩,
    ⟨348, true, ((mkRat (169697) 500000))⟩,
    ⟨15, true, ((mkRat (60769) 250000))⟩,
    ⟨137, true, ((mkRat (390907) 1000000))⟩,
    ⟨139, true, ((mkRat (33211) 250000))⟩,
    ⟨379, true, ((mkRat (247) 2500))⟩,
    ⟨247, true, ((mkRat (330721) 1000000))⟩,
    ⟨248, true, ((mkRat (78313) 250000))⟩,
    ⟨146, true, ((mkRat (50581) 500000))⟩,
    ⟨167, true, ((mkRat (48587) 250000))⟩,
    ⟨168, true, ((mkRat (23877) 125000))⟩,
    ⟨78, true, ((mkRat (31619) 200000))⟩,
    ⟨245, true, ((mkRat (174499) 1000000))⟩,
    ⟨67, true, ((mkRat (67303) 500000))⟩,
    ⟨356, true, ((mkRat (145103) 1000000))⟩,
    ⟨16, true, ((mkRat (43211) 200000))⟩,
    ⟨257, true, ((mkRat (97743) 500000))⟩,
    ⟨258, true, ((mkRat (9473) 50000))⟩,
    ⟨236, true, ((mkRat (91783) 500000))⟩,
    ⟨249, true, ((mkRat (19779) 125000))⟩,
    ⟨134, true, ((mkRat (208959) 1000000))⟩,
    ⟨47, true, ((mkRat (419673) 1000000))⟩,
    ⟨479, true, ((mkRat (156173) 1000000))⟩,
    ⟨12, false, ((mkRat (893009) 1000000))⟩,
    ⟨13, true, ((mkRat (87059) 125000))⟩,
    ⟨18, true, ((mkRat (500071) 1000000))⟩,
    ⟨123, true, ((mkRat (184783) 500000))⟩,
    ⟨127, true, ((mkRat (596463) 1000000))⟩,
    ⟨128, true, ((mkRat (583227) 1000000))⟩,
    ⟨135, true, ((mkRat (331103) 1000000))⟩,
    ⟨138, true, ((mkRat (40267) 100000))⟩,
    ⟨347, true, ((mkRat (347973) 1000000))⟩,
    ⟨45, false, ((mkRat (546341) 1000000))⟩,
    ⟨145, false, ((mkRat (438117) 1000000))⟩,
    ⟨345, true, ((mkRat (320921) 1000000))⟩,
    ⟨357, true, ((mkRat (1379) 5000))⟩,
    ⟨358, true, ((mkRat (138467) 500000))⟩,
    ⟨578, true, ((mkRat (23067) 200000))⟩,
    ⟨359, true, ((mkRat (33517) 250000))⟩,
    ⟨189, true, ((mkRat (88433) 500000))⟩,
    ⟨489, true, ((mkRat (153403) 1000000))⟩,
    ⟨689, true, ((mkRat (129479) 1000000))⟩,
    ⟨246, true, ((mkRat (73919) 500000))⟩,
    ⟨346, true, ((mkRat (203847) 1000000))⟩,
    ⟨367, true, ((mkRat (366453) 1000000))⟩,
    ⟨368, true, ((mkRat (14591) 40000))⟩,
    ⟨369, true, ((mkRat (1733) 12500))⟩,
    ⟨678, true, ((mkRat (53941) 500000))⟩,
    ⟨679, true, ((mkRat (100311) 1000000))⟩,
    ⟨26, false, ((mkRat (62117) 100000))⟩,
    ⟨468, true, ((mkRat (8911) 50000))⟩,
    ⟨568, false, ((mkRat (394777) 1000000))⟩,
    ⟨36, true, ((mkRat (193719) 500000))⟩,
    ⟨267, true, ((mkRat (77327) 250000))⟩,
    ⟨268, true, ((mkRat (299323) 1000000))⟩,
    ⟨269, true, ((mkRat (45829) 250000))⟩,
    ⟨169, true, ((mkRat (53709) 500000))⟩,
    ⟨259, true, ((mkRat (29679) 250000))⟩,
    ⟨149, true, ((mkRat (59709) 500000))⟩,
    ⟨234, true, ((mkRat (205459) 1000000))⟩,
    ⟨13, true, ((mkRat (696493) 1000000))⟩,
    ⟨39, true, ((mkRat (80017) 250000))⟩,
    ⟨48, true, ((mkRat (18211) 50000))⟩,
    ⟨127, true, ((mkRat (37291) 62500))⟩,
    ⟨129, true, ((mkRat (191867) 500000))⟩,
    ⟨138, true, ((mkRat (40271) 100000))⟩,
    ⟨348, true, ((mkRat (339403) 1000000))⟩,
    ⟨15, true, ((mkRat (48617) 200000))⟩,
    ⟨137, true, ((mkRat (97751) 250000))⟩,
    ⟨139, true, ((mkRat (132887) 1000000))⟩,
    ⟨379, true, ((mkRat (98801) 1000000))⟩,
    ⟨247, true, ((mkRat (165393) 500000))⟩,
    ⟨248, true, ((mkRat (313283) 1000000))⟩,
    ⟨146, true, ((mkRat (101183) 1000000))⟩,
    ⟨167, true, ((mkRat (97211) 500000))⟩,
    ⟨168, true, ((mkRat (191067) 1000000))⟩,
    ⟨78, true, ((mkRat (39541) 250000))⟩,
    ⟨245, true, ((mkRat (174503) 1000000))⟩,
    ⟨356, true, ((mkRat (72571) 500000))⟩,
    ⟨16, true, ((mkRat (216059) 1000000))⟩,
    ⟨257, true, ((mkRat (39101) 200000))⟩,
    ⟨258, true, ((mkRat (94733) 500000))⟩,
    ⟨89, true, ((mkRat (22511) 125000))⟩,
    ⟨236, true, ((mkRat (183613) 1000000))⟩,
    ⟨249, true, ((mkRat (4947) 31250))⟩,
    ⟨134, true, ((mkRat (26127) 125000))⟩,
    ⟨47, true, ((mkRat (104937) 250000))⟩,
    ⟨479, true, ((mkRat (9761) 62500))⟩,
    ⟨13, true, ((mkRat (696497) 1000000))⟩,
    ⟨18, true, ((mkRat (250063) 500000))⟩,
    ⟨123, true, ((mkRat (369613) 1000000))⟩,
    ⟨127, true, ((mkRat (59673) 100000))⟩,
    ⟨128, true, ((mkRat (58339) 100000))⟩,
    ⟨135, true, ((mkRat (165571) 500000))⟩,
    ⟨138, true, ((mkRat (402753) 1000000))⟩,
    ⟨347, true, ((mkRat (347977) 1000000))⟩,
    ⟨45, false, ((mkRat (546301) 1000000))⟩,
    ⟨145, false, ((mkRat (438111) 1000000))⟩,
    ⟨345, true, ((mkRat (160481) 500000))⟩,
    ⟨357, true, ((mkRat (137919) 500000))⟩,
    ⟨358, true, ((mkRat (27697) 100000))⟩,
    ⟨359, true, ((mkRat (134081) 1000000))⟩,
    ⟨189, true, ((mkRat (88441) 500000))⟩,
    ⟨489, true, ((mkRat (153407) 1000000))⟩,
    ⟨689, true, ((mkRat (259) 2000))⟩,
    ⟨246, true, ((mkRat (2957) 20000))⟩,
    ⟨346, true, ((mkRat (203869) 1000000))⟩,
    ⟨367, true, ((mkRat (183241) 500000))⟩,
    ⟨368, true, ((mkRat (91201) 250000))⟩,
    ⟨369, true, ((mkRat (17331) 125000))⟩,
    ⟨468, true, ((mkRat (44557) 250000))⟩,
    ⟨36, true, ((mkRat (387447) 1000000))⟩,
    ⟨267, true, ((mkRat (309391) 1000000))⟩,
    ⟨268, true, ((mkRat (299369) 1000000))⟩,
    ⟨269, true, ((mkRat (11461) 62500))⟩,
    ⟨169, true, ((mkRat (10743) 100000))⟩,
    ⟨259, true, ((mkRat (59361) 500000))⟩,
    ⟨234, true, ((mkRat (102743) 500000))⟩,
    ⟨13, true, ((mkRat (348253) 500000))⟩,
    ⟨29, true, ((mkRat (963) 3125))⟩,
    ⟨39, true, ((mkRat (320081) 1000000))⟩,
    ⟨48, true, ((mkRat (91057) 250000))⟩,
    ⟨129, true, ((mkRat (191903) 500000))⟩,
    ⟨138, true, ((mkRat (402769) 1000000))⟩,
    ⟨348, true, ((mkRat (339407) 1000000))⟩,
    ⟨15, true, ((mkRat (24309) 100000))⟩,
    ⟨137, true, ((mkRat (391051) 1000000))⟩,
    ⟨379, true, ((mkRat (49401) 500000))⟩,
    ⟨248, true, ((mkRat (313297) 1000000))⟩,
    ⟨146, true, ((mkRat (12649) 125000))⟩,
    ⟨167, true, ((mkRat (97227) 500000))⟩,
    ⟨168, true, ((mkRat (11943) 62500))⟩,
    ⟨245, true, ((mkRat (21813) 125000))⟩,
    ⟨69, true, ((mkRat (126573) 1000000))⟩,
    ⟨356, true, ((mkRat (145159) 1000000))⟩,
    ⟨16, true, ((mkRat (10803) 50000))⟩,
    ⟨236, true, ((mkRat (91817) 500000))⟩,
    ⟨567, true, ((mkRat (44601) 250000))⟩,
    ⟨179, true, ((mkRat (15887) 100000))⟩,
    ⟨479, true, ((mkRat (78089) 500000))⟩,
    ⟨13, true, ((mkRat (696507) 1000000))⟩,
    ⟨18, true, ((mkRat (125037) 250000))⟩,
    ⟨19, true, ((mkRat (450063) 1000000))⟩,
    ⟨123, true, ((mkRat (184817) 500000))⟩,
    ⟨127, true, ((mkRat (119369) 200000))⟩,
    ⟨135, true, ((mkRat (331159) 1000000))⟩,
    ⟨145, true, ((mkRat (35899) 125000))⟩,
    ⟨157, true, ((mkRat (232929) 500000))⟩,
    ⟨347, true, ((mkRat (17399) 50000))⟩,
    ⟨45, false, ((mkRat (136571) 250000))⟩,
    ⟨145, false, ((mkRat (109527) 250000))⟩,
    ⟨357, true, ((mkRat (55171) 200000))⟩,
    ⟨489, true, ((mkRat (2397) 15625))⟩,
    ⟨367, true, ((mkRat (11453) 31250))⟩,
    ⟨468, true, ((mkRat (178231) 1000000))⟩,
    ⟨36, true, ((mkRat (387451) 1000000))⟩,
    ⟨159, true, ((mkRat (160141) 500000))⟩]
theorem bittt_node_rpmmpmmppmmmmmStage0Records_eq : bittt_node_rpmmpmmppmmmmmStage0Records = bittt_node_rpmmpmmppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmmmmmStage0Area0_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area1_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area2_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area3_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area4_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area5_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area6_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area7_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area8_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area9_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area10_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area11_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area12_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area13_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area14_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area15_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area16_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area17_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area18_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area19_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area20_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area21_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area22_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area23_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area24_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area25_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area26_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area27_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area28_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area29_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area30_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area31_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area32_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area33_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area34_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area35_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area36_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area37_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area38_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area39_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area40_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area41_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area42_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area43_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area44_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area45_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area46_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area47_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area48_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area49_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area50_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area51_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area52_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area53_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area54_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area55_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records (660,1) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Area_checked :
    bittt_node_rpmmpmmppmmmmmStage0.area.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 1)] bittt_node_rpmmpmmppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmmStage0Area0_checked, bittt_node_rpmmpmmppmmmmmStage0Area1_checked, bittt_node_rpmmpmmppmmmmmStage0Area2_checked, bittt_node_rpmmpmmppmmmmmStage0Area3_checked, bittt_node_rpmmpmmppmmmmmStage0Area4_checked, bittt_node_rpmmpmmppmmmmmStage0Area5_checked, bittt_node_rpmmpmmppmmmmmStage0Area6_checked, bittt_node_rpmmpmmppmmmmmStage0Area7_checked, bittt_node_rpmmpmmppmmmmmStage0Area8_checked, bittt_node_rpmmpmmppmmmmmStage0Area9_checked, bittt_node_rpmmpmmppmmmmmStage0Area10_checked, bittt_node_rpmmpmmppmmmmmStage0Area11_checked, bittt_node_rpmmpmmppmmmmmStage0Area12_checked, bittt_node_rpmmpmmppmmmmmStage0Area13_checked, bittt_node_rpmmpmmppmmmmmStage0Area14_checked, bittt_node_rpmmpmmppmmmmmStage0Area15_checked, bittt_node_rpmmpmmppmmmmmStage0Area16_checked, bittt_node_rpmmpmmppmmmmmStage0Area17_checked, bittt_node_rpmmpmmppmmmmmStage0Area18_checked, bittt_node_rpmmpmmppmmmmmStage0Area19_checked, bittt_node_rpmmpmmppmmmmmStage0Area20_checked, bittt_node_rpmmpmmppmmmmmStage0Area21_checked, bittt_node_rpmmpmmppmmmmmStage0Area22_checked, bittt_node_rpmmpmmppmmmmmStage0Area23_checked, bittt_node_rpmmpmmppmmmmmStage0Area24_checked, bittt_node_rpmmpmmppmmmmmStage0Area25_checked, bittt_node_rpmmpmmppmmmmmStage0Area26_checked, bittt_node_rpmmpmmppmmmmmStage0Area27_checked, bittt_node_rpmmpmmppmmmmmStage0Area28_checked, bittt_node_rpmmpmmppmmmmmStage0Area29_checked, bittt_node_rpmmpmmppmmmmmStage0Area30_checked, bittt_node_rpmmpmmppmmmmmStage0Area31_checked, bittt_node_rpmmpmmppmmmmmStage0Area32_checked, bittt_node_rpmmpmmppmmmmmStage0Area33_checked, bittt_node_rpmmpmmppmmmmmStage0Area34_checked, bittt_node_rpmmpmmppmmmmmStage0Area35_checked, bittt_node_rpmmpmmppmmmmmStage0Area36_checked, bittt_node_rpmmpmmppmmmmmStage0Area37_checked, bittt_node_rpmmpmmppmmmmmStage0Area38_checked, bittt_node_rpmmpmmppmmmmmStage0Area39_checked, bittt_node_rpmmpmmppmmmmmStage0Area40_checked, bittt_node_rpmmpmmppmmmmmStage0Area41_checked, bittt_node_rpmmpmmppmmmmmStage0Area42_checked, bittt_node_rpmmpmmppmmmmmStage0Area43_checked, bittt_node_rpmmpmmppmmmmmStage0Area44_checked, bittt_node_rpmmpmmppmmmmmStage0Area45_checked, bittt_node_rpmmpmmppmmmmmStage0Area46_checked, bittt_node_rpmmpmmppmmmmmStage0Area47_checked, bittt_node_rpmmpmmppmmmmmStage0Area48_checked, bittt_node_rpmmpmmppmmmmmStage0Area49_checked, bittt_node_rpmmpmmppmmmmmStage0Area50_checked, bittt_node_rpmmpmmppmmmmmStage0Area51_checked, bittt_node_rpmmpmmppmmmmmStage0Area52_checked, bittt_node_rpmmpmmppmmmmmStage0Area53_checked, bittt_node_rpmmpmmppmmmmmStage0Area54_checked, bittt_node_rpmmpmmppmmmmmStage0Area55_checked]

theorem bittt_node_rpmmpmmppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors5_checked :
    (listSlice bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors (40,6)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Factors_checked : bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmmmmmStage0Factors0_checked, bittt_node_rpmmpmmppmmmmmStage0Factors1_checked, bittt_node_rpmmpmmppmmmmmStage0Factors2_checked, bittt_node_rpmmpmmppmmmmmStage0Factors3_checked, bittt_node_rpmmpmmppmmmmmStage0Factors4_checked, bittt_node_rpmmpmmppmmmmmStage0Factors5_checked]

def bittt_node_rpmmpmmppmmmmmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox1 : Box := [((mkRat (696507) 1000000), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (771) 8000), (mkRat (308163) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (37633) 50000), (mkRat (88157) 100000)), ((mkRat (518303) 1000000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0CutData1 = some bittt_node_rpmmpmmppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox2 : Box := [((mkRat (696507) 1000000), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (616077) 1000000), 1), ((mkRat (37633) 50000), (mkRat (88157) 100000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox1 bittt_node_rpmmpmmppmmmmmStage0CutData2 = some bittt_node_rpmmpmmppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData3 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox3 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (771) 8000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (43181) 62500)), ((mkRat (63113) 500000), (mkRat (30841) 62500)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (616077) 1000000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (203173) 250000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox2 bittt_node_rpmmpmmppmmmmmStage0CutData3 = some bittt_node_rpmmpmmppmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData4 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox4 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (321839) 500000)), ((mkRat (63113) 500000), (mkRat (467043) 1000000)), ((mkRat (130269) 1000000), (mkRat (526597) 1000000)), ((mkRat (19351) 50000), (mkRat (760087) 1000000)), ((mkRat (616077) 1000000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (203173) 250000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox3 bittt_node_rpmmpmmppmmmmmStage0CutData4 = some bittt_node_rpmmpmmppmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData5 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox5 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (321839) 500000)), ((mkRat (63113) 500000), (mkRat (467043) 1000000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (19351) 50000), (mkRat (760087) 1000000)), ((mkRat (632919) 1000000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (203173) 250000), 1), ((mkRat (465719) 1000000), (mkRat (863481) 1000000)), ((mkRat (181639) 500000), (mkRat (786599) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox4 bittt_node_rpmmpmmppmmmmmStage0CutData5 = some bittt_node_rpmmpmmppmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData6 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox6 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (400237) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (467043) 1000000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (19351) 50000), (mkRat (760087) 1000000)), ((mkRat (632919) 1000000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (203173) 250000), 1), ((mkRat (233821) 500000), (mkRat (861391) 1000000)), ((mkRat (181639) 500000), (mkRat (770467) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox5 bittt_node_rpmmpmmppmmmmmStage0CutData6 = some bittt_node_rpmmpmmppmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData7 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox7 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (400237) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (199729) 500000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (205751) 500000), (mkRat (722531) 1000000)), ((mkRat (632919) 1000000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (879913) 1000000)), ((mkRat (203173) 250000), 1), ((mkRat (233821) 500000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox6 bittt_node_rpmmpmmppmmmmmStage0CutData7 = some bittt_node_rpmmpmmppmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData8 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox8 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (199729) 500000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (205751) 500000), (mkRat (722531) 1000000)), ((mkRat (339941) 500000), 1), ((mkRat (37633) 50000), (mkRat (220327) 250000)), ((mkRat (518303) 1000000), (mkRat (13748) 15625)), ((mkRat (203173) 250000), 1), ((mkRat (95547) 200000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox7 bittt_node_rpmmpmmppmmmmmStage0CutData8 = some bittt_node_rpmmpmmppmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData9 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox9 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (90641) 100000)), ((mkRat (1674) 15625), (mkRat (308163) 1000000)), ((mkRat (161043) 1000000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (199729) 500000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (205751) 500000), (mkRat (722531) 1000000)), ((mkRat (746607) 1000000), 1), ((mkRat (37633) 50000), (mkRat (870623) 1000000)), ((mkRat (537043) 1000000), (mkRat (13748) 15625)), ((mkRat (882037) 1000000), 1), ((mkRat (95547) 200000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox8 bittt_node_rpmmpmmppmmmmmStage0CutData9 = some bittt_node_rpmmpmmppmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData10 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox10 : Box := [((mkRat (696507) 1000000), (mkRat (120301) 125000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (161043) 1000000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (199729) 500000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (205751) 500000), (mkRat (722531) 1000000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870623) 1000000)), ((mkRat (537043) 1000000), (mkRat (87801) 100000)), ((mkRat (882037) 1000000), 1), ((mkRat (95547) 200000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox9 bittt_node_rpmmpmmppmmmmmStage0CutData10 = some bittt_node_rpmmpmmppmmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData11 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox11 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (161043) 1000000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (321839) 500000)), ((mkRat (25993) 200000), (mkRat (199729) 500000)), ((mkRat (224499) 1000000), (mkRat (526597) 1000000)), ((mkRat (205751) 500000), (mkRat (722531) 1000000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870287) 1000000)), ((mkRat (22901) 40000), (mkRat (87801) 100000)), ((mkRat (882091) 1000000), 1), ((mkRat (95547) 200000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox10 bittt_node_rpmmpmmppmmmmmStage0CutData11 = some bittt_node_rpmmpmmppmmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData12 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox12 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (93733) 500000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (596337) 1000000)), ((mkRat (25993) 200000), (mkRat (198917) 500000)), ((mkRat (224499) 1000000), (mkRat (64881) 125000)), ((mkRat (1031) 2500), (mkRat (722531) 1000000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870287) 1000000)), ((mkRat (22901) 40000), (mkRat (87801) 100000)), ((mkRat (882091) 1000000), 1), ((mkRat (95547) 200000), (mkRat (861391) 1000000)), ((mkRat (185091) 500000), (mkRat (765613) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox11 bittt_node_rpmmpmmppmmmmmStage0CutData12 = some bittt_node_rpmmpmmppmmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData13 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox13 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (93733) 500000), (mkRat (392961) 1000000)), ((mkRat (22143) 62500), (mkRat (596337) 1000000)), ((mkRat (25993) 200000), (mkRat (198917) 500000)), ((mkRat (239059) 1000000), (mkRat (64881) 125000)), ((mkRat (1031) 2500), (mkRat (722531) 1000000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870287) 1000000)), ((mkRat (22901) 40000), (mkRat (87801) 100000)), ((mkRat (882091) 1000000), 1), ((mkRat (252663) 500000), (mkRat (861391) 1000000)), ((mkRat (75467) 200000), (mkRat (378523) 500000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox12 bittt_node_rpmmpmmppmmmmmStage0CutData13 = some bittt_node_rpmmpmmppmmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData14 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox14 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (93733) 500000), (mkRat (392961) 1000000)), ((mkRat (357983) 1000000), (mkRat (596337) 1000000)), ((mkRat (131357) 1000000), (mkRat (198917) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (1031) 2500), (mkRat (325643) 500000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870287) 1000000)), ((mkRat (22901) 40000), (mkRat (87801) 100000)), ((mkRat (882091) 1000000), 1), ((mkRat (252663) 500000), (mkRat (8589) 10000)), ((mkRat (75467) 200000), (mkRat (378523) 500000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox13 bittt_node_rpmmpmmppmmmmmStage0CutData14 = some bittt_node_rpmmpmmppmmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData15 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox15 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (93733) 500000), (mkRat (392961) 1000000)), ((mkRat (357983) 1000000), (mkRat (586513) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (103333) 250000), (mkRat (325643) 500000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (870287) 1000000)), ((mkRat (22901) 40000), (mkRat (87801) 100000)), ((mkRat (882091) 1000000), 1), ((mkRat (32133) 62500), (mkRat (8589) 10000)), ((mkRat (75467) 200000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox14 bittt_node_rpmmpmmppmmmmmStage0CutData15 = some bittt_node_rpmmpmmppmmmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData16 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox16 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (54133) 500000), (mkRat (29571) 125000)), ((mkRat (93733) 500000), (mkRat (392191) 1000000)), ((mkRat (357983) 1000000), (mkRat (586513) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (103333) 250000), (mkRat (325643) 500000)), ((mkRat (746607) 1000000), 1), ((mkRat (193497) 250000), (mkRat (432657) 500000)), ((mkRat (149737) 250000), (mkRat (877957) 1000000)), ((mkRat (882091) 1000000), 1), ((mkRat (32133) 62500), (mkRat (8589) 10000)), ((mkRat (377427) 1000000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox15 bittt_node_rpmmpmmppmmmmmStage0CutData16 = some bittt_node_rpmmpmmppmmmmmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData17 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox17 : Box := [((mkRat (696507) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (408337) 500000)), ((mkRat (28469) 250000), (mkRat (224593) 1000000)), ((mkRat (93733) 500000), (mkRat (392191) 1000000)), ((mkRat (357983) 1000000), (mkRat (586513) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (103333) 250000), (mkRat (325643) 500000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (432657) 500000)), ((mkRat (149737) 250000), (mkRat (877957) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (32133) 62500), (mkRat (8589) 10000)), ((mkRat (377427) 1000000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut17_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox16 bittt_node_rpmmpmmppmmmmmStage0CutData17 = some bittt_node_rpmmpmmppmmmmmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData18 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox18 : Box := [((mkRat (698583) 1000000), (mkRat (903791) 1000000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (93733) 500000), (mkRat (392191) 1000000)), ((mkRat (357983) 1000000), (mkRat (586513) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (103333) 250000), (mkRat (325643) 500000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (864303) 1000000)), ((mkRat (149737) 250000), (mkRat (872813) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (32133) 62500), (mkRat (8589) 10000)), ((mkRat (377427) 1000000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut18_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox17 bittt_node_rpmmpmmppmmmmmStage0CutData18 = some bittt_node_rpmmpmmppmmmmmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData19 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox19 : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (392191) 1000000)), ((mkRat (357983) 1000000), (mkRat (565707) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (239059) 1000000), (mkRat (27311) 62500)), ((mkRat (53531) 125000), (mkRat (325643) 500000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (864303) 1000000)), ((mkRat (38241) 62500), (mkRat (872813) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (32133) 62500), (mkRat (8589) 10000)), ((mkRat (377427) 1000000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut19_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox18 bittt_node_rpmmpmmppmmmmmStage0CutData19 = some bittt_node_rpmmpmmppmmmmmStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData20 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox20 : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (392191) 1000000)), ((mkRat (357983) 1000000), (mkRat (565707) 1000000)), ((mkRat (131357) 1000000), (mkRat (166889) 500000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (325643) 500000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (864303) 1000000)), ((mkRat (38241) 62500), (mkRat (872813) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (727991) 1000000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut20_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox19 bittt_node_rpmmpmmppmmmmmStage0CutData20 = some bittt_node_rpmmpmmppmmmmmStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData21 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox21 : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (392191) 1000000)), ((mkRat (90591) 250000), (mkRat (111271) 200000)), ((mkRat (141009) 1000000), (mkRat (166889) 500000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (79349) 125000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (864303) 1000000)), ((mkRat (38241) 62500), (mkRat (872813) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (17909) 25000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut21_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox20 bittt_node_rpmmpmmppmmmmmStage0CutData21 = some bittt_node_rpmmpmmppmmmmmStage0CutBox21 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData22 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 105).take 5
def bittt_node_rpmmpmmppmmmmmStage0CutBox22 : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (374049) 1000000)), ((mkRat (90591) 250000), (mkRat (13861) 25000)), ((mkRat (141009) 1000000), (mkRat (63453) 200000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (79349) 125000)), ((mkRat (381389) 500000), 1), ((mkRat (390431) 500000), (mkRat (860557) 1000000)), ((mkRat (38241) 62500), (mkRat (872637) 1000000)), ((mkRat (454337) 500000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (17909) 25000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut22_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox21 bittt_node_rpmmpmmppmmmmmStage0CutData22 = some bittt_node_rpmmpmmppmmmmmStage0CutBox22 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmStage0CutData23 : List Cut := (bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates.drop 110).take 3
def bittt_node_rpmmpmmppmmmmmStage0CutBox23 : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (374049) 1000000)), ((mkRat (90591) 250000), (mkRat (13861) 25000)), ((mkRat (141009) 1000000), (mkRat (63453) 200000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (79349) 125000)), ((mkRat (781189) 1000000), 1), ((mkRat (390431) 500000), (mkRat (860557) 1000000)), ((mkRat (630089) 1000000), (mkRat (872637) 1000000)), ((mkRat (184061) 200000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (17909) 25000))]
theorem bittt_node_rpmmpmmppmmmmmStage0Cut23_checked : fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0CutBox22 bittt_node_rpmmpmmppmmmmmStage0CutData23 = some bittt_node_rpmmpmmppmmmmmStage0CutBox23 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates = some bittt_node_rpmmpmmppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmmmmmStage0CutData1 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData2 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData3 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData4 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData5 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData6 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData7 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData8 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData9 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData10 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData11 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData12 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData13 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData14 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData15 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData16 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData17 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData18 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData19 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData20 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData21 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData22 ++ (bittt_node_rpmmpmmppmmmmmStage0CutData23))))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmmmmmStage0CutBox23 = bittt_node_rpmmpmmppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0Input updates = some bittt_node_rpmmpmmppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut20_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut21_checked (fastRefineBox_compose bittt_node_rpmmpmmppmmmmmStage0Cut22_checked (bittt_node_rpmmpmmppmmmmmStage0Cut23_checked))))))))))))))))))))))))

theorem bittt_node_rpmmpmmppmmmmmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmmmmmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input bittt_node_rpmmpmmppmmmmmStage0Facts6 bittt_node_rpmmpmmppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmmmmmStage0Factors_checked bittt_node_rpmmpmmppmmmmmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmmmmmStage0_checked : bittt_node_rpmmpmmppmmmmmStage0.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmmmmmStage0Signs_checked bittt_node_rpmmpmmppmmmmmStage0Area_checked (bittt_node_rpmmpmmppmmmmmStage0Records_eq ▸ bittt_node_rpmmpmmppmmmmmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmmmmmEndInput : Box := [((mkRat (698583) 1000000), (mkRat (222321) 250000)), ((mkRat (347) 500), (mkRat (786453) 1000000)), ((mkRat (4191) 31250), (mkRat (224593) 1000000)), ((mkRat (205699) 1000000), (mkRat (374049) 1000000)), ((mkRat (90591) 250000), (mkRat (13861) 25000)), ((mkRat (141009) 1000000), (mkRat (63453) 200000)), ((mkRat (242959) 1000000), (mkRat (40151) 100000)), ((mkRat (53531) 125000), (mkRat (79349) 125000)), ((mkRat (781189) 1000000), 1), ((mkRat (390431) 500000), (mkRat (860557) 1000000)), ((mkRat (630089) 1000000), (mkRat (872637) 1000000)), ((mkRat (184061) 200000), 1), ((mkRat (562623) 1000000), (mkRat (170561) 200000)), ((mkRat (101253) 250000), (mkRat (17909) 25000))]

def bittt_node_rpmmpmmppmmmmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmmpmmppmmmmmEndSignData1 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmppmmmmmEndFacts1 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts0
theorem bittt_node_rpmmpmmppmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts0 bittt_node_rpmmpmmppmmmmmEndSignData1 = some bittt_node_rpmmpmmppmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmEndSignData2 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmppmmmmmEndFacts2 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts1
theorem bittt_node_rpmmpmmppmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts1 bittt_node_rpmmpmmppmmmmmEndSignData2 = some bittt_node_rpmmpmmppmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmEndSignData3 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmppmmmmmEndFacts3 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts2
theorem bittt_node_rpmmpmmppmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts2 bittt_node_rpmmpmmppmmmmmEndSignData3 = some bittt_node_rpmmpmmppmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmEndSignData4 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmppmmmmmEndFacts4 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts3
theorem bittt_node_rpmmpmmppmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts3 bittt_node_rpmmpmmppmmmmmEndSignData4 = some bittt_node_rpmmpmmppmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmEndSignData5 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmmpmmppmmmmmEndFacts5 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts4
theorem bittt_node_rpmmpmmppmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts4 bittt_node_rpmmpmmppmmmmmEndSignData5 = some bittt_node_rpmmpmmppmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmmpmmppmmmmmEndSignData6 : List SignStep := (bittt_node_rpmmpmmppmmmmmEnd.signs.drop 40).take 5
def bittt_node_rpmmpmmppmmmmmEndFacts6 : List SFact := bittt_node_rpmmpmmppmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmmmmmEndFacts5
theorem bittt_node_rpmmpmmppmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts5 bittt_node_rpmmpmmppmmmmmEndSignData6 = some bittt_node_rpmmpmmppmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts0 bittt_node_rpmmpmmppmmmmmEnd.signs = some bittt_node_rpmmpmmppmmmmmEndFacts6 := by
  let chunks := bittt_node_rpmmpmmppmmmmmEndSignData1 ++ (bittt_node_rpmmpmmppmmmmmEndSignData2 ++ (bittt_node_rpmmpmmppmmmmmEndSignData3 ++ (bittt_node_rpmmpmmppmmmmmEndSignData4 ++ (bittt_node_rpmmpmmppmmmmmEndSignData5 ++ (bittt_node_rpmmpmmppmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmppmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmmmmmEndInput bittt_node_rpmmpmmppmmmmmEndFacts0 steps = some bittt_node_rpmmpmmppmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmmpmmppmmmmmEndSigns5_checked (bittt_node_rpmmpmmppmmmmmEndSigns6_checked))))))

theorem bittt_node_rpmmpmmppmmmmmEnd_checked : bittt_node_rpmmpmmppmmmmmEnd.check .bittt bittt_node_rpmmpmmppmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmmpmmppmmmmmEndSigns_checked
  decide +kernel

def bittt_node_rpmmpmmppmmmmm : Branch :=
  .refine bittt_node_rpmmpmmppmmmmmStage0 (.geometry bittt_node_rpmmpmmppmmmmmEnd)

theorem bittt_node_rpmmpmmppmmmmm_checked : bittt_node_rpmmpmmppmmmmm.check .bittt [((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (347) 500), (mkRat (964971) 1000000)), ((mkRat (6019) 62500), (mkRat (308301) 1000000)), ((mkRat (6019) 62500), (mkRat (400237) 1000000)), ((mkRat (172517) 500000), (mkRat (185761) 250000)), ((mkRat (63113) 500000), (mkRat (65489) 125000)), ((mkRat (130269) 1000000), (mkRat (579469) 1000000)), ((mkRat (19351) 50000), (mkRat (861107) 1000000)), ((mkRat (19021) 31250), 1), ((mkRat (376299) 500000), (mkRat (88157) 100000)), ((mkRat (47221) 100000), (mkRat (881573) 1000000)), ((mkRat (809797) 1000000), 1), ((mkRat (442149) 1000000), (mkRat (863481) 1000000)), ((mkRat (44117) 125000), (mkRat (98861) 125000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmmpmmppmmmmmStage0.check .bittt bittt_node_rpmmpmmppmmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmmpmmppmmmmmEnd.check .bittt bittt_node_rpmmpmmppmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))) = true
  rw [bittt_node_rpmmpmmppmmmmmStage0_checked, bittt_node_rpmmpmmppmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
