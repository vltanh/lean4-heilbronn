module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-47150107227) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-261024887987) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (3770066789) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-48717934803) 250000000000)),
    .box (1, 2, 9) true ((mkRat (12122511767) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51242633) 100000000000)),
    .box (2, 7, 9) true ((mkRat (7730296537) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3251362101) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (5930382497) 50000000000))),
    (.floor (0, 2, 9) true, ((mkRat (912696889) 5000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (65168566861) 100000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (5666533801) 40000000000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (25376983441) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (112543) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (91718380909) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (40100498667) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20992094111) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (17121936247) 20000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (38208297043) 62500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (26697409931) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (502531) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167559624939) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (343697944041) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581796661469) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (1, 3, 7) 6), [58, 18, 24], ⟨areaIndex (3, 6, 7), false, ((mkRat (316531) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [59, 34, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (465799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [18, 2, 24, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (68227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 8⟩), [13, 23, 14, 20, 57], ⟨areaIndex (1, 2, 8), true, ((mkRat (15739) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 26, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (90033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [28, 0, 20, 3, 50], ⟨areaIndex (1, 2, 3), true, ((mkRat (189459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 32, 3, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [28, 7, 33, 3, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (306691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 71, 35, 7, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 6, 8⟩), [28, 18, 34, 70, 59], ⟨areaIndex (2, 3, 6), true, ((mkRat (94063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 8, 9⟩), [28, 21, 37, 70, 59], ⟨areaIndex (2, 3, 9), true, ((mkRat (56971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [72, 10, 33, 4, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (201877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [73, 10, 38, 7, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (312067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [31, 20, 37, 68, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (161253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 6, 7⟩), [38, 69, 23, 41, 60], ⟨areaIndex (4, 6, 8), true, ((mkRat (110831) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [38, 3, 30, 7, 76, 71, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (21121) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [18, 9, 24, 7, 65, 43, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (10519) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [4, 18, 29, 0, 81, 70, 57], ⟨areaIndex (0, 2, 6), true, ((mkRat (82393) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [41, 0, 12, 18, 11, 19, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (199211) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 4 6 8), [29, 20, 79, 70, 76, 18, 57], ⟨areaIndex (2, 6, 8), true, ((mkRat (158781) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 8), [41, 70, 30, 18, 84, 19, 59], ⟨areaIndex (2, 6, 7), true, ((mkRat (146939) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 8 9), [37, 14, 31, 17, 75, 23, 62], ⟨areaIndex (1, 4, 9), true, ((mkRat (107409) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [38, 18, 35, 22, 77, 24, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (68289) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [72, 69, 29, 20, 74, 23, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (150429) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 29, 18, 4, 67, 72, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (193383) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 7), [18, 80, 24, 72, 19, 29, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (35127) 250000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [7, 30, 77, 5, 10, 27, 50], ⟨areaIndex (2, 4, 7), true, ((mkRat (86437) 250000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [67, 31, 69, 6, 11, 16, 45], ⟨areaIndex (2, 6, 9), true, ((mkRat (97453) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [28, 39, 37, 91, 31, 87, 64], ⟨areaIndex (2, 3, 9), true, ((mkRat (140121) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [18, 38, 90, 23, 24, 77, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (135387) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [19, 40, 35, 86, 20, 39, 60], ⟨areaIndex (3, 4, 9), true, ((mkRat (36543) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 42, 10, 36, 8, 39, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (63161) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 42, 23, 36, 20, 39, 63], ⟨areaIndex (1, 7, 9), true, ((mkRat (3893) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 40, 7, 31, 4, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (51067) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 67, 83], ⟨areaIndex (0, 1, 7), true, ((mkRat (85733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [69, 67, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (5119) 12500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 82, 81], ⟨areaIndex (0, 2, 4), true, ((mkRat (42609) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [95, 7, 53], ⟨areaIndex (0, 3, 9), true, ((mkRat (65213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [37, 102, 98], ⟨areaIndex (0, 3, 8), true, ((mkRat (623333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 81, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (396691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [96, 98, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (68739) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [85, 15, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (332939) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [92, 15, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (283453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [88, 18, 22], ⟨areaIndex (1, 3, 4), true, ((mkRat (336429) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [90, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (81627) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [97, 78, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (409973) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [93, 31, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (326121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [95, 37, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (83043) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 3) false)) ⟨areaIndex (1, 3, 4), areaIndex (1, 3, 7), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [108, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (42791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [44, 24, 83, 67, 104, 23, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (152559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [45, 69, 11, 67, 6, 107, 31], ⟨areaIndex (2, 6, 9), true, ((mkRat (17389) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [47, 29, 81, 82, 7, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (6343) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 116, 81, 89, 96, 36, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (59297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [50, 37, 98, 102, 100, 20], ⟨areaIndex (1, 8, 9), true, ((mkRat (11861) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 37, 98, 102, 104, 112], ⟨areaIndex (4, 8, 9), true, ((mkRat (110527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [52, 114, 11, 81, 9, 105], ⟨areaIndex (0, 6, 7), true, ((mkRat (102929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [52, 114, 11, 81, 3, 72, 111], ⟨areaIndex (2, 3, 6), true, ((mkRat (86223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [54, 42, 98, 96, 3, 27, 111], ⟨areaIndex (2, 3, 9), true, ((mkRat (40449) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [55, 29, 22, 15, 20, 111, 112], ⟨areaIndex (3, 6, 8), true, ((mkRat (76601) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 8, 9, true⟩, [55, 29, 22, 15, 118, 31, 119], ⟨areaIndex (6, 8, 9), true, ((mkRat (27597) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [58, 90, 24, 18, 0, 99], ⟨areaIndex (0, 1, 6), true, ((mkRat (155613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 2, false⟩, [58, 90, 24, 18, 70, 106], ⟨areaIndex (1, 2, 6), true, ((mkRat (24169) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 4, true⟩, [58, 90, 24, 18, 108, 113], ⟨areaIndex (1, 4, 6), true, ((mkRat (5871) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [58, 90, 24, 18, 20, 110], ⟨areaIndex (1, 6, 8), true, ((mkRat (12769) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 8, true⟩, [58, 90, 24, 18, 59, 35], ⟨areaIndex (3, 6, 8), false, ((mkRat (510497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [58, 90, 24, 18, 23, 112, 38], ⟨areaIndex (4, 6, 8), true, ((mkRat (171683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [59, 123, 128, 18, 59], ⟨areaIndex (1, 6, 8), false, ((mkRat (180897) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 4, true⟩, [59, 123, 128, 18, 57, 112], ⟨areaIndex (3, 4, 6), false, ((mkRat (386961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [59, 123, 128, 18, 109, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (39897) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [62, 37, 31, 122, 3, 50], ⟨areaIndex (0, 3, 9), false, ((mkRat (7873) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [62, 37, 31, 122, 101, 7, 104], ⟨areaIndex (0, 4, 9), true, ((mkRat (244817) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [62, 37, 31, 122, 14, 108, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (40411) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [64, 42, 119, 39, 7, 71, 103], ⟨areaIndex (0, 3, 9), true, ((mkRat (382023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [64, 42, 119, 39, 108, 109, 20], ⟨areaIndex (1, 3, 9), true, ((mkRat (39597) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [64, 42, 119, 39, 127, 24, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (113657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [64, 42, 119, 39, 72, 27, 111], ⟨areaIndex (2, 3, 9), true, ((mkRat (35047) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [64, 42, 119, 39, 116, 133, 123], ⟨areaIndex (3, 6, 9), true, ((mkRat (100051) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (948735756037) 1000000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (97004896283) 100000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [7, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (679543) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 7, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (307676834109) 500000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 4), areaIndex (3, 4, 7), (mkRat (20164) 15625)⟩, [109, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (5009) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [24, 125, 120], ⟨areaIndex (0, 1, 7), true, ((mkRat (454471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [128, 125, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (452917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 137, 98], ⟨areaIndex (0, 3, 8), true, ((mkRat (679291) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [130, 81, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (432987) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [115, 126, 139], ⟨areaIndex (1, 2, 9), true, ((mkRat (69889) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [116, 18, 127], ⟨areaIndex (1, 3, 4), true, ((mkRat (345511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [133, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (86397) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [59, 37, 138], ⟨areaIndex (1, 8, 9), false, ((mkRat (348829) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [141, 18, 139], ⟨areaIndex (1, 3, 9), true, ((mkRat (406759) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [97, 118, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (13703) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [140, 31, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (72247) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [95, 37, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (349699) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 141, 124], ⟨areaIndex (3, 6, 8), true, ((mkRat (40349) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 119, 42], ⟨areaIndex (4, 7, 8), true, ((mkRat (296527) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [42, 117, 124], ⟨areaIndex (6, 7, 8), true, ((mkRat (160991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 147, 101, 146, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (41667) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [18, 144, 24, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (160389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 153, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (209583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [154, 0, 20, 3, 50], ⟨areaIndex (1, 2, 3), true, ((mkRat (225229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 7, 143, 3, 61], ⟨areaIndex (0, 3, 7), true, ((mkRat (156153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [154, 7, 155, 3, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (79191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [155, 150, 35, 149, 59], ⟨areaIndex (3, 4, 7), true, ((mkRat (91301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [164, 81, 29, 7, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (17561) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [164, 147, 155, 101, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (161987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [165, 147, 157, 7, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (371517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [165, 135, 39, 7, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (293) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [166, 161, 130, 18, 129], ⟨areaIndex (1, 4, 6), true, ((mkRat (25843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [156, 24, 18, 158, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (4263) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [37, 145, 20, 98, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (38807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [169, 98, 37, 135, 134], ⟨areaIndex (4, 8, 9), true, ((mkRat (16461) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 8⟩), [31, 152, 37, 148, 151], ⟨areaIndex (2, 3, 9), true, ((mkRat (25201) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [18, 142, 24, 7, 65, 43, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (8673) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 105, 24, 146, 150, 11, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (199599) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [101, 18, 29, 0, 175, 162, 57], ⟨areaIndex (0, 2, 6), true, ((mkRat (35627) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [158, 0, 105, 18, 11, 150, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (257823) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [3, 171, 154, 160, 159, 18, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (57383) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [157, 18, 35, 170, 168, 24, 131], ⟨areaIndex (3, 4, 7), true, ((mkRat (99147) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [164, 171, 29, 20, 121, 23, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (19311) 100000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [18, 167, 171, 164, 20, 29, 129], ⟨areaIndex (1, 2, 4), true, ((mkRat (175387) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 7 8), [157, 18, 153, 181, 23, 176, 129], ⟨areaIndex (1, 4, 7), true, ((mkRat (51251) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 3 8), [3, 130, 154, 175, 146, 29, 132], ⟨areaIndex (0, 2, 8), true, ((mkRat (183223) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 8), [3, 158, 154, 178, 184, 176, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (103527) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [3, 130, 164, 11, 101, 156, 48], ⟨areaIndex (2, 6, 8), true, ((mkRat (227187) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 158, 180, 11, 163, 130, 129], ⟨areaIndex (0, 4, 7), true, ((mkRat (171757) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 42, 147, 36, 146, 39, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (301071) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [149, 42, 23, 36, 20, 39, 63], ⟨areaIndex (1, 7, 9), true, ((mkRat (41359) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [164, 42, 167, 36, 154, 39, 63], ⟨areaIndex (2, 7, 9), true, ((mkRat (31587) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 173, 7, 31, 101, 37, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (5303) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 160, 178], ⟨areaIndex (0, 1, 7), true, ((mkRat (127803) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [171, 160, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (466539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [164, 46, 48], ⟨areaIndex (0, 2, 4), false, ((mkRat (396829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 177, 175], ⟨areaIndex (0, 2, 4), true, ((mkRat (88919) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [180, 7, 51], ⟨areaIndex (0, 3, 7), true, ((mkRat (8849) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [169, 7, 134], ⟨areaIndex (0, 4, 9), true, ((mkRat (25101) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [37, 137, 191], ⟨areaIndex (0, 3, 8), true, ((mkRat (687143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [130, 175, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (438143) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [188, 191, 42], ⟨areaIndex (0, 7, 8), true, ((mkRat (606191) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [185, 179, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (20741) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [186, 179, 171], ⟨areaIndex (1, 2, 8), true, ((mkRat (555103) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [181, 18, 170], ⟨areaIndex (1, 3, 4), true, ((mkRat (194741) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [176, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (385599) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [156, 18, 171], ⟨areaIndex (1, 3, 8), true, ((mkRat (17741) 25000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [189, 172, 42], ⟨areaIndex (1, 7, 8), true, ((mkRat (452471) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [174, 31, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (48451) 125000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [190, 31, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (68787) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [169, 37, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (407813) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 173, 42], ⟨areaIndex (4, 7, 8), true, ((mkRat (39711) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [164], ⟨areaIndex (1, 2, 4), false, ((mkRat (120809) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [44, 24, 178, 160, 197, 136, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (77453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [194, 29, 175, 177, 7, 164], ⟨areaIndex (3, 4, 6), true, ((mkRat (19771) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [194, 29, 175, 177, 200, 208, 210], ⟨areaIndex (6, 7, 8), true, ((mkRat (35723) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [50, 37, 191, 137, 0, 59], ⟨areaIndex (1, 3, 9), false, ((mkRat (105521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [50, 37, 191, 137, 193, 205], ⟨areaIndex (1, 8, 9), true, ((mkRat (204623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [50, 37, 191, 137, 199, 209], ⟨areaIndex (4, 8, 9), true, ((mkRat (67139) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [211, 29, 170, 179, 205, 207, 209], ⟨areaIndex (3, 6, 8), true, ((mkRat (441027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 9, false⟩, [211, 29, 170, 179, 152, 174, 169], ⟨areaIndex (3, 6, 9), true, ((mkRat (220719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 8, 9, true⟩, [211, 29, 170, 179, 216, 31, 217], ⟨areaIndex (6, 8, 9), true, ((mkRat (29507) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [58, 176, 24, 18, 0, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (17089) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 4, true⟩, [58, 176, 24, 18, 43, 7, 187], ⟨areaIndex (0, 4, 6), true, ((mkRat (34969) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 4, true⟩, [58, 176, 24, 18, 203, 183], ⟨areaIndex (1, 4, 6), true, ((mkRat (59751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [58, 176, 24, 18, 205, 206], ⟨areaIndex (1, 6, 8), true, ((mkRat (215063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [58, 176, 24, 18, 23, 209, 210], ⟨areaIndex (4, 6, 8), true, ((mkRat (192841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 3, false⟩, [59, 218, 224, 18, 0, 198], ⟨areaIndex (0, 3, 6), true, ((mkRat (58653) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 2, false⟩, [59, 218, 224, 18, 162, 202], ⟨areaIndex (1, 2, 6), true, ((mkRat (23887) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [59, 218, 224, 18, 204, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (213307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [59, 37, 216, 152, 162, 207], ⟨areaIndex (2, 3, 9), true, ((mkRat (53297) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 4, true⟩, [215, 219, 139, 18, 57, 169], ⟨areaIndex (3, 4, 6), false, ((mkRat (183681) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [62, 37, 31, 229, 195, 7, 199], ⟨areaIndex (0, 4, 9), true, ((mkRat (65099) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [62, 37, 31, 229, 177, 226, 11], ⟨areaIndex (0, 6, 9), true, ((mkRat (138621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [62, 37, 31, 229, 182, 203, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (181597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 6, false⟩, [129, 220, 37, 219, 129], ⟨areaIndex (3, 6, 9), false, ((mkRat (299469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [64, 42, 217, 39, 7, 196, 198], ⟨areaIndex (0, 3, 9), true, ((mkRat (103229) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [64, 42, 217, 39, 182, 201, 202], ⟨areaIndex (1, 2, 9), true, ((mkRat (2027) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [64, 42, 217, 39, 203, 204, 205], ⟨areaIndex (1, 3, 9), true, ((mkRat (445953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [64, 42, 217, 39, 223, 24, 224], ⟨areaIndex (1, 6, 9), true, ((mkRat (120343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [64, 42, 217, 39, 213, 228, 218], ⟨areaIndex (3, 6, 9), true, ((mkRat (246637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [24, 221, 178], ⟨areaIndex (0, 1, 7), true, ((mkRat (521713) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [224, 221, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (478953) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [238, 221, 232], ⟨areaIndex (0, 1, 9), true, ((mkRat (214927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [29, 177, 222], ⟨areaIndex (0, 2, 4), true, ((mkRat (22299) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 235, 191], ⟨areaIndex (0, 3, 8), true, ((mkRat (179509) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [225, 222, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (230343) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [186, 227, 224], ⟨areaIndex (1, 2, 8), true, ((mkRat (112337) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [213, 18, 223], ⟨areaIndex (1, 3, 4), true, ((mkRat (102553) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [228, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (399307) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [218, 18, 224], ⟨areaIndex (1, 3, 8), true, ((mkRat (74909) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [59, 37, 237], ⟨areaIndex (1, 8, 9), false, ((mkRat (149423) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [239, 18, 238], ⟨areaIndex (1, 3, 9), true, ((mkRat (22999) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [229, 31, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (99797) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [169, 37, 217], ⟨areaIndex (3, 4, 8), true, ((mkRat (410403) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 239, 220], ⟨areaIndex (3, 6, 8), true, ((mkRat (91533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 245, 243, 244, 48], ⟨areaIndex (0, 2, 8), true, ((mkRat (36707) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [18, 240, 24, 0, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (172833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [252, 0, 249, 3, 50], ⟨areaIndex (1, 2, 3), true, ((mkRat (247143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [252, 7, 253, 3, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (109977) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [253, 248, 35, 247, 59], ⟨areaIndex (3, 4, 7), true, ((mkRat (241139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [258, 222, 29, 7, 194], ⟨areaIndex (3, 4, 6), true, ((mkRat (52021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [258, 222, 29, 7, 230], ⟨areaIndex (0, 2, 4), true, ((mkRat (449551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [259, 231, 39, 7, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (220417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 9⟩), [260, 238, 212, 18, 234], ⟨areaIndex (1, 4, 6), true, ((mkRat (5269) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [254, 24, 18, 214, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (3741) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [250, 50, 37, 241, 249], ⟨areaIndex (0, 8, 9), false, ((mkRat (31861) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [31, 249, 37, 246, 250], ⟨areaIndex (2, 3, 8), true, ((mkRat (407909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [37, 242, 251, 191, 250], ⟨areaIndex (0, 3, 9), true, ((mkRat (460261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [262, 191, 37, 231, 134], ⟨areaIndex (4, 8, 9), true, ((mkRat (151131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 8⟩), [31, 251, 37, 236, 250], ⟨areaIndex (2, 3, 9), true, ((mkRat (269303) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [18, 245, 264, 7, 129, 43, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (99281) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [59, 51, 248, 245, 35, 1, 7], ⟨areaIndex (1, 7, 8), false, ((mkRat (81701) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [261, 18, 29, 0, 270, 257, 57], ⟨areaIndex (0, 2, 6), true, ((mkRat (98343) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [3, 264, 266, 256, 255, 18, 50], ⟨areaIndex (1, 2, 6), true, ((mkRat (13391) 100000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [29, 267, 270, 269, 272, 262, 234], ⟨areaIndex (0, 2, 4), true, ((mkRat (23313) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [248, 268, 35, 233, 249, 39, 271], ⟨areaIndex (3, 4, 9), true, ((mkRat (112377) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [3, 268, 7, 31, 274, 37, 265], ⟨areaIndex (2, 3, 4), true, ((mkRat (457141) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [254, 18, 264], ⟨areaIndex (1, 3, 8), true, ((mkRat (790089) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [59, 18, 264], ⟨areaIndex (3, 6, 8), false, ((mkRat (4043) 8000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [269, 31, 37], ⟨areaIndex (2, 3, 8), true, ((mkRat (455303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [275, 37, 268], ⟨areaIndex (3, 4, 8), true, ((mkRat (93777) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [276], ⟨areaIndex (1, 2, 4), false, ((mkRat (542859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [281, 29, 263, 273, 277, 279, 280], ⟨areaIndex (3, 6, 8), true, ((mkRat (516007) 1000000))⟩⟩]⟩, .interval 282 278⟩

def ppmp_node_rmmmmpppmEndInput : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmpppmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpppmEndSignData1 : List SignStep := (ppmp_node_rmmmmpppmEnd.signs.drop 0).take 8
def ppmp_node_rmmmmpppmEndFacts1 : List SFact := ppmp_node_rmmmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpppmEndFacts0
theorem ppmp_node_rmmmmpppmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts0 ppmp_node_rmmmmpppmEndSignData1 = some ppmp_node_rmmmmpppmEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmpppmEndSignData2 : List SignStep := (ppmp_node_rmmmmpppmEnd.signs.drop 8).take 8
def ppmp_node_rmmmmpppmEndFacts2 : List SFact := ppmp_node_rmmmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpppmEndFacts1
theorem ppmp_node_rmmmmpppmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts1 ppmp_node_rmmmmpppmEndSignData2 = some ppmp_node_rmmmmpppmEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmpppmEndSignData3 : List SignStep := (ppmp_node_rmmmmpppmEnd.signs.drop 16).take 6
def ppmp_node_rmmmmpppmEndFacts3 : List SFact := ppmp_node_rmmmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpppmEndFacts2
theorem ppmp_node_rmmmmpppmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts2 ppmp_node_rmmmmpppmEndSignData3 = some ppmp_node_rmmmmpppmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts0 ppmp_node_rmmmmpppmEnd.signs = some ppmp_node_rmmmmpppmEndFacts3 := by
  let chunks := ppmp_node_rmmmmpppmEndSignData1 ++ (ppmp_node_rmmmmpppmEndSignData2 ++ (ppmp_node_rmmmmpppmEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts0 steps = some ppmp_node_rmmmmpppmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpppmEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmpppmEndSigns2_checked (ppmp_node_rmmmmpppmEndSigns3_checked)))

theorem ppmp_node_rmmmmpppmEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds8_checked :
    (listSlice ppmp_node_rmmmmpppmEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndSeeds_checked : ppmp_node_rmmmmpppmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpppmEndSeeds0_checked, ppmp_node_rmmmmpppmEndSeeds1_checked, ppmp_node_rmmmmpppmEndSeeds2_checked, ppmp_node_rmmmmpppmEndSeeds3_checked, ppmp_node_rmmmmpppmEndSeeds4_checked, ppmp_node_rmmmmpppmEndSeeds5_checked, ppmp_node_rmmmmpppmEndSeeds6_checked, ppmp_node_rmmmmpppmEndSeeds7_checked, ppmp_node_rmmmmpppmEndSeeds8_checked]

def ppmp_node_rmmmmpppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3251362101) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨27, true, ((mkRat (5930382497) 50000000000))⟩,
    ⟨29, true, ((mkRat (912696889) 5000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨47, true, ((mkRat (65168566861) 100000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (5666533801) 40000000000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (25376983441) 125000000000))⟩,
    ⟨17, false, ((mkRat (112543) 125000))⟩,
    ⟨18, false, ((mkRat (91718380909) 125000000000))⟩,
    ⟨23, false, ((mkRat (40100498667) 200000000000))⟩,
    ⟨24, false, ((mkRat (176383) 200000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨37, false, ((mkRat (20992094111) 40000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨78, false, ((mkRat (17121936247) 20000000000))⟩,
    ⟨124, false, ((mkRat (38208297043) 62500000000))⟩,
    ⟨128, false, ((mkRat (26697409931) 31250000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨137, false, ((mkRat (502531) 1000000))⟩,
    ⟨138, false, ((mkRat (167559624939) 200000000000))⟩,
    ⟨178, false, ((mkRat (343697944041) 500000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581796661469) 1000000000000))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨367, false, ((mkRat (316531) 1000000))⟩,
    ⟨168, false, ((mkRat (465799) 1000000))⟩,
    ⟨16, true, ((mkRat (68227) 500000))⟩,
    ⟨128, true, ((mkRat (15739) 50000))⟩,
    ⟨168, true, ((mkRat (90033) 500000))⟩,
    ⟨123, true, ((mkRat (189459) 1000000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨234, true, ((mkRat (306691) 1000000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨236, true, ((mkRat (94063) 1000000))⟩,
    ⟨239, true, ((mkRat (56971) 500000))⟩,
    ⟨248, true, ((mkRat (201877) 1000000))⟩,
    ⟨348, true, ((mkRat (312067) 1000000))⟩,
    ⟨189, true, ((mkRat (161253) 1000000))⟩,
    ⟨468, true, ((mkRat (110831) 1000000))⟩,
    ⟨247, true, ((mkRat (21121) 62500))⟩,
    ⟨46, true, ((mkRat (10519) 62500))⟩,
    ⟨26, true, ((mkRat (82393) 500000))⟩,
    ⟨67, true, ((mkRat (199211) 1000000))⟩,
    ⟨268, true, ((mkRat (158781) 1000000))⟩,
    ⟨267, true, ((mkRat (146939) 1000000))⟩,
    ⟨149, true, ((mkRat (107409) 1000000))⟩,
    ⟨347, true, ((mkRat (68289) 500000))⟩,
    ⟨346, true, ((mkRat (150429) 1000000))⟩,
    ⟨36, true, ((mkRat (193383) 1000000))⟩,
    ⟨367, true, ((mkRat (35127) 250000))⟩,
    ⟨247, true, ((mkRat (86437) 250000))⟩,
    ⟨269, true, ((mkRat (97453) 1000000))⟩,
    ⟨239, true, ((mkRat (140121) 1000000))⟩,
    ⟨468, true, ((mkRat (135387) 1000000))⟩,
    ⟨349, true, ((mkRat (36543) 250000))⟩,
    ⟨79, true, ((mkRat (63161) 250000))⟩,
    ⟨179, true, ((mkRat (3893) 25000))⟩,
    ⟨89, true, ((mkRat (51067) 250000))⟩,
    ⟨17, true, ((mkRat (85733) 200000))⟩,
    ⟨18, true, ((mkRat (5119) 12500))⟩,
    ⟨24, true, ((mkRat (42609) 100000))⟩,
    ⟨39, true, ((mkRat (65213) 200000))⟩,
    ⟨38, true, ((mkRat (623333) 1000000))⟩,
    ⟨48, true, ((mkRat (396691) 1000000))⟩,
    ⟨78, true, ((mkRat (68739) 125000))⟩,
    ⟨127, true, ((mkRat (332939) 1000000))⟩,
    ⟨129, true, ((mkRat (283453) 1000000))⟩,
    ⟨134, true, ((mkRat (336429) 1000000))⟩,
    ⟨137, true, ((mkRat (81627) 250000))⟩,
    ⟨178, true, ((mkRat (409973) 1000000))⟩,
    ⟨238, true, ((mkRat (326121) 1000000))⟩,
    ⟨348, true, ((mkRat (83043) 250000))⟩,
    ⟨147, true, ((mkRat (42791) 250000))⟩,
    ⟨468, true, ((mkRat (152559) 1000000))⟩,
    ⟨269, true, ((mkRat (17389) 125000))⟩,
    ⟨346, true, ((mkRat (6343) 40000))⟩,
    ⟨679, true, ((mkRat (59297) 500000))⟩,
    ⟨189, true, ((mkRat (11861) 62500))⟩,
    ⟨489, true, ((mkRat (110527) 1000000))⟩,
    ⟨67, true, ((mkRat (102929) 500000))⟩,
    ⟨236, true, ((mkRat (86223) 500000))⟩,
    ⟨239, true, ((mkRat (40449) 250000))⟩,
    ⟨368, true, ((mkRat (76601) 200000))⟩,
    ⟨689, true, ((mkRat (27597) 250000))⟩,
    ⟨16, true, ((mkRat (155613) 1000000))⟩,
    ⟨126, true, ((mkRat (24169) 250000))⟩,
    ⟨146, true, ((mkRat (5871) 62500))⟩,
    ⟨168, true, ((mkRat (12769) 62500))⟩,
    ⟨368, false, ((mkRat (510497) 1000000))⟩,
    ⟨468, true, ((mkRat (171683) 1000000))⟩,
    ⟨168, false, ((mkRat (180897) 500000))⟩,
    ⟨346, false, ((mkRat (386961) 1000000))⟩,
    ⟨367, true, ((mkRat (39897) 250000))⟩,
    ⟨39, false, ((mkRat (7873) 12500))⟩,
    ⟨49, true, ((mkRat (244817) 500000))⟩,
    ⟨149, true, ((mkRat (40411) 250000))⟩,
    ⟨39, true, ((mkRat (382023) 1000000))⟩,
    ⟨139, true, ((mkRat (39597) 100000))⟩,
    ⟨169, true, ((mkRat (113657) 1000000))⟩,
    ⟨239, true, ((mkRat (35047) 200000))⟩,
    ⟨369, true, ((mkRat (100051) 500000))⟩,
    ⟨47, true, ((mkRat (679543) 1000000))⟩,
    ⟨347, true, ((mkRat (5009) 31250))⟩,
    ⟨17, true, ((mkRat (454471) 1000000))⟩,
    ⟨18, true, ((mkRat (452917) 1000000))⟩,
    ⟨38, true, ((mkRat (679291) 1000000))⟩,
    ⟨48, true, ((mkRat (432987) 1000000))⟩,
    ⟨129, true, ((mkRat (69889) 200000))⟩,
    ⟨134, true, ((mkRat (345511) 1000000))⟩,
    ⟨137, true, ((mkRat (86397) 250000))⟩,
    ⟨189, false, ((mkRat (348829) 1000000))⟩,
    ⟨139, true, ((mkRat (406759) 1000000))⟩,
    ⟨178, true, ((mkRat (13703) 31250))⟩,
    ⟨238, true, ((mkRat (72247) 200000))⟩,
    ⟨348, true, ((mkRat (349699) 1000000))⟩,
    ⟨368, true, ((mkRat (40349) 100000))⟩,
    ⟨478, true, ((mkRat (296527) 1000000))⟩,
    ⟨678, true, ((mkRat (160991) 500000))⟩,
    ⟨28, true, ((mkRat (41667) 125000))⟩,
    ⟨16, true, ((mkRat (160389) 1000000))⟩,
    ⟨168, true, ((mkRat (209583) 1000000))⟩,
    ⟨123, true, ((mkRat (225229) 1000000))⟩,
    ⟨37, true, ((mkRat (156153) 1000000))⟩,
    ⟨234, true, ((mkRat (79191) 200000))⟩,
    ⟨347, true, ((mkRat (91301) 500000))⟩,
    ⟨346, true, ((mkRat (17561) 100000))⟩,
    ⟨248, true, ((mkRat (161987) 500000))⟩,
    ⟨348, true, ((mkRat (371517) 1000000))⟩,
    ⟨349, true, ((mkRat (293) 1600))⟩,
    ⟨146, true, ((mkRat (25843) 250000))⟩,
    ⟨168, true, ((mkRat (4263) 20000))⟩,
    ⟨189, true, ((mkRat (38807) 200000))⟩,
    ⟨489, true, ((mkRat (16461) 125000))⟩,
    ⟨239, true, ((mkRat (25201) 125000))⟩,
    ⟨46, true, ((mkRat (8673) 50000))⟩,
    ⟨367, true, ((mkRat (199599) 1000000))⟩,
    ⟨26, true, ((mkRat (35627) 200000))⟩,
    ⟨67, true, ((mkRat (257823) 1000000))⟩,
    ⟨126, true, ((mkRat (57383) 500000))⟩,
    ⟨347, true, ((mkRat (99147) 500000))⟩,
    ⟨346, true, ((mkRat (19311) 100000))⟩,
    ⟨124, true, ((mkRat (175387) 500000))⟩,
    ⟨147, true, ((mkRat (51251) 200000))⟩,
    ⟨28, true, ((mkRat (183223) 500000))⟩,
    ⟨267, true, ((mkRat (103527) 500000))⟩,
    ⟨268, true, ((mkRat (227187) 1000000))⟩,
    ⟨47, true, ((mkRat (171757) 250000))⟩,
    ⟨79, true, ((mkRat (301071) 1000000))⟩,
    ⟨179, true, ((mkRat (41359) 250000))⟩,
    ⟨279, true, ((mkRat (31587) 200000))⟩,
    ⟨89, true, ((mkRat (5303) 25000))⟩,
    ⟨17, true, ((mkRat (127803) 250000))⟩,
    ⟨18, true, ((mkRat (466539) 1000000))⟩,
    ⟨24, false, ((mkRat (396829) 500000))⟩,
    ⟨24, true, ((mkRat (88919) 200000))⟩,
    ⟨37, true, ((mkRat (8849) 50000))⟩,
    ⟨49, true, ((mkRat (25101) 50000))⟩,
    ⟨38, true, ((mkRat (687143) 1000000))⟩,
    ⟨48, true, ((mkRat (438143) 1000000))⟩,
    ⟨78, true, ((mkRat (606191) 1000000))⟩,
    ⟨127, true, ((mkRat (20741) 50000))⟩,
    ⟨128, true, ((mkRat (555103) 1000000))⟩,
    ⟨134, true, ((mkRat (194741) 500000))⟩,
    ⟨137, true, ((mkRat (385599) 1000000))⟩,
    ⟨138, true, ((mkRat (17741) 25000))⟩,
    ⟨178, true, ((mkRat (452471) 1000000))⟩,
    ⟨238, true, ((mkRat (48451) 125000))⟩,
    ⟨278, true, ((mkRat (68787) 200000))⟩,
    ⟨348, true, ((mkRat (407813) 1000000))⟩,
    ⟨478, true, ((mkRat (39711) 125000))⟩,
    ⟨124, false, ((mkRat (120809) 200000))⟩,
    ⟨469, true, ((mkRat (77453) 500000))⟩,
    ⟨346, true, ((mkRat (19771) 100000))⟩,
    ⟨678, true, ((mkRat (35723) 100000))⟩,
    ⟨139, false, ((mkRat (105521) 200000))⟩,
    ⟨189, true, ((mkRat (204623) 1000000))⟩,
    ⟨489, true, ((mkRat (67139) 500000))⟩,
    ⟨368, true, ((mkRat (441027) 1000000))⟩,
    ⟨369, true, ((mkRat (220719) 1000000))⟩,
    ⟨689, true, ((mkRat (29507) 250000))⟩,
    ⟨16, true, ((mkRat (17089) 100000))⟩,
    ⟨46, true, ((mkRat (34969) 200000))⟩,
    ⟨146, true, ((mkRat (59751) 500000))⟩,
    ⟨168, true, ((mkRat (215063) 1000000))⟩,
    ⟨468, true, ((mkRat (192841) 1000000))⟩,
    ⟨36, true, ((mkRat (58653) 200000))⟩,
    ⟨126, true, ((mkRat (23887) 200000))⟩,
    ⟨367, true, ((mkRat (213307) 1000000))⟩,
    ⟨239, true, ((mkRat (53297) 250000))⟩,
    ⟨346, false, ((mkRat (183681) 500000))⟩,
    ⟨49, true, ((mkRat (65099) 125000))⟩,
    ⟨69, true, ((mkRat (138621) 1000000))⟩,
    ⟨149, true, ((mkRat (181597) 1000000))⟩,
    ⟨369, false, ((mkRat (299469) 1000000))⟩,
    ⟨39, true, ((mkRat (103229) 250000))⟩,
    ⟨129, true, ((mkRat (2027) 5000))⟩,
    ⟨139, true, ((mkRat (445953) 1000000))⟩,
    ⟨169, true, ((mkRat (120343) 1000000))⟩,
    ⟨369, true, ((mkRat (246637) 1000000))⟩,
    ⟨17, true, ((mkRat (521713) 1000000))⟩,
    ⟨18, true, ((mkRat (478953) 1000000))⟩,
    ⟨19, true, ((mkRat (214927) 500000))⟩,
    ⟨24, true, ((mkRat (22299) 50000))⟩,
    ⟨38, true, ((mkRat (179509) 250000))⟩,
    ⟨48, true, ((mkRat (230343) 500000))⟩,
    ⟨128, true, ((mkRat (112337) 200000))⟩,
    ⟨134, true, ((mkRat (102553) 250000))⟩,
    ⟨137, true, ((mkRat (399307) 1000000))⟩,
    ⟨138, true, ((mkRat (74909) 100000))⟩,
    ⟨189, false, ((mkRat (149423) 500000))⟩,
    ⟨139, true, ((mkRat (22999) 50000))⟩,
    ⟨238, true, ((mkRat (99797) 250000))⟩,
    ⟨348, true, ((mkRat (410403) 1000000))⟩,
    ⟨368, true, ((mkRat (91533) 200000))⟩,
    ⟨28, true, ((mkRat (36707) 100000))⟩,
    ⟨16, true, ((mkRat (172833) 1000000))⟩,
    ⟨123, true, ((mkRat (247143) 1000000))⟩,
    ⟨234, true, ((mkRat (109977) 250000))⟩,
    ⟨347, true, ((mkRat (241139) 1000000))⟩,
    ⟨346, true, ((mkRat (52021) 250000))⟩,
    ⟨24, true, ((mkRat (449551) 1000000))⟩,
    ⟨349, true, ((mkRat (220417) 1000000))⟩,
    ⟨146, true, ((mkRat (5269) 40000))⟩,
    ⟨168, true, ((mkRat (3741) 15625))⟩,
    ⟨89, false, ((mkRat (31861) 100000))⟩,
    ⟨238, true, ((mkRat (407909) 1000000))⟩,
    ⟨39, true, ((mkRat (460261) 1000000))⟩,
    ⟨489, true, ((mkRat (151131) 1000000))⟩,
    ⟨239, true, ((mkRat (269303) 1000000))⟩,
    ⟨46, true, ((mkRat (99281) 500000))⟩,
    ⟨178, false, ((mkRat (81701) 125000))⟩,
    ⟨26, true, ((mkRat (98343) 500000))⟩,
    ⟨126, true, ((mkRat (13391) 100000))⟩,
    ⟨24, true, ((mkRat (23313) 50000))⟩,
    ⟨349, true, ((mkRat (112377) 500000))⟩,
    ⟨234, true, ((mkRat (457141) 1000000))⟩,
    ⟨138, true, ((mkRat (790089) 1000000))⟩,
    ⟨368, false, ((mkRat (4043) 8000))⟩,
    ⟨238, true, ((mkRat (455303) 1000000))⟩,
    ⟨348, true, ((mkRat (93777) 200000))⟩,
    ⟨124, false, ((mkRat (542859) 1000000))⟩,
    ⟨368, true, ((mkRat (516007) 1000000))⟩]
theorem ppmp_node_rmmmmpppmEndRecords_eq : ppmp_node_rmmmmpppmEndRecords = ppmp_node_rmmmmpppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpppmEndArea0_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea1_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea2_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea3_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea4_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea5_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea6_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea7_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea8_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea9_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea10_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea11_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea12_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea13_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea14_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea15_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea16_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea17_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea18_checked :
    ppmp_node_rmmmmpppmEnd.area.checkSlice .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 ppmp_node_rmmmmpppmEndRecords (216,2) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpppmEndArea_checked :
    ppmp_node_rmmmmpppmEnd.area.check .ppmp ppmp_node_rmmmmpppmEndInput ppmp_node_rmmmmpppmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 2)] ppmp_node_rmmmmpppmEndRecords_eq (by decide +kernel) ppmp_node_rmmmmpppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpppmEndArea0_checked, ppmp_node_rmmmmpppmEndArea1_checked, ppmp_node_rmmmmpppmEndArea2_checked, ppmp_node_rmmmmpppmEndArea3_checked, ppmp_node_rmmmmpppmEndArea4_checked, ppmp_node_rmmmmpppmEndArea5_checked, ppmp_node_rmmmmpppmEndArea6_checked, ppmp_node_rmmmmpppmEndArea7_checked, ppmp_node_rmmmmpppmEndArea8_checked, ppmp_node_rmmmmpppmEndArea9_checked, ppmp_node_rmmmmpppmEndArea10_checked, ppmp_node_rmmmmpppmEndArea11_checked, ppmp_node_rmmmmpppmEndArea12_checked, ppmp_node_rmmmmpppmEndArea13_checked, ppmp_node_rmmmmpppmEndArea14_checked, ppmp_node_rmmmmpppmEndArea15_checked, ppmp_node_rmmmmpppmEndArea16_checked, ppmp_node_rmmmmpppmEndArea17_checked, ppmp_node_rmmmmpppmEndArea18_checked]

theorem ppmp_node_rmmmmpppmEnd_checked : ppmp_node_rmmmmpppmEnd.check .ppmp ppmp_node_rmmmmpppmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmmmpppmEndSigns_checked ppmp_node_rmmmmpppmEndArea_checked
  rw [← ppmp_node_rmmmmpppmEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmpppm : Branch :=
  .area ppmp_node_rmmmmpppmEnd

theorem ppmp_node_rmmmmpppm_checked : ppmp_node_rmmmmpppm.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmpppmEnd.check .ppmp ppmp_node_rmmmmpppmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
