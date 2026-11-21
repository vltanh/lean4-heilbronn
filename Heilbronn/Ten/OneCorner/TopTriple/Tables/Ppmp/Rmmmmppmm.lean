module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmppmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmppmmStage0 : Stage :=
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
   ⟨[(.floor (0, 1, 2) false, ((mkRat (21074238653) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (5930382497) 50000000000))),
    (.floor (0, 2, 8) true, ((mkRat (140503581647) 500000000000))),
    (.floor (0, 2, 9) true, ((mkRat (912696889) 5000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (112543) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (25376983441) 125000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (112543) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (91718380909) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (40100498667) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20992094111) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (17121936247) 20000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (62508500703) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (26697409931) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (502531) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167559624939) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (343697944041) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581796661469) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (2224) 3125))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (1, 3, 7) 6), [61, 18, 24], ⟨areaIndex (3, 6, 7), false, ((mkRat (316531) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [62, 37, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (465799) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [65, 33, 40], ⟨areaIndex (2, 3, 9), false, ((mkRat (395797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 26, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (90033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 9, 35, 4, 64], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [28, 9, 36, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (306691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [36, 73, 38, 9, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [74, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (28841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [29, 9, 34, 5, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (191173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [75, 11, 41, 9, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (312067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [75, 12, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (65077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 3⟩), [28, 3, 20, 7, 53], ⟨areaIndex (1, 2, 8), true, ((mkRat (71981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [33, 20, 40, 80, 65], ⟨areaIndex (1, 8, 9), true, ((mkRat (981) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [31, 40, 33, 79, 71], ⟨areaIndex (4, 8, 9), true, ((mkRat (48069) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [41, 4, 32, 9, 30, 73, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (349873) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 14, 24, 10, 19, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (67161) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 14, 24, 10, 19, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (31137) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [74, 13, 34, 7, 29, 10, 55], ⟨areaIndex (2, 3, 6), true, ((mkRat (68091) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [41, 18, 38, 21, 78, 24, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (68289) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [72, 5, 13, 76, 85, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (163017) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [37, 5, 13, 74, 10, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (265989) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [43, 5, 14, 29, 13, 83, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (242521) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 6 8), [88, 33, 72, 8, 13, 16, 49], ⟨areaIndex (2, 6, 9), true, ((mkRat (5041) 50000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 7 9), [83, 40, 42, 28, 31, 38, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (132621) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [28, 42, 40, 83, 33, 87, 68], ⟨areaIndex (2, 3, 9), true, ((mkRat (1761) 12500))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [18, 41, 84, 22, 24, 78, 61], ⟨areaIndex (4, 6, 8), true, ((mkRat (67121) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [19, 82, 38, 23, 20, 42, 63], ⟨areaIndex (3, 4, 9), true, ((mkRat (18187) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [17, 90, 9, 24, 47, 69, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (101777) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 96, 74, 90, 5, 84, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (14031) 100000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [17, 43, 78, 24, 22, 84, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (71231) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 43, 83, 13, 6, 94, 54], ⟨areaIndex (2, 6, 8), true, ((mkRat (20949) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 43, 87, 13, 73, 94, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (153131) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 11, 39, 10, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (63161) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 39, 20, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (3893) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 82, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (204709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 88, 90], ⟨areaIndex (0, 1, 7), true, ((mkRat (249269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [72, 88, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (436083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [95, 9, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (325389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 106, 103], ⟨areaIndex (0, 3, 8), true, ((mkRat (311549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 77, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (83683) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [101, 103, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (550353) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [91, 15, 25], ⟨areaIndex (1, 2, 9), true, ((mkRat (14341) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [84, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (160161) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [102, 81, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (5071) 12500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [86, 29, 34], ⟨areaIndex (2, 3, 4), true, ((mkRat (161091) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [93, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (2043) 6250))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 97, 98], ⟨areaIndex (2, 4, 7), true, ((mkRat (93943) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 99, 94], ⟨areaIndex (2, 4, 8), true, ((mkRat (197417) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [92, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (318621) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [95, 40, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (167317) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 82, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (141069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [48, 24, 90, 88, 108, 22, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (80429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 72, 13, 88, 8, 110, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (139539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 77, 89, 101, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (10801) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 2, true⟩, [53, 40, 103, 106, 0, 58, 59], ⟨areaIndex (1, 2, 9), false, ((mkRat (352209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 103, 106, 105, 20], ⟨areaIndex (1, 8, 9), true, ((mkRat (96353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 7, false⟩, [55, 120, 13, 77, 6, 115, 117], ⟨areaIndex (2, 6, 7), true, ((mkRat (101073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [57, 45, 103, 101, 4, 27, 114], ⟨areaIndex (2, 3, 9), true, ((mkRat (8101) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 9), 6, 3, 7, false⟩, [123, 121, 25, 15, 111, 27, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (13803) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [61, 127, 24, 18, 1, 104], ⟨areaIndex (0, 1, 6), true, ((mkRat (5267) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 127, 24, 18, 20, 112], ⟨areaIndex (1, 6, 8), true, ((mkRat (20351) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 127, 24, 18, 22, 118, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (2159) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [65, 40, 33, 126, 4, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (7873) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [65, 40, 33, 126, 5, 9, 108], ⟨areaIndex (0, 4, 9), true, ((mkRat (497901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 2, 4, false⟩, [65, 40, 33, 126, 64, 66], ⟨areaIndex (2, 4, 9), false, ((mkRat (294869) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [65, 40, 33, 126, 116, 118], ⟨areaIndex (4, 8, 9), true, ((mkRat (23321) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 134, 42, 9, 73, 107], ⟨areaIndex (0, 3, 9), true, ((mkRat (19099) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, false⟩, [68, 45, 134, 42, 54, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (749909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [68, 45, 134, 42, 17, 111, 20], ⟨areaIndex (1, 3, 9), true, ((mkRat (91229) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 134, 42, 21, 24, 129], ⟨areaIndex (1, 6, 9), true, ((mkRat (113339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [68, 45, 134, 42, 113, 27, 114], ⟨areaIndex (2, 3, 9), true, ((mkRat (89113) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [68, 45, 134, 42, 34, 127, 100], ⟨areaIndex (3, 6, 9), true, ((mkRat (142641) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (948735756037) 1000000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (97004896283) 100000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [9, 52], ⟨areaIndex (0, 4, 7), true, ((mkRat (679543) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 7, 8, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (307676834109) 500000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (1, 3, 4), areaIndex (3, 4, 7), (mkRat (20164) 15625)⟩, [111, 60], ⟨areaIndex (3, 4, 7), true, ((mkRat (39313) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [129, 128, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (232527) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 135, 103], ⟨areaIndex (0, 3, 8), true, ((mkRat (679689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [130, 77, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (456893) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [127, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (32403) 100000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [102, 124, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (220713) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [139, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (182113) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 125, 98], ⟨areaIndex (2, 4, 7), true, ((mkRat (54701) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 99, 130], ⟨areaIndex (2, 4, 8), true, ((mkRat (13541) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [95, 40, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (355101) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 140, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (328641) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 134, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (60521) 200000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 122, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (29401) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 141, 5, 73, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (24909) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 145, 5, 144, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (20251) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 132, 5, 135, 51], ⟨areaIndex (0, 2, 9), true, ((mkRat (102383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [17, 147, 146, 22, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (18297) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 147, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (1681) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [148, 1, 20, 4, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (22653) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 9, 142, 4, 64], ⟨areaIndex (0, 3, 7), true, ((mkRat (6229) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [148, 9, 151, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (9987) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [95, 161, 39, 9, 131], ⟨areaIndex (3, 4, 7), true, ((mkRat (8803) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 8, 9⟩), [148, 137, 40, 160, 62], ⟨areaIndex (2, 3, 9), true, ((mkRat (18379) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [162, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (152929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [163, 145, 153, 9, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (1184) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [163, 132, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (181323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 143, 20, 103, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (195549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [167, 103, 40, 132, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (132451) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [146, 145, 38, 2, 147, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (68691) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [165, 13, 29, 143, 21, 156, 55], ⟨areaIndex (1, 2, 6), true, ((mkRat (117749) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 109, 24, 144, 146, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (196973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [18, 103, 138, 144, 137, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (88593) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 6 7), [21, 109, 24, 145, 158, 13, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (30171) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [159, 5, 13, 165, 143, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (40303) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [152, 5, 13, 162, 144, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (329893) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [154, 5, 109, 29, 13, 149, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (37259) 125000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 174, 162, 177, 5, 172, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (108009) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [17, 154, 166, 24, 22, 172, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (20229) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 130, 162, 13, 5, 152, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (2964) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 145, 39, 144, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (304621) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [162, 45, 150, 39, 148, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (174859) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 169, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (104911) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 175, 177], ⟨areaIndex (0, 1, 7), true, ((mkRat (592587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [159, 175, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (1577) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 135, 183], ⟨areaIndex (0, 3, 8), true, ((mkRat (342401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [181, 183, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (607443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [178, 171, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (426767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [121, 171, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (370627) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [172, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (382973) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [173, 18, 138], ⟨areaIndex (1, 3, 9), true, ((mkRat (15341) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [102, 168, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (444269) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [164, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (36979) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 178, 179], ⟨areaIndex (2, 4, 7), true, ((mkRat (9417) 20000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 180, 130], ⟨areaIndex (2, 4, 8), true, ((mkRat (56927) 125000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [182, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (360859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [167, 40, 169], ⟨areaIndex (3, 4, 8), true, ((mkRat (203387) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 173, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (181593) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 169, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (318451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [48, 24, 177, 175, 145, 22, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (22631) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 159, 13, 175, 157, 189, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (32039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 77, 176, 181, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (112897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 183, 135, 185, 20], ⟨areaIndex (1, 8, 9), true, ((mkRat (101589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 7, false⟩, [55, 200, 13, 77, 155, 194, 196], ⟨areaIndex (2, 6, 7), true, ((mkRat (114277) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 2, false⟩, [61, 172, 24, 18, 160, 188], ⟨areaIndex (1, 2, 6), true, ((mkRat (120901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 172, 24, 18, 20, 192], ⟨areaIndex (1, 6, 8), true, ((mkRat (210651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 172, 24, 18, 22, 197, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (19279) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [62, 40, 203, 191, 160, 193], ⟨areaIndex (2, 3, 9), true, ((mkRat (194427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [65, 40, 33, 208, 5, 9, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (127821) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [65, 40, 33, 208, 195, 197], ⟨areaIndex (4, 8, 9), true, ((mkRat (6891) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [68, 45, 210, 42, 5, 155, 156], ⟨areaIndex (0, 2, 9), true, ((mkRat (53403) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 210, 42, 9, 161, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (199527) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 210, 42, 21, 24, 206], ⟨areaIndex (1, 6, 9), true, ((mkRat (114653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [68, 45, 210, 42, 162, 27, 193], ⟨areaIndex (2, 3, 9), true, ((mkRat (4007) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [206, 175, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (252583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 212, 183], ⟨areaIndex (0, 3, 8), true, ((mkRat (175469) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [207, 77, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (476963) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [204, 205, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (88491) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [173, 18, 213], ⟨areaIndex (1, 3, 9), true, ((mkRat (384839) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [102, 203, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (225949) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [214, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (7727) 20000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 204, 179], ⟨areaIndex (2, 4, 7), true, ((mkRat (241693) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 180, 207], ⟨areaIndex (2, 4, 8), true, ((mkRat (237743) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [167, 40, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (412143) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 210, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (16191) 50000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 202, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (298897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 184, 52, 47, 54], ⟨areaIndex (0, 1, 3), true, ((mkRat (234867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 170, 5, 161, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (128979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 217, 5, 216, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (167539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [17, 220, 190, 22, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (193001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 220, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (212063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [221, 227, 20, 4, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (259607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [221, 9, 224, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (213613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [224, 190, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (27421) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [233, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (77769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [234, 217, 225, 9, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (212283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [234, 209, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (206579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 215, 20, 183, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (20323) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [237, 183, 40, 209, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (144313) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 190, 217, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (654969) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [190, 217, 38, 2, 220, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (92511) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 187, 24, 216, 190, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (53623) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [18, 183, 213, 216, 219, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (46261) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 6 7), [21, 187, 24, 217, 230, 13, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (161907) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 231, 221, 175, 229, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (135847) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [221, 102, 40, 218, 33, 190, 240], ⟨areaIndex (2, 3, 9), true, ((mkRat (209059) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [231, 5, 13, 235, 215, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (52053) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [198, 5, 13, 233, 216, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (22267) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [226, 5, 187, 29, 13, 222, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (314323) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 244, 233, 249, 5, 242, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (119841) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [17, 226, 236, 24, 22, 242, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (42619) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 207, 233, 13, 5, 198, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (208477) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 217, 39, 216, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (155397) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [233, 45, 223, 39, 221, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (37661) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 239, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (211493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 247, 249], ⟨areaIndex (0, 1, 7), true, ((mkRat (123107) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [231, 247, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (20531) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (99027) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [237, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (262737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [237, 9, 136], ⟨areaIndex (0, 3, 9), true, ((mkRat (81081) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 260, 255], ⟨areaIndex (0, 3, 8), true, ((mkRat (354949) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [253, 255, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (615287) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [250, 245, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (468529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [201, 245, 213], ⟨areaIndex (1, 2, 9), true, ((mkRat (82139) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [242, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (100123) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [243, 18, 213], ⟨areaIndex (1, 3, 9), true, ((mkRat (392697) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [102, 238, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (9039) 20000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [246, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (395059) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 252, 207], ⟨areaIndex (2, 4, 8), true, ((mkRat (494267) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [254, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (74861) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [237, 40, 239], ⟨areaIndex (3, 4, 8), true, ((mkRat (110973) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 243, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (92761) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 239, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (330313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 231, 13, 247, 228, 263, 270], ⟨areaIndex (2, 6, 7), true, ((mkRat (24163) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 231, 13, 247, 211, 264, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (269) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 77, 248, 253, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (113477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 40, 255, 260, 2, 17, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (134509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 255, 260, 257, 20], ⟨areaIndex (1, 8, 9), true, ((mkRat (205249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 242, 24, 18, 20, 267], ⟨areaIndex (1, 6, 8), true, ((mkRat (212073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 242, 24, 18, 22, 271, 273], ⟨areaIndex (4, 6, 8), true, ((mkRat (40371) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [62, 40, 278, 266, 232, 268], ⟨areaIndex (2, 3, 9), true, ((mkRat (213991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [65, 40, 33, 281, 269, 271], ⟨areaIndex (4, 8, 9), true, ((mkRat (37491) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 282, 42, 9, 258, 261], ⟨areaIndex (0, 3, 9), true, ((mkRat (21521) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 282, 42, 21, 24, 279], ⟨areaIndex (1, 6, 9), true, ((mkRat (22983) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [279, 247, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (102657) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 283, 255], ⟨areaIndex (0, 3, 8), true, ((mkRat (734913) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [280, 77, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (121507) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [274, 245, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (470477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [243, 18, 284], ⟨areaIndex (1, 3, 9), true, ((mkRat (392959) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [102, 278, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (453969) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [281, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (399991) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 252, 280], ⟨areaIndex (2, 4, 8), true, ((mkRat (125833) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [237, 40, 282], ⟨areaIndex (3, 4, 8), true, ((mkRat (449543) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 282, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (83991) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 276, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (299477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 256, 52, 47, 54], ⟨areaIndex (0, 1, 3), true, ((mkRat (246089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 241, 5, 258, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (151483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 287, 5, 286, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (349591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 259, 5, 283, 51], ⟨areaIndex (0, 2, 9), true, ((mkRat (227389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [20, 24, 18, 290, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (106223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [291, 296, 20, 4, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (275841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [291, 9, 293, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (444553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [293, 265, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (49173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [302, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (157167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [303, 287, 294, 9, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (451769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [303, 259, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (224141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 285, 20, 255, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (821) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [306, 255, 40, 259, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (152853) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [294, 4, 270, 9, 292, 258, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (512883) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 265, 287, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (128467) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [265, 287, 38, 2, 290, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (37837) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 262, 24, 286, 265, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (110947) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 262, 24, 286, 265, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (51437) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [18, 255, 284, 286, 289, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (191709) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 300, 291, 247, 298, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (35759) 250000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [291, 102, 40, 288, 33, 265, 310], ⟨areaIndex (2, 3, 9), true, ((mkRat (223071) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [300, 5, 13, 304, 313, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (26231) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [272, 5, 13, 302, 286, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (367369) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [295, 5, 262, 29, 13, 309, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (19971) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 251, 302, 319, 5, 312, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (125699) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [17, 295, 305, 24, 22, 312, 62], ⟨areaIndex (4, 6, 7), true, ((mkRat (17451) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 280, 302, 13, 5, 272, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (214207) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 287, 39, 286, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (19809) 62500))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [302, 45, 292, 39, 291, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (6153) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 308, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (42539) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 317, 319], ⟨areaIndex (0, 1, 7), true, ((mkRat (38899) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [300, 317, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (257647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [303, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (224551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [306, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (135759) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 283, 325], ⟨areaIndex (0, 3, 8), true, ((mkRat (147223) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [323, 325, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (622639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [320, 315, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (243717) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [275, 315, 284], ⟨areaIndex (1, 2, 9), true, ((mkRat (106519) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [312, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (203947) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [314, 18, 284], ⟨areaIndex (1, 3, 9), true, ((mkRat (49953) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 335, 307], ⟨areaIndex (1, 3, 8), true, ((mkRat (348937) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [102, 307, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (45397) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [316, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (409071) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 322, 280], ⟨areaIndex (2, 4, 8), true, ((mkRat (254531) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [324, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (23931) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [306, 40, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (234997) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 314, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (377709) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 308, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (338853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [48, 24, 319, 317, 329, 277, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (154217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 300, 13, 317, 297, 332, 340], ⟨areaIndex (2, 6, 7), true, ((mkRat (130123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 300, 13, 317, 299, 333, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (87063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 77, 318, 323, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (14257) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 40, 325, 283, 2, 17, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (26949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 325, 283, 327, 336], ⟨areaIndex (1, 8, 9), true, ((mkRat (207197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 312, 24, 18, 336, 337], ⟨areaIndex (1, 6, 8), true, ((mkRat (213163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 312, 24, 18, 22, 341, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (104133) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [62, 40, 349, 335, 301, 338], ⟨areaIndex (2, 3, 9), true, ((mkRat (225743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [65, 40, 33, 352, 339, 341], ⟨areaIndex (4, 8, 9), true, ((mkRat (156501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 352, 322, 342], ⟨areaIndex (6, 8, 9), true, ((mkRat (94617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [133, 344, 346, 29, 5, 329], ⟨areaIndex (0, 4, 6), true, ((mkRat (19259) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 353, 42, 9, 328, 330], ⟨areaIndex (0, 3, 9), true, ((mkRat (451989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 353, 42, 21, 24, 350], ⟨areaIndex (1, 6, 9), true, ((mkRat (23023) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [350, 317, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (516011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 356, 325], ⟨areaIndex (0, 3, 8), true, ((mkRat (189421) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [351, 355, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (15433) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [345, 315, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (248141) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 335, 349], ⟨areaIndex (1, 3, 8), true, ((mkRat (699821) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [314, 18, 357], ⟨areaIndex (1, 3, 9), true, ((mkRat (24989) 62500))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [102, 349, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (455917) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [352, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (411743) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 322, 351], ⟨areaIndex (2, 4, 8), true, ((mkRat (515473) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [306, 40, 353], ⟨areaIndex (3, 4, 8), true, ((mkRat (236821) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 314, 354], ⟨areaIndex (3, 6, 8), true, ((mkRat (189663) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 353, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (342501) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 347, 354], ⟨areaIndex (6, 7, 8), true, ((mkRat (301673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 326, 52, 47, 54], ⟨areaIndex (0, 1, 3), true, ((mkRat (124719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 311, 5, 328, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (32801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 360, 5, 359, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (359743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [4, 329, 5, 356, 51], ⟨areaIndex (0, 2, 9), true, ((mkRat (237959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [362, 24, 18, 364, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (53471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [365, 371, 362, 4, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (142713) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [365, 9, 367, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (458683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [367, 334, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (261569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [377, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (4953) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [378, 329, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (237383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 358, 362, 325, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (41541) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [33, 368, 322, 40, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (23719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [380, 325, 40, 329, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (80173) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [369, 4, 340, 9, 366, 328, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (21563) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 334, 360, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (317589) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [334, 360, 38, 2, 364, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (767051) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 331, 24, 359, 334, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (4533) 20000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 331, 24, 359, 334, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (131349) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [18, 325, 357, 359, 363, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (39301) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 375, 365, 317, 373, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (73733) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [365, 102, 40, 361, 33, 334, 385], ⟨areaIndex (2, 3, 9), true, ((mkRat (14583) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [375, 5, 13, 379, 388, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (3317) 15625))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [368, 5, 13, 377, 359, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (376951) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [370, 5, 331, 29, 13, 384, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (325181) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [4, 321, 377, 394, 5, 387, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (260927) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 351, 377, 13, 5, 368, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (219563) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 360, 39, 359, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (160707) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 39, 362, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (15657) 100000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [377, 45, 366, 39, 365, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (4049) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 383, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (171) 800))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [378, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (48051) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [380, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (278139) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 356, 400], ⟨areaIndex (0, 3, 8), true, ((mkRat (758739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [397, 400, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (157041) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [395, 390, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (501393) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [346, 390, 357], ⟨areaIndex (1, 2, 9), true, ((mkRat (436707) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [387, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (8253) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [389, 18, 357], ⟨areaIndex (1, 3, 9), true, ((mkRat (20231) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 408, 381], ⟨areaIndex (1, 3, 8), true, ((mkRat (28213) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [398, 381, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (18291) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [391, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (6552) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 396, 351], ⟨areaIndex (2, 4, 8), true, ((mkRat (520829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [399, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (7769) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [380, 40, 383], ⟨areaIndex (3, 4, 8), true, ((mkRat (490729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 389, 382], ⟨areaIndex (3, 6, 8), true, ((mkRat (384381) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 383, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (173173) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [48, 24, 394, 392, 402, 348, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (15593) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 375, 13, 392, 372, 405, 413], ⟨areaIndex (2, 6, 7), true, ((mkRat (33963) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 375, 13, 392, 374, 406, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (89409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 355, 393, 397, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (28619) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 40, 400, 356, 2, 17, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (16869) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 400, 356, 388, 409], ⟨areaIndex (1, 8, 9), true, ((mkRat (105323) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 387, 24, 18, 409, 410], ⟨areaIndex (1, 6, 8), true, ((mkRat (107577) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 387, 24, 18, 22, 414, 416], ⟨areaIndex (4, 6, 8), true, ((mkRat (21349) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [62, 40, 422, 408, 376, 411], ⟨areaIndex (2, 3, 9), true, ((mkRat (1171) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [65, 40, 33, 425, 412, 414], ⟨areaIndex (4, 8, 9), true, ((mkRat (161697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 425, 396, 415], ⟨areaIndex (6, 8, 9), true, ((mkRat (4827) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [133, 417, 419, 29, 5, 402], ⟨areaIndex (0, 4, 6), true, ((mkRat (97933) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [68, 45, 426, 42, 5, 372, 373], ⟨areaIndex (0, 2, 9), true, ((mkRat (122561) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 426, 42, 9, 401, 403], ⟨areaIndex (0, 3, 9), true, ((mkRat (116519) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 426, 42, 21, 24, 423], ⟨areaIndex (1, 6, 9), true, ((mkRat (57741) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 430, 400], ⟨areaIndex (0, 3, 8), true, ((mkRat (386413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [424, 428, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (125589) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [418, 390, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (51217) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 408, 422], ⟨areaIndex (1, 3, 8), true, ((mkRat (354133) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [389, 18, 431], ⟨areaIndex (1, 3, 9), true, ((mkRat (404987) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [398, 422, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (57527) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [425, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (2101) 5000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 396, 424], ⟨areaIndex (2, 4, 8), true, ((mkRat (526053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [380, 40, 426], ⟨areaIndex (3, 4, 8), true, ((mkRat (6151) 12500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 389, 427], ⟨areaIndex (3, 6, 8), true, ((mkRat (77209) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [42, 426, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (347697) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 420, 427], ⟨areaIndex (6, 7, 8), true, ((mkRat (19001) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 386, 5, 401, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (42867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 433, 5, 432, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (91701) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [435, 24, 18, 437, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (216243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [438, 9, 440, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (468959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [440, 407, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (13667) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [447, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (79731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [448, 402, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (30963) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 388, 435, 400, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (211309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [33, 441, 396, 40, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (48403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [450, 400, 40, 402, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (166201) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [442, 4, 413, 9, 439, 401, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (556369) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 407, 433, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (125801) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [407, 433, 38, 2, 437, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (77891) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 404, 24, 432, 407, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (14367) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 404, 24, 432, 407, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (106573) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [18, 400, 431, 432, 436, 13, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (40011) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 446, 438, 392, 445, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (30269) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [438, 398, 40, 434, 33, 407, 455], ⟨areaIndex (2, 3, 9), true, ((mkRat (241331) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [446, 5, 13, 449, 458, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (107373) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [441, 5, 13, 447, 432, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (192067) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [443, 5, 404, 29, 13, 454, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (32951) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 424, 447, 13, 5, 441, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (223799) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 433, 39, 432, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (81217) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 39, 435, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (39451) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [447, 45, 439, 39, 438, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (51683) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 453, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (107287) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [448, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (126013) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [450, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (566599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 430, 469], ⟨areaIndex (0, 3, 8), true, ((mkRat (15473) 20000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [466, 469, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (316221) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [418, 460, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (516049) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [419, 460, 431], ⟨areaIndex (1, 2, 9), true, ((mkRat (89129) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [457, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (6498) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [459, 18, 431], ⟨areaIndex (1, 3, 9), true, ((mkRat (408537) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 477, 451], ⟨areaIndex (1, 3, 8), true, ((mkRat (356423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [467, 451, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (462113) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [461, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (427331) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [468, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (98183) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [450, 40, 453], ⟨areaIndex (3, 4, 8), true, ((mkRat (101381) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 459, 452], ⟨areaIndex (3, 6, 8), true, ((mkRat (389861) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 453, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (352201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [48, 24, 464, 462, 471, 421, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (157273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 446, 13, 462, 444, 474, 481], ⟨areaIndex (2, 6, 7), true, ((mkRat (279899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 446, 13, 462, 429, 475, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (2852) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 428, 463, 466, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (114801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 40, 469, 430, 2, 17, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (67557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 469, 430, 458, 478], ⟨areaIndex (1, 8, 9), true, ((mkRat (42739) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 457, 24, 18, 478, 479], ⟨areaIndex (1, 6, 8), true, ((mkRat (217441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 457, 24, 18, 22, 482, 484], ⟨areaIndex (4, 6, 8), true, ((mkRat (217567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 461, 465, 483], ⟨areaIndex (6, 8, 9), true, ((mkRat (98093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [133, 485, 487, 29, 5, 471], ⟨areaIndex (0, 4, 6), true, ((mkRat (7937) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [68, 45, 453, 42, 5, 444, 445], ⟨areaIndex (0, 2, 9), true, ((mkRat (125569) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [68, 45, 453, 42, 9, 470, 472], ⟨areaIndex (0, 3, 9), true, ((mkRat (476259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [68, 45, 453, 42, 21, 24, 491], ⟨areaIndex (1, 6, 9), true, ((mkRat (115903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 496, 469], ⟨areaIndex (0, 3, 8), true, ((mkRat (783833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [492, 494, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (7953) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [486, 460, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (131061) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 477, 490], ⟨areaIndex (1, 3, 8), true, ((mkRat (22351) 31250))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [467, 490, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (464499) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 465, 492], ⟨areaIndex (2, 4, 8), true, ((mkRat (267183) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 459, 493], ⟨areaIndex (3, 6, 8), true, ((mkRat (97787) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 488, 493], ⟨areaIndex (6, 7, 8), true, ((mkRat (152947) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 456, 5, 470, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (177451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 499, 5, 498, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (371979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [501, 24, 18, 502, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (54581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [480, 9, 482, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (477553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [482, 476, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (282591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [509, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (16027) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 54, 510, 499, 9], ⟨areaIndex (4, 7, 8), false, ((mkRat (99867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [510, 471, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (16001) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 458, 501, 469, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (53559) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [33, 504, 465, 40, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (98299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [513, 469, 40, 471, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (170881) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [484, 4, 481, 9, 503, 470, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (569843) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 476, 499, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (62439) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [476, 499, 38, 2, 502, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (394493) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 473, 24, 498, 476, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (116109) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 473, 24, 498, 476, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (538303) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 508, 480, 462, 507, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (154763) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [480, 467, 40, 500, 33, 476, 518], ⟨areaIndex (2, 3, 9), true, ((mkRat (124013) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [508, 5, 13, 511, 521, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (216759) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [504, 5, 13, 509, 498, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (97407) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [505, 5, 473, 29, 13, 517, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (332909) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [42, 525, 466, 34, 471, 520, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (25517) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 492, 509, 13, 5, 504, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (227101) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 499, 39, 498, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (65489) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 39, 501, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (158821) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [509, 45, 503, 39, 480, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (52561) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 516, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (215233) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [510, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (261277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [513, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (574911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 496, 532], ⟨areaIndex (0, 3, 8), true, ((mkRat (196123) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [529, 532, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (317839) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [486, 522, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (263831) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [487, 522, 497], ⟨areaIndex (1, 2, 9), true, ((mkRat (226597) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [520, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (209109) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [527, 18, 497], ⟨areaIndex (1, 3, 9), true, ((mkRat (413039) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 540, 514], ⟨areaIndex (1, 3, 8), true, ((mkRat (28811) 40000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [530, 514, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (466057) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [523, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (217013) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [531, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (99061) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [513, 40, 516], ⟨areaIndex (3, 4, 8), true, ((mkRat (519897) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 527, 515], ⟨areaIndex (3, 6, 8), true, ((mkRat (79087) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 516, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (356881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [48, 24, 526, 524, 534, 489, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (3167) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 508, 13, 524, 506, 537, 544], ⟨areaIndex (2, 6, 7), true, ((mkRat (286473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 508, 13, 524, 495, 538, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (92853) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 494, 525, 529, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (115043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 40, 532, 496, 2, 17, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (135243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 532, 496, 521, 541], ⟨areaIndex (1, 8, 9), true, ((mkRat (54103) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [53, 40, 532, 496, 9, 67], ⟨areaIndex (3, 4, 9), false, ((mkRat (33647) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 520, 24, 18, 541, 542], ⟨areaIndex (1, 6, 8), true, ((mkRat (109773) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 520, 24, 18, 22, 545, 547], ⟨areaIndex (4, 6, 8), true, ((mkRat (220837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 523, 528, 546], ⟨areaIndex (6, 8, 9), true, ((mkRat (12439) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [133, 548, 550, 29, 5, 534], ⟨areaIndex (0, 4, 6), true, ((mkRat (200483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [512, 45, 516, 42, 5, 506, 507], ⟨areaIndex (0, 2, 9), true, ((mkRat (256807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [512, 45, 516, 42, 9, 533, 535], ⟨areaIndex (0, 3, 9), true, ((mkRat (243381) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [512, 45, 516, 42, 21, 24, 555], ⟨areaIndex (1, 6, 9), true, ((mkRat (14571) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 560, 532], ⟨areaIndex (0, 3, 8), true, ((mkRat (158999) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [556, 558, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (6429) 12500))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [549, 522, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (133559) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 540, 553], ⟨areaIndex (1, 3, 8), true, ((mkRat (722451) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [530, 553, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (468233) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 528, 556], ⟨areaIndex (2, 4, 8), true, ((mkRat (270469) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 527, 557], ⟨areaIndex (3, 6, 8), true, ((mkRat (49581) 125000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 551, 557], ⟨areaIndex (6, 7, 8), true, ((mkRat (61511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 519, 5, 533, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (182223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 563, 5, 562, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (47137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [131, 54, 533, 534, 9], ⟨areaIndex (0, 7, 9), false, ((mkRat (242831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [565, 24, 18, 566, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (220351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [543, 9, 545, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (48553) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [545, 539, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (4539) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [574, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (8051) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 54, 575, 563, 9], ⟨areaIndex (4, 7, 8), false, ((mkRat (493463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [575, 534, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (131561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 521, 565, 532, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (108453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [33, 568, 528, 40, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (49853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [554, 572, 42, 560, 534], ⟨areaIndex (3, 7, 9), false, ((mkRat (25687) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [578, 532, 40, 534, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (34961) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [547, 4, 544, 9, 567, 533, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (290423) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 539, 563, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (620783) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [539, 563, 38, 2, 566, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (797299) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 536, 24, 562, 539, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (11717) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 536, 24, 562, 539, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (271611) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 573, 543, 524, 571, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (157903) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [543, 530, 40, 564, 33, 539, 584], ⟨areaIndex (2, 3, 9), true, ((mkRat (253729) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [573, 5, 13, 576, 587, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (27333) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [568, 5, 13, 574, 562, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (39529) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [569, 5, 536, 29, 13, 583, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (83931) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [42, 591, 529, 34, 534, 586, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (104087) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 556, 574, 13, 5, 568, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (7201) 31250))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 563, 39, 562, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (164927) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 39, 565, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (39969) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [574, 45, 567, 39, 543, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (213347) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 582, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (107893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 590, 592], ⟨areaIndex (0, 1, 7), true, ((mkRat (161847) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [575, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (134591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [545, 9, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (104191) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [578, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (582017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [581, 131, 595], ⟨areaIndex (0, 3, 7), false, ((mkRat (252741) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 560, 598], ⟨areaIndex (0, 3, 8), true, ((mkRat (198887) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [595, 598, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (7983) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [549, 588, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (16793) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [550, 588, 561], ⟨areaIndex (1, 2, 9), true, ((mkRat (460177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [586, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (21017) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [593, 18, 561], ⟨areaIndex (1, 3, 9), true, ((mkRat (208871) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 609, 579], ⟨areaIndex (1, 3, 8), true, ((mkRat (22739) 31250))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [596, 579, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (234891) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [589, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (439729) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [597, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (399347) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [578, 40, 582], ⟨areaIndex (3, 4, 8), true, ((mkRat (530927) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 593, 580], ⟨areaIndex (3, 6, 8), true, ((mkRat (5011) 12500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 582, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (72161) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [48, 24, 592, 590, 602, 552, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (4977) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 573, 13, 590, 570, 606, 613], ⟨areaIndex (2, 6, 7), true, ((mkRat (145971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 9, false⟩, [49, 573, 13, 590, 559, 607, 33], ⟨areaIndex (2, 6, 9), true, ((mkRat (188731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 558, 591, 595, 39, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (115269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 598, 560, 587, 610], ⟨areaIndex (1, 8, 9), true, ((mkRat (109497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [53, 40, 598, 560, 9, 67], ⟨areaIndex (3, 4, 9), false, ((mkRat (168049) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 586, 24, 18, 610, 611], ⟨areaIndex (1, 6, 8), true, ((mkRat (277) 1250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 586, 24, 18, 22, 614, 616], ⟨areaIndex (4, 6, 8), true, ((mkRat (44721) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 589, 594, 615], ⟨areaIndex (6, 8, 9), true, ((mkRat (20183) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [133, 617, 619, 29, 5, 602], ⟨areaIndex (0, 4, 6), true, ((mkRat (101119) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [577, 45, 582, 42, 9, 600, 604], ⟨areaIndex (0, 3, 9), true, ((mkRat (248227) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [577, 45, 582, 42, 21, 24, 623], ⟨areaIndex (1, 6, 9), true, ((mkRat (29309) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 627, 598], ⟨areaIndex (0, 3, 8), true, ((mkRat (20131) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [618, 588, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (108569) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 609, 621], ⟨areaIndex (1, 3, 8), true, ((mkRat (91217) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [593, 18, 628], ⟨areaIndex (1, 3, 9), true, ((mkRat (41841) 100000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [596, 621, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (47187) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 594, 624], ⟨areaIndex (2, 4, 8), true, ((mkRat (547037) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 593, 625], ⟨areaIndex (3, 6, 8), true, ((mkRat (402089) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 620, 625], ⟨areaIndex (6, 7, 8), true, ((mkRat (4831) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 599, 603, 47, 54], ⟨areaIndex (0, 1, 3), true, ((mkRat (263687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 585, 5, 600, 51], ⟨areaIndex (0, 2, 7), true, ((mkRat (93137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 601, 5, 629, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (95489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [131, 54, 600, 602, 9], ⟨areaIndex (0, 7, 9), false, ((mkRat (59857) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [631, 24, 18, 633, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (222373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [612, 637, 631, 4, 53], ⟨areaIndex (1, 2, 3), true, ((mkRat (316317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [612, 9, 614, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (246161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [614, 608, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (297347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 632, 40, 608, 62], ⟨areaIndex (3, 7, 9), true, ((mkRat (18621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [643, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (161659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 54, 644, 601, 9], ⟨areaIndex (4, 7, 8), false, ((mkRat (487669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [644, 602, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (269361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [622, 54, 42, 9, 602], ⟨areaIndex (3, 4, 7), false, ((mkRat (204289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 587, 631, 598, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (219469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [33, 635, 594, 40, 65], ⟨areaIndex (6, 8, 9), true, ((mkRat (25277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [622, 640, 42, 627, 602], ⟨areaIndex (3, 7, 9), false, ((mkRat (98599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [648, 598, 40, 602, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (89111) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [616, 4, 613, 9, 634, 600, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (295291) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 608, 601, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (616693) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 605, 24, 629, 608, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (236283) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 605, 24, 629, 608, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (273863) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [4, 641, 612, 590, 639, 18, 53], ⟨areaIndex (1, 2, 6), true, ((mkRat (160767) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [616, 18, 38, 21, 614, 24, 649], ⟨areaIndex (1, 6, 8), true, ((mkRat (224143) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [612, 596, 40, 630, 33, 608, 655], ⟨areaIndex (2, 3, 9), true, ((mkRat (259251) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [659, 5, 13, 646, 657, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (55379) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [635, 5, 13, 643, 629, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (400643) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [636, 5, 605, 29, 13, 654, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (4229) 12500))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [42, 662, 595, 34, 602, 656, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (1059) 5000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 624, 643, 13, 5, 635, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (233581) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 601, 645, 629, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (66481) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [17, 45, 22, 645, 631, 42, 67], ⟨areaIndex (1, 7, 9), true, ((mkRat (32191) 200000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [643, 45, 634, 645, 612, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (108077) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 653, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (216267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 661, 663], ⟨areaIndex (0, 1, 7), true, ((mkRat (163209) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [644, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (276033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [614, 9, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (106397) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [648, 9, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (18383) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [652, 131, 666], ⟨areaIndex (0, 3, 7), false, ((mkRat (494633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 627, 669], ⟨areaIndex (0, 3, 8), true, ((mkRat (805721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [666, 669, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (80209) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [618, 658, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (545709) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [656, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (422283) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [664, 18, 628], ⟨areaIndex (1, 3, 9), true, ((mkRat (105509) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 679, 650], ⟨areaIndex (1, 3, 8), true, ((mkRat (146901) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [660, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (445251) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [668, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (201077) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [648, 40, 653], ⟨areaIndex (3, 4, 8), true, ((mkRat (540583) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 664, 651], ⟨areaIndex (3, 6, 8), true, ((mkRat (101477) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 653, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (182111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [49, 659, 13, 661, 638, 677, 682], ⟨areaIndex (2, 6, 7), true, ((mkRat (74251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [51, 34, 626, 662, 666, 645, 42], ⟨areaIndex (6, 7, 9), true, ((mkRat (115531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [53, 40, 669, 627, 657, 680], ⟨areaIndex (1, 8, 9), true, ((mkRat (22137) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [53, 40, 669, 627, 9, 67], ⟨areaIndex (3, 4, 9), false, ((mkRat (13431) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [61, 656, 24, 18, 22, 683, 685], ⟨areaIndex (4, 6, 8), true, ((mkRat (28253) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [62, 40, 688, 679, 642, 681], ⟨areaIndex (2, 3, 9), true, ((mkRat (51881) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 6, 8, true⟩, [65, 40, 33, 691, 665, 684], ⟨areaIndex (6, 8, 9), true, ((mkRat (51111) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 3, false⟩, [67, 653, 40, 648, 643, 681], ⟨areaIndex (2, 3, 9), true, ((mkRat (130151) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [647, 45, 653, 42, 9, 671, 675], ⟨areaIndex (0, 3, 9), true, ((mkRat (126333) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [647, 45, 653, 42, 21, 24, 659], ⟨areaIndex (1, 6, 9), true, ((mkRat (118009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 694, 669], ⟨areaIndex (0, 3, 8), true, ((mkRat (814599) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [686, 658, 24], ⟨areaIndex (1, 2, 7), true, ((mkRat (550771) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [40, 679, 688], ⟨areaIndex (1, 3, 8), true, ((mkRat (368203) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [664, 18, 695], ⟨areaIndex (1, 3, 9), true, ((mkRat (422809) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [667, 688, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (19013) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [693, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (223151) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 665, 690], ⟨areaIndex (2, 4, 8), true, ((mkRat (110521) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 664, 692], ⟨areaIndex (3, 6, 8), true, ((mkRat (203511) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [45, 687, 692], ⟨areaIndex (6, 7, 8), true, ((mkRat (310753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [9, 670, 674, 47, 54], ⟨areaIndex (0, 1, 3), true, ((mkRat (534973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [701, 9, 683, 4, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (9997) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [683, 678, 38, 17, 62], ⟨areaIndex (3, 4, 7), true, ((mkRat (60689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 699, 40, 678, 62], ⟨areaIndex (3, 7, 9), true, ((mkRat (93809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [706, 2, 17, 5, 51], ⟨areaIndex (1, 2, 4), true, ((mkRat (81183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [707, 673, 42, 9, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (274971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [689, 54, 42, 9, 673], ⟨areaIndex (3, 4, 7), false, ((mkRat (6308) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [40, 657, 698, 669, 53], ⟨areaIndex (1, 8, 9), true, ((mkRat (55451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [710, 669, 40, 673, 131], ⟨areaIndex (4, 8, 9), true, ((mkRat (45319) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [685, 4, 682, 9, 702, 671, 53], ⟨areaIndex (2, 4, 7), true, ((mkRat (74913) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [62, 54, 678, 672, 38, 2, 9], ⟨areaIndex (1, 7, 8), false, ((mkRat (152679) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [678, 672, 38, 2, 700, 9, 62], ⟨areaIndex (0, 4, 7), true, ((mkRat (81673) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 676, 24, 696, 678, 13, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (2381) 10000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [18, 676, 24, 696, 678, 13, 69], ⟨areaIndex (0, 1, 8), true, ((mkRat (275969) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [685, 18, 38, 21, 683, 24, 711], ⟨areaIndex (1, 6, 8), true, ((mkRat (7183) 31250))⟩⟩,
    ⟨.relation (.six 1 7 2 3 8 9), [701, 667, 40, 697, 33, 678, 715], ⟨areaIndex (2, 3, 9), true, ((mkRat (1329) 5000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [719, 5, 13, 709, 718, 29, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (112721) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [703, 5, 13, 706, 696, 29, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (81137) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [704, 5, 676, 29, 13, 714, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (340757) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [42, 722, 666, 34, 673, 717, 54], ⟨areaIndex (3, 6, 9), true, ((mkRat (4303) 20000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 690, 706, 13, 5, 703, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (59139) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 45, 672, 708, 696, 42, 67], ⟨areaIndex (0, 7, 9), true, ((mkRat (167987) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [706, 45, 702, 708, 701, 42, 67], ⟨areaIndex (2, 7, 9), true, ((mkRat (219639) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 713, 9, 33, 5, 40, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (216697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [24, 721, 723], ⟨areaIndex (0, 1, 7), true, ((mkRat (659199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [706, 50, 51], ⟨areaIndex (0, 2, 4), false, ((mkRat (689763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [707, 9, 54], ⟨areaIndex (0, 3, 7), true, ((mkRat (282131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [683, 9, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (541641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 694, 728], ⟨areaIndex (0, 3, 8), true, ((mkRat (815029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [726, 728, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (645671) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [717, 18, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (4241) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [724, 18, 695], ⟨areaIndex (1, 3, 9), true, ((mkRat (426159) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 736, 712], ⟨areaIndex (1, 3, 8), true, ((mkRat (740963) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [720, 33, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (2259) 5000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 725, 690], ⟨areaIndex (2, 4, 8), true, ((mkRat (27779) 50000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [727, 33, 45], ⟨areaIndex (2, 7, 8), true, ((mkRat (405639) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [710, 40, 713], ⟨areaIndex (3, 4, 8), true, ((mkRat (549247) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [42, 713, 45], ⟨areaIndex (4, 7, 8), true, ((mkRat (91819) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 730 (0, 2, 4) true, [((mkRat (689763) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 731 (0, 3, 7) true, [((mkRat (-282131) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 733 (0, 3, 8) true, [((mkRat (-815029) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 705 (0, 1, 3) false, [((mkRat (-534973) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 734 (0, 7, 8) true, [((mkRat (-645671) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 716 (0, 4, 7) false, [((mkRat (-81673) 100000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 729 (0, 1, 7) false, [((mkRat (-659199) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 732 (0, 4, 8) false, [((mkRat (-541641) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 718 (0, 1, 8) false, [((mkRat (-275969) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 738 (2, 3, 8) true, [((mkRat (-2259) 5000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 740 (2, 7, 8) true, [((mkRat (-405639) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 739 (2, 4, 8) false, [((mkRat (-27779) 50000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 707 (3, 4, 7) false, [((mkRat (-260689) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 735 (1, 3, 7) true, [((mkRat (-4241) 10000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 741 (3, 4, 8) false, [((mkRat (-1549247) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 737 (1, 3, 8) true, [((mkRat (-740963) 1000000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 17 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 742 (4, 7, 8) true, [((mkRat (-91819) 250000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (204531) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26363) 250000))⟩,
    ⟨1, 1, false, ((mkRat (689763) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (91327) 250000))⟩,
    ⟨3, 11, true, ((mkRat (867357) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (534973) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (826949) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (42723) 50000))⟩,
    ⟨7, 0, true, ((mkRat (659199) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (78903) 125000))⟩,
    ⟨9, 0, true, ((mkRat (135451) 200000))⟩,
    ⟨10, 3, true, ((mkRat (103293) 1000000))⟩,
    ⟨11, 1, false, ((mkRat (538413) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (447929) 500000))⟩,
    ⟨13, 10, true, ((mkRat (658873) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (89707) 100000))⟩,
    ⟨14, 9, true, ((mkRat (378077) 1000000))⟩,
    ⟨14, 10, false, ((mkRat (814933) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (443851) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (18387) 100000))⟩,
    ⟨16, 9, true, ((mkRat (33097) 62500))⟩,
    ⟨17, 3, false, ((mkRat (10047) 50000))⟩,
    ⟨17, 10, true, ((mkRat (358643) 500000))⟩,
    ⟨17, 11, true, ((mkRat (225647) 250000))⟩,
    ⟨18, 2, false, ((mkRat (82031) 500000))⟩,
    ⟨18, 10, true, ((mkRat (365701) 500000))⟩,
    ⟨18, 11, true, ((mkRat (238059) 250000))⟩,
    ⟨19, 0, false, ((mkRat (875793) 1000000))⟩],
    [((mkRat (135451) 200000), (mkRat (875793) 1000000)), ((mkRat (204531) 500000), (mkRat (538413) 1000000)), ((mkRat (26363) 250000), (mkRat (82031) 500000)), ((mkRat (103293) 1000000), (mkRat (10047) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (89707) 100000), 1), ((mkRat (33097) 62500), (mkRat (60797) 100000)), ((mkRat (365701) 500000), (mkRat (814933) 1000000)), ((mkRat (238059) 250000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]⟩⟩

def ppmp_node_rmmmmppmmEnd : CoordinateLeaf := ⟨ppmp_node_rmmmmppmmStage0, 20⟩

def ppmp_node_rmmmmppmmStage0Input : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmppmmStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmppmmStage0SignData1 : List SignStep := (ppmp_node_rmmmmppmmStage0.signs.drop 0).take 8
def ppmp_node_rmmmmppmmStage0Facts1 : List SFact := ppmp_node_rmmmmppmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmmStage0Facts0
theorem ppmp_node_rmmmmppmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts0 ppmp_node_rmmmmppmmStage0SignData1 = some ppmp_node_rmmmmppmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0SignData2 : List SignStep := (ppmp_node_rmmmmppmmStage0.signs.drop 8).take 8
def ppmp_node_rmmmmppmmStage0Facts2 : List SFact := ppmp_node_rmmmmppmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmmStage0Facts1
theorem ppmp_node_rmmmmppmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts1 ppmp_node_rmmmmppmmStage0SignData2 = some ppmp_node_rmmmmppmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0SignData3 : List SignStep := (ppmp_node_rmmmmppmmStage0.signs.drop 16).take 6
def ppmp_node_rmmmmppmmStage0Facts3 : List SFact := ppmp_node_rmmmmppmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmppmmStage0Facts2
theorem ppmp_node_rmmmmppmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts2 ppmp_node_rmmmmppmmStage0SignData3 = some ppmp_node_rmmmmppmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts0 ppmp_node_rmmmmppmmStage0.signs = some ppmp_node_rmmmmppmmStage0Facts3 := by
  let chunks := ppmp_node_rmmmmppmmStage0SignData1 ++ (ppmp_node_rmmmmppmmStage0SignData2 ++ (ppmp_node_rmmmmppmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts0 steps = some ppmp_node_rmmmmppmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmppmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmppmmStage0Signs2_checked (ppmp_node_rmmmmppmmStage0Signs3_checked)))

theorem ppmp_node_rmmmmppmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds7_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds8_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.area.seeds (64,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Seeds_checked : ppmp_node_rmmmmppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmppmmStage0Seeds0_checked, ppmp_node_rmmmmppmmStage0Seeds1_checked, ppmp_node_rmmmmppmmStage0Seeds2_checked, ppmp_node_rmmmmppmmStage0Seeds3_checked, ppmp_node_rmmmmppmmStage0Seeds4_checked, ppmp_node_rmmmmppmmStage0Seeds5_checked, ppmp_node_rmmmmppmmStage0Seeds6_checked, ppmp_node_rmmmmppmmStage0Seeds7_checked, ppmp_node_rmmmmppmmStage0Seeds8_checked]

def ppmp_node_rmmmmppmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (21074238653) 125000000000))⟩,
    ⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨27, true, ((mkRat (5930382497) 50000000000))⟩,
    ⟨28, true, ((mkRat (140503581647) 500000000000))⟩,
    ⟨29, true, ((mkRat (912696889) 5000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (112543) 125000))⟩,
    ⟨14, false, ((mkRat (25376983441) 125000000000))⟩,
    ⟨17, false, ((mkRat (112543) 125000))⟩,
    ⟨18, false, ((mkRat (91718380909) 125000000000))⟩,
    ⟨23, false, ((mkRat (40100498667) 200000000000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨37, false, ((mkRat (20992094111) 40000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨78, false, ((mkRat (17121936247) 20000000000))⟩,
    ⟨123, false, ((mkRat (62508500703) 100000000000))⟩,
    ⟨128, false, ((mkRat (26697409931) 31250000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨137, false, ((mkRat (502531) 1000000))⟩,
    ⟨138, false, ((mkRat (167559624939) 200000000000))⟩,
    ⟨178, false, ((mkRat (343697944041) 500000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581796661469) 1000000000000))⟩,
    ⟨248, false, ((mkRat (2224) 3125))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨367, false, ((mkRat (316531) 1000000))⟩,
    ⟨168, false, ((mkRat (465799) 1000000))⟩,
    ⟨239, false, ((mkRat (395797) 1000000))⟩,
    ⟨168, true, ((mkRat (90033) 500000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨234, true, ((mkRat (306691) 1000000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨124, true, ((mkRat (28841) 200000))⟩,
    ⟨46, true, ((mkRat (191173) 1000000))⟩,
    ⟨348, true, ((mkRat (312067) 1000000))⟩,
    ⟨349, true, ((mkRat (65077) 500000))⟩,
    ⟨128, true, ((mkRat (71981) 250000))⟩,
    ⟨189, true, ((mkRat (981) 6250))⟩,
    ⟨489, true, ((mkRat (48069) 500000))⟩,
    ⟨247, true, ((mkRat (349873) 1000000))⟩,
    ⟨367, true, ((mkRat (67161) 500000))⟩,
    ⟨18, true, ((mkRat (31137) 100000))⟩,
    ⟨236, true, ((mkRat (68091) 500000))⟩,
    ⟨347, true, ((mkRat (68289) 500000))⟩,
    ⟨16, true, ((mkRat (163017) 1000000))⟩,
    ⟨36, true, ((mkRat (265989) 1000000))⟩,
    ⟨67, true, ((mkRat (242521) 1000000))⟩,
    ⟨269, true, ((mkRat (5041) 50000))⟩,
    ⟨279, true, ((mkRat (132621) 1000000))⟩,
    ⟨239, true, ((mkRat (1761) 12500))⟩,
    ⟨468, true, ((mkRat (67121) 500000))⟩,
    ⟨349, true, ((mkRat (18187) 125000))⟩,
    ⟨467, true, ((mkRat (101777) 1000000))⟩,
    ⟨267, true, ((mkRat (14031) 100000))⟩,
    ⟨467, true, ((mkRat (71231) 500000))⟩,
    ⟨268, true, ((mkRat (20949) 125000))⟩,
    ⟨368, true, ((mkRat (153131) 500000))⟩,
    ⟨79, true, ((mkRat (63161) 250000))⟩,
    ⟨179, true, ((mkRat (3893) 25000))⟩,
    ⟨89, true, ((mkRat (204709) 1000000))⟩,
    ⟨17, true, ((mkRat (249269) 500000))⟩,
    ⟨18, true, ((mkRat (436083) 1000000))⟩,
    ⟨39, true, ((mkRat (325389) 1000000))⟩,
    ⟨38, true, ((mkRat (311549) 500000))⟩,
    ⟨48, true, ((mkRat (83683) 200000))⟩,
    ⟨78, true, ((mkRat (550353) 1000000))⟩,
    ⟨129, true, ((mkRat (14341) 50000))⟩,
    ⟨137, true, ((mkRat (160161) 500000))⟩,
    ⟨178, true, ((mkRat (5071) 12500))⟩,
    ⟨234, true, ((mkRat (161091) 500000))⟩,
    ⟨238, true, ((mkRat (2043) 6250))⟩,
    ⟨247, true, ((mkRat (93943) 250000))⟩,
    ⟨248, true, ((mkRat (197417) 500000))⟩,
    ⟨278, true, ((mkRat (318621) 1000000))⟩,
    ⟨348, true, ((mkRat (167317) 500000))⟩,
    ⟨478, true, ((mkRat (141069) 500000))⟩,
    ⟨468, true, ((mkRat (80429) 500000))⟩,
    ⟨269, true, ((mkRat (139539) 1000000))⟩,
    ⟨679, true, ((mkRat (10801) 100000))⟩,
    ⟨129, false, ((mkRat (352209) 500000))⟩,
    ⟨189, true, ((mkRat (96353) 500000))⟩,
    ⟨267, true, ((mkRat (101073) 500000))⟩,
    ⟨239, true, ((mkRat (8101) 50000))⟩,
    ⟨367, true, ((mkRat (13803) 100000))⟩,
    ⟨16, true, ((mkRat (5267) 31250))⟩,
    ⟨168, true, ((mkRat (20351) 100000))⟩,
    ⟨468, true, ((mkRat (2159) 12500))⟩,
    ⟨39, false, ((mkRat (7873) 12500))⟩,
    ⟨49, true, ((mkRat (497901) 1000000))⟩,
    ⟨249, false, ((mkRat (294869) 500000))⟩,
    ⟨489, true, ((mkRat (23321) 200000))⟩,
    ⟨39, true, ((mkRat (19099) 50000))⟩,
    ⟨49, false, ((mkRat (749909) 1000000))⟩,
    ⟨139, true, ((mkRat (91229) 250000))⟩,
    ⟨169, true, ((mkRat (113339) 1000000))⟩,
    ⟨239, true, ((mkRat (89113) 500000))⟩,
    ⟨369, true, ((mkRat (142641) 1000000))⟩,
    ⟨47, true, ((mkRat (679543) 1000000))⟩,
    ⟨347, true, ((mkRat (39313) 250000))⟩,
    ⟨18, true, ((mkRat (232527) 500000))⟩,
    ⟨38, true, ((mkRat (679689) 1000000))⟩,
    ⟨48, true, ((mkRat (456893) 1000000))⟩,
    ⟨137, true, ((mkRat (32403) 100000))⟩,
    ⟨178, true, ((mkRat (220713) 500000))⟩,
    ⟨238, true, ((mkRat (182113) 500000))⟩,
    ⟨247, true, ((mkRat (54701) 125000))⟩,
    ⟨248, true, ((mkRat (13541) 31250))⟩,
    ⟨348, true, ((mkRat (355101) 1000000))⟩,
    ⟨368, true, ((mkRat (328641) 1000000))⟩,
    ⟨478, true, ((mkRat (60521) 200000))⟩,
    ⟨678, true, ((mkRat (29401) 100000))⟩,
    ⟨27, true, ((mkRat (24909) 200000))⟩,
    ⟨28, true, ((mkRat (20251) 62500))⟩,
    ⟨29, true, ((mkRat (102383) 500000))⟩,
    ⟨147, true, ((mkRat (18297) 100000))⟩,
    ⟨168, true, ((mkRat (1681) 8000))⟩,
    ⟨123, true, ((mkRat (22653) 100000))⟩,
    ⟨37, true, ((mkRat (6229) 40000))⟩,
    ⟨234, true, ((mkRat (9987) 25000))⟩,
    ⟨347, true, ((mkRat (8803) 50000))⟩,
    ⟨239, true, ((mkRat (18379) 100000))⟩,
    ⟨124, true, ((mkRat (152929) 1000000))⟩,
    ⟨348, true, ((mkRat (1184) 3125))⟩,
    ⟨349, true, ((mkRat (181323) 1000000))⟩,
    ⟨189, true, ((mkRat (195549) 1000000))⟩,
    ⟨489, true, ((mkRat (132451) 1000000))⟩,
    ⟨47, true, ((mkRat (68691) 100000))⟩,
    ⟨126, true, ((mkRat (117749) 1000000))⟩,
    ⟨367, true, ((mkRat (196973) 1000000))⟩,
    ⟨369, true, ((mkRat (88593) 500000))⟩,
    ⟨467, true, ((mkRat (30171) 200000))⟩,
    ⟨16, true, ((mkRat (40303) 200000))⟩,
    ⟨36, true, ((mkRat (329893) 1000000))⟩,
    ⟨67, true, ((mkRat (37259) 125000))⟩,
    ⟨267, true, ((mkRat (108009) 500000))⟩,
    ⟨467, true, ((mkRat (20229) 125000))⟩,
    ⟨268, true, ((mkRat (2964) 15625))⟩,
    ⟨79, true, ((mkRat (304621) 1000000))⟩,
    ⟨279, true, ((mkRat (174859) 1000000))⟩,
    ⟨89, true, ((mkRat (104911) 500000))⟩,
    ⟨17, true, ((mkRat (592587) 1000000))⟩,
    ⟨18, true, ((mkRat (1577) 3125))⟩,
    ⟨38, true, ((mkRat (342401) 500000))⟩,
    ⟨78, true, ((mkRat (607443) 1000000))⟩,
    ⟨127, true, ((mkRat (426767) 1000000))⟩,
    ⟨129, true, ((mkRat (370627) 1000000))⟩,
    ⟨137, true, ((mkRat (382973) 1000000))⟩,
    ⟨139, true, ((mkRat (15341) 40000))⟩,
    ⟨178, true, ((mkRat (444269) 1000000))⟩,
    ⟨238, true, ((mkRat (36979) 100000))⟩,
    ⟨247, true, ((mkRat (9417) 20000))⟩,
    ⟨248, true, ((mkRat (56927) 125000))⟩,
    ⟨278, true, ((mkRat (360859) 1000000))⟩,
    ⟨348, true, ((mkRat (203387) 500000))⟩,
    ⟨368, true, ((mkRat (181593) 500000))⟩,
    ⟨478, true, ((mkRat (318451) 1000000))⟩,
    ⟨468, true, ((mkRat (22631) 125000))⟩,
    ⟨269, true, ((mkRat (32039) 200000))⟩,
    ⟨679, true, ((mkRat (112897) 1000000))⟩,
    ⟨189, true, ((mkRat (101589) 500000))⟩,
    ⟨267, true, ((mkRat (114277) 500000))⟩,
    ⟨126, true, ((mkRat (120901) 1000000))⟩,
    ⟨168, true, ((mkRat (210651) 1000000))⟩,
    ⟨468, true, ((mkRat (19279) 100000))⟩,
    ⟨239, true, ((mkRat (194427) 1000000))⟩,
    ⟨49, true, ((mkRat (127821) 250000))⟩,
    ⟨489, true, ((mkRat (6891) 50000))⟩,
    ⟨29, true, ((mkRat (53403) 250000))⟩,
    ⟨39, true, ((mkRat (199527) 500000))⟩,
    ⟨169, true, ((mkRat (114653) 1000000))⟩,
    ⟨239, true, ((mkRat (4007) 20000))⟩,
    ⟨18, true, ((mkRat (252583) 500000))⟩,
    ⟨38, true, ((mkRat (175469) 250000))⟩,
    ⟨48, true, ((mkRat (476963) 1000000))⟩,
    ⟨127, true, ((mkRat (88491) 200000))⟩,
    ⟨139, true, ((mkRat (384839) 1000000))⟩,
    ⟨178, true, ((mkRat (225949) 500000))⟩,
    ⟨238, true, ((mkRat (7727) 20000))⟩,
    ⟨247, true, ((mkRat (241693) 500000))⟩,
    ⟨248, true, ((mkRat (237743) 500000))⟩,
    ⟨348, true, ((mkRat (412143) 1000000))⟩,
    ⟨478, true, ((mkRat (16191) 50000))⟩,
    ⟨678, true, ((mkRat (298897) 1000000))⟩,
    ⟨13, true, ((mkRat (234867) 500000))⟩,
    ⟨27, true, ((mkRat (128979) 1000000))⟩,
    ⟨28, true, ((mkRat (167539) 500000))⟩,
    ⟨147, true, ((mkRat (193001) 1000000))⟩,
    ⟨168, true, ((mkRat (212063) 1000000))⟩,
    ⟨123, true, ((mkRat (259607) 1000000))⟩,
    ⟨234, true, ((mkRat (213613) 500000))⟩,
    ⟨347, true, ((mkRat (27421) 125000))⟩,
    ⟨124, true, ((mkRat (77769) 500000))⟩,
    ⟨348, true, ((mkRat (212283) 500000))⟩,
    ⟨349, true, ((mkRat (206579) 1000000))⟩,
    ⟨189, true, ((mkRat (20323) 100000))⟩,
    ⟨489, true, ((mkRat (144313) 1000000))⟩,
    ⟨178, false, ((mkRat (654969) 1000000))⟩,
    ⟨47, true, ((mkRat (92511) 125000))⟩,
    ⟨367, true, ((mkRat (53623) 250000))⟩,
    ⟨369, true, ((mkRat (46261) 250000))⟩,
    ⟨467, true, ((mkRat (161907) 1000000))⟩,
    ⟨126, true, ((mkRat (135847) 1000000))⟩,
    ⟨239, true, ((mkRat (209059) 1000000))⟩,
    ⟨16, true, ((mkRat (52053) 250000))⟩,
    ⟨36, true, ((mkRat (22267) 62500))⟩,
    ⟨67, true, ((mkRat (314323) 1000000))⟩,
    ⟨267, true, ((mkRat (119841) 500000))⟩,
    ⟨467, true, ((mkRat (42619) 250000))⟩,
    ⟨268, true, ((mkRat (208477) 1000000))⟩,
    ⟨79, true, ((mkRat (155397) 500000))⟩,
    ⟨279, true, ((mkRat (37661) 200000))⟩,
    ⟨89, true, ((mkRat (211493) 1000000))⟩,
    ⟨17, true, ((mkRat (123107) 200000))⟩,
    ⟨18, true, ((mkRat (20531) 40000))⟩,
    ⟨37, true, ((mkRat (99027) 500000))⟩,
    ⟨49, true, ((mkRat (262737) 500000))⟩,
    ⟨39, true, ((mkRat (81081) 200000))⟩,
    ⟨38, true, ((mkRat (354949) 500000))⟩,
    ⟨78, true, ((mkRat (615287) 1000000))⟩,
    ⟨127, true, ((mkRat (468529) 1000000))⟩,
    ⟨129, true, ((mkRat (82139) 200000))⟩,
    ⟨137, true, ((mkRat (100123) 250000))⟩,
    ⟨139, true, ((mkRat (392697) 1000000))⟩,
    ⟨178, true, ((mkRat (9039) 20000))⟩,
    ⟨238, true, ((mkRat (395059) 1000000))⟩,
    ⟨248, true, ((mkRat (494267) 1000000))⟩,
    ⟨278, true, ((mkRat (74861) 200000))⟩,
    ⟨348, true, ((mkRat (110973) 250000))⟩,
    ⟨368, true, ((mkRat (92761) 250000))⟩,
    ⟨478, true, ((mkRat (330313) 1000000))⟩,
    ⟨267, true, ((mkRat (24163) 100000))⟩,
    ⟨269, true, ((mkRat (269) 1600))⟩,
    ⟨679, true, ((mkRat (113477) 1000000))⟩,
    ⟨149, true, ((mkRat (134509) 1000000))⟩,
    ⟨189, true, ((mkRat (205249) 1000000))⟩,
    ⟨168, true, ((mkRat (212073) 1000000))⟩,
    ⟨468, true, ((mkRat (40371) 200000))⟩,
    ⟨239, true, ((mkRat (213991) 1000000))⟩,
    ⟨489, true, ((mkRat (37491) 250000))⟩,
    ⟨39, true, ((mkRat (21521) 50000))⟩,
    ⟨169, true, ((mkRat (22983) 200000))⟩,
    ⟨18, true, ((mkRat (102657) 200000))⟩,
    ⟨38, true, ((mkRat (734913) 1000000))⟩,
    ⟨48, true, ((mkRat (121507) 250000))⟩,
    ⟨127, true, ((mkRat (470477) 1000000))⟩,
    ⟨139, true, ((mkRat (392959) 1000000))⟩,
    ⟨178, true, ((mkRat (453969) 1000000))⟩,
    ⟨238, true, ((mkRat (399991) 1000000))⟩,
    ⟨248, true, ((mkRat (125833) 250000))⟩,
    ⟨348, true, ((mkRat (449543) 1000000))⟩,
    ⟨478, true, ((mkRat (83991) 250000))⟩,
    ⟨678, true, ((mkRat (299477) 1000000))⟩,
    ⟨13, true, ((mkRat (246089) 500000))⟩,
    ⟨27, true, ((mkRat (151483) 1000000))⟩,
    ⟨28, true, ((mkRat (349591) 1000000))⟩,
    ⟨29, true, ((mkRat (227389) 1000000))⟩,
    ⟨168, true, ((mkRat (106223) 500000))⟩,
    ⟨123, true, ((mkRat (275841) 1000000))⟩,
    ⟨234, true, ((mkRat (444553) 1000000))⟩,
    ⟨347, true, ((mkRat (49173) 200000))⟩,
    ⟨124, true, ((mkRat (157167) 1000000))⟩,
    ⟨348, true, ((mkRat (451769) 1000000))⟩,
    ⟨349, true, ((mkRat (224141) 1000000))⟩,
    ⟨189, true, ((mkRat (821) 4000))⟩,
    ⟨489, true, ((mkRat (152853) 1000000))⟩,
    ⟨247, true, ((mkRat (512883) 1000000))⟩,
    ⟨178, false, ((mkRat (128467) 200000))⟩,
    ⟨47, true, ((mkRat (37837) 50000))⟩,
    ⟨367, true, ((mkRat (110947) 500000))⟩,
    ⟨18, true, ((mkRat (51437) 100000))⟩,
    ⟨369, true, ((mkRat (191709) 1000000))⟩,
    ⟨126, true, ((mkRat (35759) 250000))⟩,
    ⟨239, true, ((mkRat (223071) 1000000))⟩,
    ⟨16, true, ((mkRat (26231) 125000))⟩,
    ⟨36, true, ((mkRat (367369) 1000000))⟩,
    ⟨67, true, ((mkRat (19971) 62500))⟩,
    ⟨267, true, ((mkRat (125699) 500000))⟩,
    ⟨467, true, ((mkRat (17451) 100000))⟩,
    ⟨268, true, ((mkRat (214207) 1000000))⟩,
    ⟨79, true, ((mkRat (19809) 62500))⟩,
    ⟨279, true, ((mkRat (6153) 31250))⟩,
    ⟨89, true, ((mkRat (42539) 200000))⟩,
    ⟨17, true, ((mkRat (38899) 62500))⟩,
    ⟨18, true, ((mkRat (257647) 500000))⟩,
    ⟨37, true, ((mkRat (224551) 1000000))⟩,
    ⟨49, true, ((mkRat (135759) 250000))⟩,
    ⟨38, true, ((mkRat (147223) 200000))⟩,
    ⟨78, true, ((mkRat (622639) 1000000))⟩,
    ⟨127, true, ((mkRat (243717) 500000))⟩,
    ⟨129, true, ((mkRat (106519) 250000))⟩,
    ⟨137, true, ((mkRat (203947) 500000))⟩,
    ⟨139, true, ((mkRat (49953) 125000))⟩,
    ⟨138, true, ((mkRat (348937) 500000))⟩,
    ⟨178, true, ((mkRat (45397) 100000))⟩,
    ⟨238, true, ((mkRat (409071) 1000000))⟩,
    ⟨248, true, ((mkRat (254531) 500000))⟩,
    ⟨278, true, ((mkRat (23931) 62500))⟩,
    ⟨348, true, ((mkRat (234997) 500000))⟩,
    ⟨368, true, ((mkRat (377709) 1000000))⟩,
    ⟨478, true, ((mkRat (338853) 1000000))⟩,
    ⟨469, true, ((mkRat (154217) 1000000))⟩,
    ⟨267, true, ((mkRat (130123) 500000))⟩,
    ⟨269, true, ((mkRat (87063) 500000))⟩,
    ⟨679, true, ((mkRat (14257) 125000))⟩,
    ⟨149, true, ((mkRat (26949) 200000))⟩,
    ⟨189, true, ((mkRat (207197) 1000000))⟩,
    ⟨168, true, ((mkRat (213163) 1000000))⟩,
    ⟨468, true, ((mkRat (104133) 500000))⟩,
    ⟨239, true, ((mkRat (225743) 1000000))⟩,
    ⟨489, true, ((mkRat (156501) 1000000))⟩,
    ⟨689, true, ((mkRat (94617) 1000000))⟩,
    ⟨46, true, ((mkRat (19259) 100000))⟩,
    ⟨39, true, ((mkRat (451989) 1000000))⟩,
    ⟨169, true, ((mkRat (23023) 200000))⟩,
    ⟨18, true, ((mkRat (516011) 1000000))⟩,
    ⟨38, true, ((mkRat (189421) 250000))⟩,
    ⟨48, true, ((mkRat (15433) 31250))⟩,
    ⟨127, true, ((mkRat (248141) 500000))⟩,
    ⟨138, true, ((mkRat (699821) 1000000))⟩,
    ⟨139, true, ((mkRat (24989) 62500))⟩,
    ⟨178, true, ((mkRat (455917) 1000000))⟩,
    ⟨238, true, ((mkRat (411743) 1000000))⟩,
    ⟨248, true, ((mkRat (515473) 1000000))⟩,
    ⟨348, true, ((mkRat (236821) 500000))⟩,
    ⟨368, true, ((mkRat (189663) 500000))⟩,
    ⟨478, true, ((mkRat (342501) 1000000))⟩,
    ⟨678, true, ((mkRat (301673) 1000000))⟩,
    ⟨13, true, ((mkRat (124719) 250000))⟩,
    ⟨27, true, ((mkRat (32801) 200000))⟩,
    ⟨28, true, ((mkRat (359743) 1000000))⟩,
    ⟨29, true, ((mkRat (237959) 1000000))⟩,
    ⟨168, true, ((mkRat (53471) 250000))⟩,
    ⟨123, true, ((mkRat (142713) 500000))⟩,
    ⟨234, true, ((mkRat (458683) 1000000))⟩,
    ⟨347, true, ((mkRat (261569) 1000000))⟩,
    ⟨124, true, ((mkRat (4953) 31250))⟩,
    ⟨349, true, ((mkRat (237383) 1000000))⟩,
    ⟨189, true, ((mkRat (41541) 200000))⟩,
    ⟨689, true, ((mkRat (23719) 250000))⟩,
    ⟨489, true, ((mkRat (80173) 500000))⟩,
    ⟨247, true, ((mkRat (21563) 40000))⟩,
    ⟨178, false, ((mkRat (317589) 500000))⟩,
    ⟨47, true, ((mkRat (767051) 1000000))⟩,
    ⟨367, true, ((mkRat (4533) 20000))⟩,
    ⟨18, true, ((mkRat (131349) 250000))⟩,
    ⟨369, true, ((mkRat (39301) 200000))⟩,
    ⟨126, true, ((mkRat (73733) 500000))⟩,
    ⟨239, true, ((mkRat (14583) 62500))⟩,
    ⟨16, true, ((mkRat (3317) 15625))⟩,
    ⟨36, true, ((mkRat (376951) 1000000))⟩,
    ⟨67, true, ((mkRat (325181) 1000000))⟩,
    ⟨267, true, ((mkRat (260927) 1000000))⟩,
    ⟨268, true, ((mkRat (219563) 1000000))⟩,
    ⟨79, true, ((mkRat (160707) 500000))⟩,
    ⟨179, true, ((mkRat (15657) 100000))⟩,
    ⟨279, true, ((mkRat (4049) 20000))⟩,
    ⟨89, true, ((mkRat (171) 800))⟩,
    ⟨37, true, ((mkRat (48051) 200000))⟩,
    ⟨49, true, ((mkRat (278139) 500000))⟩,
    ⟨38, true, ((mkRat (758739) 1000000))⟩,
    ⟨78, true, ((mkRat (157041) 250000))⟩,
    ⟨127, true, ((mkRat (501393) 1000000))⟩,
    ⟨129, true, ((mkRat (436707) 1000000))⟩,
    ⟨137, true, ((mkRat (8253) 20000))⟩,
    ⟨139, true, ((mkRat (20231) 50000))⟩,
    ⟨138, true, ((mkRat (28213) 40000))⟩,
    ⟨178, true, ((mkRat (18291) 40000))⟩,
    ⟨238, true, ((mkRat (6552) 15625))⟩,
    ⟨248, true, ((mkRat (520829) 1000000))⟩,
    ⟨278, true, ((mkRat (7769) 20000))⟩,
    ⟨348, true, ((mkRat (490729) 1000000))⟩,
    ⟨368, true, ((mkRat (384381) 1000000))⟩,
    ⟨478, true, ((mkRat (173173) 500000))⟩,
    ⟨469, true, ((mkRat (15593) 100000))⟩,
    ⟨267, true, ((mkRat (33963) 125000))⟩,
    ⟨269, true, ((mkRat (89409) 500000))⟩,
    ⟨679, true, ((mkRat (28619) 250000))⟩,
    ⟨149, true, ((mkRat (16869) 125000))⟩,
    ⟨189, true, ((mkRat (105323) 500000))⟩,
    ⟨168, true, ((mkRat (107577) 500000))⟩,
    ⟨468, true, ((mkRat (21349) 100000))⟩,
    ⟨239, true, ((mkRat (1171) 5000))⟩,
    ⟨489, true, ((mkRat (161697) 1000000))⟩,
    ⟨689, true, ((mkRat (4827) 50000))⟩,
    ⟨46, true, ((mkRat (97933) 500000))⟩,
    ⟨29, true, ((mkRat (122561) 500000))⟩,
    ⟨39, true, ((mkRat (116519) 250000))⟩,
    ⟨169, true, ((mkRat (57741) 500000))⟩,
    ⟨38, true, ((mkRat (386413) 500000))⟩,
    ⟨48, true, ((mkRat (125589) 250000))⟩,
    ⟨127, true, ((mkRat (51217) 100000))⟩,
    ⟨138, true, ((mkRat (354133) 500000))⟩,
    ⟨139, true, ((mkRat (404987) 1000000))⟩,
    ⟨178, true, ((mkRat (57527) 125000))⟩,
    ⟨238, true, ((mkRat (2101) 5000))⟩,
    ⟨248, true, ((mkRat (526053) 1000000))⟩,
    ⟨348, true, ((mkRat (6151) 12500))⟩,
    ⟨368, true, ((mkRat (77209) 200000))⟩,
    ⟨478, true, ((mkRat (347697) 1000000))⟩,
    ⟨678, true, ((mkRat (19001) 62500))⟩,
    ⟨27, true, ((mkRat (42867) 250000))⟩,
    ⟨28, true, ((mkRat (91701) 250000))⟩,
    ⟨168, true, ((mkRat (216243) 1000000))⟩,
    ⟨234, true, ((mkRat (468959) 1000000))⟩,
    ⟨347, true, ((mkRat (13667) 50000))⟩,
    ⟨124, true, ((mkRat (79731) 500000))⟩,
    ⟨349, true, ((mkRat (30963) 125000))⟩,
    ⟨189, true, ((mkRat (211309) 1000000))⟩,
    ⟨689, true, ((mkRat (48403) 500000))⟩,
    ⟨489, true, ((mkRat (166201) 1000000))⟩,
    ⟨247, true, ((mkRat (556369) 1000000))⟩,
    ⟨178, false, ((mkRat (125801) 200000))⟩,
    ⟨47, true, ((mkRat (77891) 100000))⟩,
    ⟨367, true, ((mkRat (14367) 62500))⟩,
    ⟨18, true, ((mkRat (106573) 200000))⟩,
    ⟨369, true, ((mkRat (40011) 200000))⟩,
    ⟨126, true, ((mkRat (30269) 200000))⟩,
    ⟨239, true, ((mkRat (241331) 1000000))⟩,
    ⟨16, true, ((mkRat (107373) 500000))⟩,
    ⟨36, true, ((mkRat (192067) 500000))⟩,
    ⟨67, true, ((mkRat (32951) 100000))⟩,
    ⟨268, true, ((mkRat (223799) 1000000))⟩,
    ⟨79, true, ((mkRat (81217) 250000))⟩,
    ⟨179, true, ((mkRat (39451) 250000))⟩,
    ⟨279, true, ((mkRat (51683) 250000))⟩,
    ⟨89, true, ((mkRat (107287) 500000))⟩,
    ⟨37, true, ((mkRat (126013) 500000))⟩,
    ⟨49, true, ((mkRat (566599) 1000000))⟩,
    ⟨38, true, ((mkRat (15473) 20000))⟩,
    ⟨78, true, ((mkRat (316221) 500000))⟩,
    ⟨127, true, ((mkRat (516049) 1000000))⟩,
    ⟨129, true, ((mkRat (89129) 200000))⟩,
    ⟨137, true, ((mkRat (6498) 15625))⟩,
    ⟨139, true, ((mkRat (408537) 1000000))⟩,
    ⟨138, true, ((mkRat (356423) 500000))⟩,
    ⟨178, true, ((mkRat (462113) 1000000))⟩,
    ⟨238, true, ((mkRat (427331) 1000000))⟩,
    ⟨278, true, ((mkRat (98183) 250000))⟩,
    ⟨348, true, ((mkRat (101381) 200000))⟩,
    ⟨368, true, ((mkRat (389861) 1000000))⟩,
    ⟨478, true, ((mkRat (352201) 1000000))⟩,
    ⟨469, true, ((mkRat (157273) 1000000))⟩,
    ⟨267, true, ((mkRat (279899) 1000000))⟩,
    ⟨269, true, ((mkRat (2852) 15625))⟩,
    ⟨679, true, ((mkRat (114801) 1000000))⟩,
    ⟨149, true, ((mkRat (67557) 500000))⟩,
    ⟨189, true, ((mkRat (42739) 200000))⟩,
    ⟨168, true, ((mkRat (217441) 1000000))⟩,
    ⟨468, true, ((mkRat (217567) 1000000))⟩,
    ⟨689, true, ((mkRat (98093) 1000000))⟩,
    ⟨46, true, ((mkRat (7937) 40000))⟩,
    ⟨29, true, ((mkRat (125569) 500000))⟩,
    ⟨39, true, ((mkRat (476259) 1000000))⟩,
    ⟨169, true, ((mkRat (115903) 1000000))⟩,
    ⟨38, true, ((mkRat (783833) 1000000))⟩,
    ⟨48, true, ((mkRat (7953) 15625))⟩,
    ⟨127, true, ((mkRat (131061) 250000))⟩,
    ⟨138, true, ((mkRat (22351) 31250))⟩,
    ⟨178, true, ((mkRat (464499) 1000000))⟩,
    ⟨248, true, ((mkRat (267183) 500000))⟩,
    ⟨368, true, ((mkRat (97787) 250000))⟩,
    ⟨678, true, ((mkRat (152947) 500000))⟩,
    ⟨27, true, ((mkRat (177451) 1000000))⟩,
    ⟨28, true, ((mkRat (371979) 1000000))⟩,
    ⟨168, true, ((mkRat (54581) 250000))⟩,
    ⟨234, true, ((mkRat (477553) 1000000))⟩,
    ⟨347, true, ((mkRat (282591) 1000000))⟩,
    ⟨124, true, ((mkRat (16027) 100000))⟩,
    ⟨478, false, ((mkRat (99867) 200000))⟩,
    ⟨349, true, ((mkRat (16001) 62500))⟩,
    ⟨189, true, ((mkRat (53559) 250000))⟩,
    ⟨689, true, ((mkRat (98299) 1000000))⟩,
    ⟨489, true, ((mkRat (170881) 1000000))⟩,
    ⟨247, true, ((mkRat (569843) 1000000))⟩,
    ⟨178, false, ((mkRat (62439) 100000))⟩,
    ⟨47, true, ((mkRat (394493) 500000))⟩,
    ⟨367, true, ((mkRat (116109) 500000))⟩,
    ⟨18, true, ((mkRat (538303) 1000000))⟩,
    ⟨126, true, ((mkRat (154763) 1000000))⟩,
    ⟨239, true, ((mkRat (124013) 500000))⟩,
    ⟨16, true, ((mkRat (216759) 1000000))⟩,
    ⟨36, true, ((mkRat (97407) 250000))⟩,
    ⟨67, true, ((mkRat (332909) 1000000))⟩,
    ⟨369, true, ((mkRat (25517) 125000))⟩,
    ⟨268, true, ((mkRat (227101) 1000000))⟩,
    ⟨79, true, ((mkRat (65489) 200000))⟩,
    ⟨179, true, ((mkRat (158821) 1000000))⟩,
    ⟨279, true, ((mkRat (52561) 250000))⟩,
    ⟨89, true, ((mkRat (215233) 1000000))⟩,
    ⟨37, true, ((mkRat (261277) 1000000))⟩,
    ⟨49, true, ((mkRat (574911) 1000000))⟩,
    ⟨38, true, ((mkRat (196123) 250000))⟩,
    ⟨78, true, ((mkRat (317839) 500000))⟩,
    ⟨127, true, ((mkRat (263831) 500000))⟩,
    ⟨129, true, ((mkRat (226597) 500000))⟩,
    ⟨137, true, ((mkRat (209109) 500000))⟩,
    ⟨139, true, ((mkRat (413039) 1000000))⟩,
    ⟨138, true, ((mkRat (28811) 40000))⟩,
    ⟨178, true, ((mkRat (466057) 1000000))⟩,
    ⟨238, true, ((mkRat (217013) 500000))⟩,
    ⟨278, true, ((mkRat (99061) 250000))⟩,
    ⟨348, true, ((mkRat (519897) 1000000))⟩,
    ⟨368, true, ((mkRat (79087) 200000))⟩,
    ⟨478, true, ((mkRat (356881) 1000000))⟩,
    ⟨469, true, ((mkRat (3167) 20000))⟩,
    ⟨267, true, ((mkRat (286473) 1000000))⟩,
    ⟨269, true, ((mkRat (92853) 500000))⟩,
    ⟨679, true, ((mkRat (115043) 1000000))⟩,
    ⟨149, true, ((mkRat (135243) 1000000))⟩,
    ⟨189, true, ((mkRat (54103) 250000))⟩,
    ⟨349, false, ((mkRat (33647) 100000))⟩,
    ⟨168, true, ((mkRat (109773) 500000))⟩,
    ⟨468, true, ((mkRat (220837) 1000000))⟩,
    ⟨689, true, ((mkRat (12439) 125000))⟩,
    ⟨46, true, ((mkRat (200483) 1000000))⟩,
    ⟨29, true, ((mkRat (256807) 1000000))⟩,
    ⟨39, true, ((mkRat (243381) 500000))⟩,
    ⟨169, true, ((mkRat (14571) 125000))⟩,
    ⟨38, true, ((mkRat (158999) 200000))⟩,
    ⟨48, true, ((mkRat (6429) 12500))⟩,
    ⟨127, true, ((mkRat (133559) 250000))⟩,
    ⟨138, true, ((mkRat (722451) 1000000))⟩,
    ⟨178, true, ((mkRat (468233) 1000000))⟩,
    ⟨248, true, ((mkRat (270469) 500000))⟩,
    ⟨368, true, ((mkRat (49581) 125000))⟩,
    ⟨678, true, ((mkRat (61511) 200000))⟩,
    ⟨27, true, ((mkRat (182223) 1000000))⟩,
    ⟨28, true, ((mkRat (47137) 125000))⟩,
    ⟨79, false, ((mkRat (242831) 500000))⟩,
    ⟨168, true, ((mkRat (220351) 1000000))⟩,
    ⟨234, true, ((mkRat (48553) 100000))⟩,
    ⟨347, true, ((mkRat (4539) 15625))⟩,
    ⟨124, true, ((mkRat (8051) 50000))⟩,
    ⟨478, false, ((mkRat (493463) 1000000))⟩,
    ⟨349, true, ((mkRat (131561) 500000))⟩,
    ⟨189, true, ((mkRat (108453) 500000))⟩,
    ⟨689, true, ((mkRat (49853) 500000))⟩,
    ⟨379, false, ((mkRat (25687) 125000))⟩,
    ⟨489, true, ((mkRat (34961) 200000))⟩,
    ⟨247, true, ((mkRat (290423) 500000))⟩,
    ⟨178, false, ((mkRat (620783) 1000000))⟩,
    ⟨47, true, ((mkRat (797299) 1000000))⟩,
    ⟨367, true, ((mkRat (11717) 50000))⟩,
    ⟨18, true, ((mkRat (271611) 500000))⟩,
    ⟨126, true, ((mkRat (157903) 1000000))⟩,
    ⟨239, true, ((mkRat (253729) 1000000))⟩,
    ⟨16, true, ((mkRat (27333) 125000))⟩,
    ⟨36, true, ((mkRat (39529) 100000))⟩,
    ⟨67, true, ((mkRat (83931) 250000))⟩,
    ⟨369, true, ((mkRat (104087) 500000))⟩,
    ⟨268, true, ((mkRat (7201) 31250))⟩,
    ⟨79, true, ((mkRat (164927) 500000))⟩,
    ⟨179, true, ((mkRat (39969) 250000))⟩,
    ⟨279, true, ((mkRat (213347) 1000000))⟩,
    ⟨89, true, ((mkRat (107893) 500000))⟩,
    ⟨17, true, ((mkRat (161847) 250000))⟩,
    ⟨37, true, ((mkRat (134591) 500000))⟩,
    ⟨48, true, ((mkRat (104191) 200000))⟩,
    ⟨49, true, ((mkRat (582017) 1000000))⟩,
    ⟨37, false, ((mkRat (252741) 500000))⟩,
    ⟨38, true, ((mkRat (198887) 250000))⟩,
    ⟨78, true, ((mkRat (7983) 12500))⟩,
    ⟨127, true, ((mkRat (16793) 31250))⟩,
    ⟨129, true, ((mkRat (460177) 1000000))⟩,
    ⟨137, true, ((mkRat (21017) 50000))⟩,
    ⟨139, true, ((mkRat (208871) 500000))⟩,
    ⟨138, true, ((mkRat (22739) 31250))⟩,
    ⟨178, true, ((mkRat (234891) 500000))⟩,
    ⟨238, true, ((mkRat (439729) 1000000))⟩,
    ⟨278, true, ((mkRat (399347) 1000000))⟩,
    ⟨348, true, ((mkRat (530927) 1000000))⟩,
    ⟨368, true, ((mkRat (5011) 12500))⟩,
    ⟨478, true, ((mkRat (72161) 200000))⟩,
    ⟨469, true, ((mkRat (4977) 31250))⟩,
    ⟨267, true, ((mkRat (145971) 500000))⟩,
    ⟨269, true, ((mkRat (188731) 1000000))⟩,
    ⟨679, true, ((mkRat (115269) 1000000))⟩,
    ⟨189, true, ((mkRat (109497) 500000))⟩,
    ⟨349, false, ((mkRat (168049) 500000))⟩,
    ⟨168, true, ((mkRat (277) 1250))⟩,
    ⟨468, true, ((mkRat (44721) 200000))⟩,
    ⟨689, true, ((mkRat (20183) 200000))⟩,
    ⟨46, true, ((mkRat (101119) 500000))⟩,
    ⟨39, true, ((mkRat (248227) 500000))⟩,
    ⟨169, true, ((mkRat (29309) 250000))⟩,
    ⟨38, true, ((mkRat (20131) 25000))⟩,
    ⟨127, true, ((mkRat (108569) 200000))⟩,
    ⟨138, true, ((mkRat (91217) 125000))⟩,
    ⟨139, true, ((mkRat (41841) 100000))⟩,
    ⟨178, true, ((mkRat (47187) 100000))⟩,
    ⟨248, true, ((mkRat (547037) 1000000))⟩,
    ⟨368, true, ((mkRat (402089) 1000000))⟩,
    ⟨678, true, ((mkRat (4831) 15625))⟩,
    ⟨13, true, ((mkRat (263687) 500000))⟩,
    ⟨27, true, ((mkRat (93137) 500000))⟩,
    ⟨28, true, ((mkRat (95489) 250000))⟩,
    ⟨79, false, ((mkRat (59857) 125000))⟩,
    ⟨168, true, ((mkRat (222373) 1000000))⟩,
    ⟨123, true, ((mkRat (316317) 1000000))⟩,
    ⟨234, true, ((mkRat (246161) 500000))⟩,
    ⟨347, true, ((mkRat (297347) 1000000))⟩,
    ⟨379, true, ((mkRat (18621) 200000))⟩,
    ⟨124, true, ((mkRat (161659) 1000000))⟩,
    ⟨478, false, ((mkRat (487669) 1000000))⟩,
    ⟨349, true, ((mkRat (269361) 1000000))⟩,
    ⟨347, false, ((mkRat (204289) 500000))⟩,
    ⟨189, true, ((mkRat (219469) 1000000))⟩,
    ⟨689, true, ((mkRat (25277) 250000))⟩,
    ⟨379, false, ((mkRat (98599) 500000))⟩,
    ⟨489, true, ((mkRat (89111) 500000))⟩,
    ⟨247, true, ((mkRat (295291) 500000))⟩,
    ⟨178, false, ((mkRat (616693) 1000000))⟩,
    ⟨367, true, ((mkRat (236283) 1000000))⟩,
    ⟨18, true, ((mkRat (273863) 500000))⟩,
    ⟨126, true, ((mkRat (160767) 1000000))⟩,
    ⟨168, true, ((mkRat (224143) 1000000))⟩,
    ⟨239, true, ((mkRat (259251) 1000000))⟩,
    ⟨16, true, ((mkRat (55379) 250000))⟩,
    ⟨36, true, ((mkRat (400643) 1000000))⟩,
    ⟨67, true, ((mkRat (4229) 12500))⟩,
    ⟨369, true, ((mkRat (1059) 5000))⟩,
    ⟨268, true, ((mkRat (233581) 1000000))⟩,
    ⟨79, true, ((mkRat (66481) 200000))⟩,
    ⟨179, true, ((mkRat (32191) 200000))⟩,
    ⟨279, true, ((mkRat (108077) 500000))⟩,
    ⟨89, true, ((mkRat (216267) 1000000))⟩,
    ⟨17, true, ((mkRat (163209) 250000))⟩,
    ⟨37, true, ((mkRat (276033) 1000000))⟩,
    ⟨48, true, ((mkRat (106397) 200000))⟩,
    ⟨49, true, ((mkRat (18383) 31250))⟩,
    ⟨37, false, ((mkRat (494633) 1000000))⟩,
    ⟨38, true, ((mkRat (805721) 1000000))⟩,
    ⟨78, true, ((mkRat (80209) 125000))⟩,
    ⟨127, true, ((mkRat (545709) 1000000))⟩,
    ⟨137, true, ((mkRat (422283) 1000000))⟩,
    ⟨139, true, ((mkRat (105509) 250000))⟩,
    ⟨138, true, ((mkRat (146901) 200000))⟩,
    ⟨238, true, ((mkRat (445251) 1000000))⟩,
    ⟨278, true, ((mkRat (201077) 500000))⟩,
    ⟨348, true, ((mkRat (540583) 1000000))⟩,
    ⟨368, true, ((mkRat (101477) 250000))⟩,
    ⟨478, true, ((mkRat (182111) 500000))⟩,
    ⟨267, true, ((mkRat (74251) 250000))⟩,
    ⟨679, true, ((mkRat (115531) 1000000))⟩,
    ⟨189, true, ((mkRat (22137) 100000))⟩,
    ⟨349, false, ((mkRat (13431) 40000))⟩,
    ⟨468, true, ((mkRat (28253) 125000))⟩,
    ⟨239, true, ((mkRat (51881) 200000))⟩,
    ⟨689, true, ((mkRat (51111) 500000))⟩,
    ⟨239, true, ((mkRat (130151) 500000))⟩,
    ⟨39, true, ((mkRat (126333) 250000))⟩,
    ⟨169, true, ((mkRat (118009) 1000000))⟩,
    ⟨38, true, ((mkRat (814599) 1000000))⟩,
    ⟨127, true, ((mkRat (550771) 1000000))⟩,
    ⟨138, true, ((mkRat (368203) 500000))⟩,
    ⟨139, true, ((mkRat (422809) 1000000))⟩,
    ⟨178, true, ((mkRat (19013) 40000))⟩,
    ⟨238, true, ((mkRat (223151) 500000))⟩,
    ⟨248, true, ((mkRat (110521) 200000))⟩,
    ⟨368, true, ((mkRat (203511) 500000))⟩,
    ⟨678, true, ((mkRat (310753) 1000000))⟩,
    ⟨13, true, ((mkRat (534973) 1000000))⟩,
    ⟨234, true, ((mkRat (9997) 20000))⟩,
    ⟨347, true, ((mkRat (60689) 200000))⟩,
    ⟨379, true, ((mkRat (93809) 1000000))⟩,
    ⟨124, true, ((mkRat (81183) 500000))⟩,
    ⟨349, true, ((mkRat (274971) 1000000))⟩,
    ⟨347, false, ((mkRat (6308) 15625))⟩,
    ⟨189, true, ((mkRat (55451) 250000))⟩,
    ⟨489, true, ((mkRat (45319) 250000))⟩,
    ⟨247, true, ((mkRat (74913) 125000))⟩,
    ⟨178, false, ((mkRat (152679) 250000))⟩,
    ⟨47, true, ((mkRat (81673) 100000))⟩,
    ⟨367, true, ((mkRat (2381) 10000))⟩,
    ⟨18, true, ((mkRat (275969) 500000))⟩,
    ⟨168, true, ((mkRat (7183) 31250))⟩,
    ⟨239, true, ((mkRat (1329) 5000))⟩,
    ⟨16, true, ((mkRat (112721) 500000))⟩,
    ⟨36, true, ((mkRat (81137) 200000))⟩,
    ⟨67, true, ((mkRat (340757) 1000000))⟩,
    ⟨369, true, ((mkRat (4303) 20000))⟩,
    ⟨268, true, ((mkRat (59139) 250000))⟩,
    ⟨79, true, ((mkRat (167987) 500000))⟩,
    ⟨279, true, ((mkRat (219639) 1000000))⟩,
    ⟨89, true, ((mkRat (216697) 1000000))⟩,
    ⟨17, true, ((mkRat (659199) 1000000))⟩,
    ⟨24, false, ((mkRat (689763) 1000000))⟩,
    ⟨37, true, ((mkRat (282131) 1000000))⟩,
    ⟨48, true, ((mkRat (541641) 1000000))⟩,
    ⟨38, true, ((mkRat (815029) 1000000))⟩,
    ⟨78, true, ((mkRat (645671) 1000000))⟩,
    ⟨137, true, ((mkRat (4241) 10000))⟩,
    ⟨139, true, ((mkRat (426159) 1000000))⟩,
    ⟨138, true, ((mkRat (740963) 1000000))⟩,
    ⟨238, true, ((mkRat (2259) 5000))⟩,
    ⟨248, true, ((mkRat (27779) 50000))⟩,
    ⟨278, true, ((mkRat (405639) 1000000))⟩,
    ⟨348, true, ((mkRat (549247) 1000000))⟩,
    ⟨478, true, ((mkRat (91819) 250000))⟩]
theorem ppmp_node_rmmmmppmmStage0Records_eq : ppmp_node_rmmmmppmmStage0Records = ppmp_node_rmmmmppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmppmmStage0Area0_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area1_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area2_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area3_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area4_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area5_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area6_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area7_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area8_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area9_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area10_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area11_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area12_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area13_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area14_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area15_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area16_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area17_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area18_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area19_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area20_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area21_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area22_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area23_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area24_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area25_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area26_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area27_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area28_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area29_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area30_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area31_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area32_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area33_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area34_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area35_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area36_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area37_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area38_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area39_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area40_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area41_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area42_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (504,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area43_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (516,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area44_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (528,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area45_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (540,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area46_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (552,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area47_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (564,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area48_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (576,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area49_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (588,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area50_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (600,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area51_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (612,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area52_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (624,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area53_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (636,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area54_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (648,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area55_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (660,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area56_checked :
    ppmp_node_rmmmmppmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records (672,2) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Area_checked :
    ppmp_node_rmmmmppmmStage0.area.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 2)] ppmp_node_rmmmmppmmStage0Records_eq (by decide +kernel) ppmp_node_rmmmmppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmppmmStage0Area0_checked, ppmp_node_rmmmmppmmStage0Area1_checked, ppmp_node_rmmmmppmmStage0Area2_checked, ppmp_node_rmmmmppmmStage0Area3_checked, ppmp_node_rmmmmppmmStage0Area4_checked, ppmp_node_rmmmmppmmStage0Area5_checked, ppmp_node_rmmmmppmmStage0Area6_checked, ppmp_node_rmmmmppmmStage0Area7_checked, ppmp_node_rmmmmppmmStage0Area8_checked, ppmp_node_rmmmmppmmStage0Area9_checked, ppmp_node_rmmmmppmmStage0Area10_checked, ppmp_node_rmmmmppmmStage0Area11_checked, ppmp_node_rmmmmppmmStage0Area12_checked, ppmp_node_rmmmmppmmStage0Area13_checked, ppmp_node_rmmmmppmmStage0Area14_checked, ppmp_node_rmmmmppmmStage0Area15_checked, ppmp_node_rmmmmppmmStage0Area16_checked, ppmp_node_rmmmmppmmStage0Area17_checked, ppmp_node_rmmmmppmmStage0Area18_checked, ppmp_node_rmmmmppmmStage0Area19_checked, ppmp_node_rmmmmppmmStage0Area20_checked, ppmp_node_rmmmmppmmStage0Area21_checked, ppmp_node_rmmmmppmmStage0Area22_checked, ppmp_node_rmmmmppmmStage0Area23_checked, ppmp_node_rmmmmppmmStage0Area24_checked, ppmp_node_rmmmmppmmStage0Area25_checked, ppmp_node_rmmmmppmmStage0Area26_checked, ppmp_node_rmmmmppmmStage0Area27_checked, ppmp_node_rmmmmppmmStage0Area28_checked, ppmp_node_rmmmmppmmStage0Area29_checked, ppmp_node_rmmmmppmmStage0Area30_checked, ppmp_node_rmmmmppmmStage0Area31_checked, ppmp_node_rmmmmppmmStage0Area32_checked, ppmp_node_rmmmmppmmStage0Area33_checked, ppmp_node_rmmmmppmmStage0Area34_checked, ppmp_node_rmmmmppmmStage0Area35_checked, ppmp_node_rmmmmppmmStage0Area36_checked, ppmp_node_rmmmmppmmStage0Area37_checked, ppmp_node_rmmmmppmmStage0Area38_checked, ppmp_node_rmmmmppmmStage0Area39_checked, ppmp_node_rmmmmppmmStage0Area40_checked, ppmp_node_rmmmmppmmStage0Area41_checked, ppmp_node_rmmmmppmmStage0Area42_checked, ppmp_node_rmmmmppmmStage0Area43_checked, ppmp_node_rmmmmppmmStage0Area44_checked, ppmp_node_rmmmmppmmStage0Area45_checked, ppmp_node_rmmmmppmmStage0Area46_checked, ppmp_node_rmmmmppmmStage0Area47_checked, ppmp_node_rmmmmppmmStage0Area48_checked, ppmp_node_rmmmmppmmStage0Area49_checked, ppmp_node_rmmmmppmmStage0Area50_checked, ppmp_node_rmmmmppmmStage0Area51_checked, ppmp_node_rmmmmppmmStage0Area52_checked, ppmp_node_rmmmmppmmStage0Area53_checked, ppmp_node_rmmmmppmmStage0Area54_checked, ppmp_node_rmmmmppmmStage0Area55_checked, ppmp_node_rmmmmppmmStage0Area56_checked]

theorem ppmp_node_rmmmmppmmStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmppmmStage0.coordinate.factors (16,5)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Factors_checked : ppmp_node_rmmmmppmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmppmmStage0Factors0_checked, ppmp_node_rmmmmppmmStage0Factors1_checked, ppmp_node_rmmmmppmmStage0Factors2_checked]

def ppmp_node_rmmmmppmmStage0CutData1 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmppmmStage0CutBox1 : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204531) 500000), (mkRat (689763) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (91327) 250000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (867357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0CutData1 = some ppmp_node_rmmmmppmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0CutData2 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmppmmStage0CutBox2 : Box := [((mkRat (659199) 1000000), (mkRat (112543) 125000)), ((mkRat (204531) 500000), (mkRat (689763) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (42723) 50000), 1), ((mkRat (91327) 250000), (mkRat (60797) 100000)), ((mkRat (78903) 125000), (mkRat (814963) 1000000)), ((mkRat (867357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0CutBox1 ppmp_node_rmmmmppmmStage0CutData2 = some ppmp_node_rmmmmppmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0CutData3 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmppmmStage0CutBox3 : Box := [((mkRat (135451) 200000), (mkRat (112543) 125000)), ((mkRat (204531) 500000), (mkRat (538413) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103293) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (447929) 500000), 1), ((mkRat (91327) 250000), (mkRat (60797) 100000)), ((mkRat (658873) 1000000), (mkRat (814963) 1000000)), ((mkRat (867357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0CutBox2 ppmp_node_rmmmmppmmStage0CutData3 = some ppmp_node_rmmmmppmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0CutData4 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmppmmStage0CutBox4 : Box := [((mkRat (135451) 200000), (mkRat (112543) 125000)), ((mkRat (204531) 500000), (mkRat (538413) 1000000)), ((mkRat (26363) 250000), (mkRat (18387) 100000)), ((mkRat (103293) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (89707) 100000), 1), ((mkRat (443851) 1000000), (mkRat (60797) 100000)), ((mkRat (658873) 1000000), (mkRat (814933) 1000000)), ((mkRat (867357) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0CutBox3 ppmp_node_rmmmmppmmStage0CutData4 = some ppmp_node_rmmmmppmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0CutData5 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmppmmStage0CutBox5 : Box := [((mkRat (135451) 200000), (mkRat (112543) 125000)), ((mkRat (204531) 500000), (mkRat (538413) 1000000)), ((mkRat (26363) 250000), (mkRat (82031) 500000)), ((mkRat (103293) 1000000), (mkRat (10047) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (89707) 100000), 1), ((mkRat (33097) 62500), (mkRat (60797) 100000)), ((mkRat (358643) 500000), (mkRat (814933) 1000000)), ((mkRat (225647) 250000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0CutBox4 ppmp_node_rmmmmppmmStage0CutData5 = some ppmp_node_rmmmmppmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmppmmStage0CutData6 : List Cut := (ppmp_node_rmmmmppmmStage0.coordinate.updates.drop 25).take 3
def ppmp_node_rmmmmppmmStage0CutBox6 : Box := [((mkRat (135451) 200000), (mkRat (875793) 1000000)), ((mkRat (204531) 500000), (mkRat (538413) 1000000)), ((mkRat (26363) 250000), (mkRat (82031) 500000)), ((mkRat (103293) 1000000), (mkRat (10047) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (89707) 100000), 1), ((mkRat (33097) 62500), (mkRat (60797) 100000)), ((mkRat (365701) 500000), (mkRat (814933) 1000000)), ((mkRat (238059) 250000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmppmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0CutBox5 ppmp_node_rmmmmppmmStage0CutData6 = some ppmp_node_rmmmmppmmStage0CutBox6 := by
  decide +kernel

theorem ppmp_node_rmmmmppmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0.coordinate.updates = some ppmp_node_rmmmmppmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmppmmStage0CutData1 ++ (ppmp_node_rmmmmppmmStage0CutData2 ++ (ppmp_node_rmmmmppmmStage0CutData3 ++ (ppmp_node_rmmmmppmmStage0CutData4 ++ (ppmp_node_rmmmmppmmStage0CutData5 ++ (ppmp_node_rmmmmppmmStage0CutData6)))))
  have hUpdates : chunks = ppmp_node_rmmmmppmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmppmmStage0CutBox6 = ppmp_node_rmmmmppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0Input updates = some ppmp_node_rmmmmppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmppmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmppmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmppmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmppmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmppmmStage0Cut5_checked (ppmp_node_rmmmmppmmStage0Cut6_checked)))))))

theorem ppmp_node_rmmmmppmmStage0Coordinate_checked :
    ppmp_node_rmmmmppmmStage0.coordinate.check .ppmp ppmp_node_rmmmmppmmStage0Input ppmp_node_rmmmmppmmStage0Facts3 ppmp_node_rmmmmppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmppmmStage0Factors_checked ppmp_node_rmmmmppmmStage0Cuts_checked

theorem ppmp_node_rmmmmppmmStage0_checked : ppmp_node_rmmmmppmmStage0.check .ppmp ppmp_node_rmmmmppmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmppmmStage0Signs_checked ppmp_node_rmmmmppmmStage0Area_checked (ppmp_node_rmmmmppmmStage0Records_eq ▸ ppmp_node_rmmmmppmmStage0Coordinate_checked)

theorem ppmp_node_rmmmmppmmEnd_checked : ppmp_node_rmmmmppmmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmmmmppmmStage0_checked
  decide +kernel

def ppmp_node_rmmmmppmm : Branch :=
  .coordinateEnd ppmp_node_rmmmmppmmEnd

theorem ppmp_node_rmmmmppmm_checked : ppmp_node_rmmmmppmm.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmppmmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
