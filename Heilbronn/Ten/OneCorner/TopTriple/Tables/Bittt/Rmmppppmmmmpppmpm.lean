module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmpmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-77695819303) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-302369265143) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-14298211081) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-3159387503) 125000000000)),
    .box (1, 2, 9) true ((mkRat (18623378259) 500000000000)),
    .box (1, 5, 8) true ((mkRat (10523718129) 125000000000)),
    .box (1, 6, 8) true ((mkRat (5630371263) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-13888157459) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-173858148281) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-105107097041) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-2903130749) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-5259423801) 20000000000)),
    .box (3, 5, 8) false ((mkRat (-335698760457) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (645099223) 20000000000)),
    .box (4, 5, 7) true ((mkRat (-80273249741) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-98446599) 25000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17139820299) 25000000000)),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (222427) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (43713) 100000))),
    (.floor (0, 2, 8) true, ((mkRat (19805180049) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (14070474077) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (159095974003) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (199254211641) 250000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (93318654603) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392884494261) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (446379) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (117885366469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (802868331183) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (238206715003) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (190400930819) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (88725147339) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (137941339027) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (96999) 125000))),
    (.cap (1, 3, 8) true .box, ((mkRat (171000593783) 200000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (133139702497) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000)))], #[⟨.relation (.fan (1, 3, 7) 9), [61, 22, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (50499) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [5, 11, 6, 9, 58], ⟨areaIndex (0, 2, 5), true, ((mkRat (98617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 11, 8, 9, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 11, 9, 14, 58], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 7⟩), [16, 25, 17, 20, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (29247) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [18, 26, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (52917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [31, 0, 19, 7, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (183493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 19, 31, 20, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (131199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [33, 19, 31, 21, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (131199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [36, 19, 74, 70, 62], ⟨areaIndex (3, 5, 6), true, ((mkRat (93439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [30, 11, 36, 9, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (1919) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [27, 69, 3, 44, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (113041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 71, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (107003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [35, 27, 20, 44, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (13593) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [37, 27, 22, 44, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (128453) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [18, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (24137) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 77, 38, 3, 22, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (125801) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 23, 28, 2, 7, 17, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (121679) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 5 8), [68, 45, 36, 13, 11, 73, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (24857) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 79, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (125487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [80, 2, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (314453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 50, 85], ⟨areaIndex (0, 1, 9), false, ((mkRat (674271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [73, 72, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (101923) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [76, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (1061) 3125))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [85, 15, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (311487) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (47387) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 82], ⟨areaIndex (1, 3, 9), true, ((mkRat (311801) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 92, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (371191) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 80, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (314453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 82, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (311801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [75, 73, 84], ⟨areaIndex (3, 5, 7), true, ((mkRat (162033) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [75, 38, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (279439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [48, 17, 67, 2, 72, 19, 29], ⟨areaIndex (3, 5, 6), true, ((mkRat (103559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 94, 69, 2, 89, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (17983) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 1, 3, true⟩, [50, 27, 85, 86, 0, 61], ⟨areaIndex (1, 3, 9), false, ((mkRat (539741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 3, 7, false⟩, [50, 27, 85, 86, 88, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (140019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [87, 80, 12, 2, 13, 95, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (61589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [55, 73, 13, 72, 11, 36, 43], ⟨areaIndex (5, 6, 8), true, ((mkRat (102563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 73, 13, 72, 12, 97, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (28649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [58, 99, 11, 9, 10, 90], ⟨areaIndex (0, 5, 7), true, ((mkRat (23801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 99, 11, 9, 50, 71, 78], ⟨areaIndex (1, 5, 7), false, ((mkRat (328121) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 5, false⟩, [61, 101, 27, 92, 83, 94], ⟨areaIndex (1, 5, 9), true, ((mkRat (140933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [100, 38, 82, 19, 20, 101], ⟨areaIndex (3, 6, 7), true, ((mkRat (28741) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [106, 44, 27, 107, 49, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (166543) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [106, 44, 27, 107, 20, 96], ⟨areaIndex (3, 7, 9), true, ((mkRat (36069) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [99, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (36583) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 110, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (134679) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [27, 107, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (326933) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [98, 108, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (185221) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (62231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 7⟩), [16, 113, 17, 20, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (12459) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [91, 78, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (122931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [110, 19, 38, 20, 112], ⟨areaIndex (3, 6, 7), true, ((mkRat (144713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 117, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [114, 27, 20, 44, 106], ⟨areaIndex (3, 7, 9), true, ((mkRat (2357) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [115, 27, 92, 44, 93], ⟨areaIndex (1, 5, 9), true, ((mkRat (78039) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [116, 111, 36, 1, 21, 9, 53], ⟨areaIndex (1, 5, 8), true, ((mkRat (88289) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [91, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (204691) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 85, 38, 3, 92, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (65521) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 120, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (15909) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [125, 15, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (39159) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 123], ⟨areaIndex (1, 3, 4), true, ((mkRat (390691) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (158521) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [120, 61, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (33259) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 128, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (7319) 20000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 121, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (171039) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 124, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (158521) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [98, 118, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (7429) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 131, 105, 2, 111, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (9877) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [51, 122, 11, 2, 3, 126], ⟨areaIndex (0, 5, 7), true, ((mkRat (7451) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [109, 121, 12, 2, 13, 132, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (124277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 118, 13, 72, 12, 115, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (118269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 134, 11, 9, 50, 117, 119], ⟨areaIndex (1, 5, 7), false, ((mkRat (163487) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [129, 38, 124, 19, 20, 120], ⟨areaIndex (3, 6, 7), true, ((mkRat (147649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [138, 44, 27, 121, 49, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (665377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [138, 44, 27, 121, 20, 133], ⟨areaIndex (3, 7, 9), true, ((mkRat (947) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [134, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (19177) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 141, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (33217) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [98, 139, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (75097) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (78707) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [127, 119, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (125427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [141, 19, 38, 20, 143], ⟨areaIndex (3, 6, 7), true, ((mkRat (147953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 146, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (877) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [144, 27, 20, 44, 138], ⟨areaIndex (3, 7, 9), true, ((mkRat (76047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [145, 27, 128, 44, 130], ⟨areaIndex (1, 5, 9), true, ((mkRat (160579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [127, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (103017) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 125, 38, 3, 128, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (8241) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 149, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (63711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [153, 15, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (156711) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 151], ⟨areaIndex (1, 3, 4), true, ((mkRat (196017) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 152], ⟨areaIndex (1, 3, 9), true, ((mkRat (9933) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [149, 61, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (265449) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 156, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (22821) 62500))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 150, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (346579) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 152, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (9933) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [98, 147, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (375789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 159, 135, 2, 142, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (20579) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [140, 150, 12, 2, 13, 160, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (31107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 147, 13, 72, 12, 145, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (23739) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [58, 162, 11, 9, 10, 154], ⟨areaIndex (0, 5, 7), true, ((mkRat (59617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 162, 11, 9, 50, 146, 148], ⟨areaIndex (1, 5, 7), false, ((mkRat (653613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [157, 38, 152, 19, 20, 149], ⟨areaIndex (3, 6, 7), true, ((mkRat (74107) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [166, 44, 27, 150, 49, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (33263) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [166, 44, 27, 150, 20, 161], ⟨areaIndex (3, 7, 9), true, ((mkRat (19027) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [162, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (39179) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 169, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (66347) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [98, 167, 163], ⟨areaIndex (3, 5, 7), true, ((mkRat (376201) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 164], ⟨areaIndex (3, 5, 9), true, ((mkRat (157627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [155, 148, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (15719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [169, 19, 38, 20, 171], ⟨areaIndex (3, 6, 7), true, ((mkRat (148269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 174, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (27417) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [172, 27, 20, 44, 166], ⟨areaIndex (3, 7, 9), true, ((mkRat (76137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [173, 27, 156, 44, 158], ⟨areaIndex (1, 5, 9), true, ((mkRat (40313) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [155, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (206189) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 153, 38, 3, 156, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (131967) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 4 7 8), [41, 2, 154, 23, 170, 159, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (91167) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 177, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (127443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [182, 15, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (313443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 179], ⟨areaIndex (1, 3, 4), true, ((mkRat (392189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 180], ⟨areaIndex (1, 3, 9), true, ((mkRat (317967) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [177, 61, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (265359) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 185, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (14601) 40000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 178, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (86813) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 180, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (317967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [98, 175, 163], ⟨areaIndex (3, 5, 7), true, ((mkRat (5879) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 188, 165, 2, 170, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (104609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [51, 181, 11, 2, 3, 183], ⟨areaIndex (0, 5, 7), true, ((mkRat (29809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [168, 178, 12, 2, 13, 189, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (124449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 175, 13, 72, 12, 173, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (14843) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 191, 11, 9, 50, 174, 176], ⟨areaIndex (1, 5, 7), false, ((mkRat (653569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [186, 38, 180, 19, 20, 177], ⟨areaIndex (3, 6, 7), true, ((mkRat (18537) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [195, 44, 27, 178, 49, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (133049) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [195, 44, 27, 178, 20, 190], ⟨areaIndex (3, 7, 9), true, ((mkRat (38073) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [191, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (197609) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 198, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (5307) 10000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [98, 196, 193], ⟨areaIndex (3, 5, 7), true, ((mkRat (23519) 62500))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 194], ⟨areaIndex (3, 5, 9), true, ((mkRat (315303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [184, 176, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (3931) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [198, 19, 38, 20, 200], ⟨areaIndex (3, 6, 7), true, ((mkRat (9269) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 203, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (109673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [201, 27, 20, 44, 195], ⟨areaIndex (3, 7, 9), true, ((mkRat (152299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [202, 27, 185, 44, 187], ⟨areaIndex (1, 5, 9), true, ((mkRat (80671) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [184, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (206207) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 182, 38, 3, 185, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (131983) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 206, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (63723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [210, 15, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (156723) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 208], ⟨areaIndex (1, 3, 4), true, ((mkRat (392207) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 209], ⟨areaIndex (1, 3, 9), true, ((mkRat (317983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 213, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (365009) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 207, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (173671) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 209, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (317983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [98, 204, 193], ⟨areaIndex (3, 5, 7), true, ((mkRat (47039) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 215, 192, 2, 199, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (105291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [197, 207, 12, 2, 13, 216, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (31113) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 204, 13, 72, 12, 202, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (19) 160))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [58, 218, 11, 9, 10, 211], ⟨areaIndex (0, 5, 7), true, ((mkRat (119237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 218, 11, 9, 50, 203, 205], ⟨areaIndex (1, 5, 7), false, ((mkRat (163391) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [222, 44, 27, 207, 20, 217], ⟨areaIndex (3, 7, 9), true, ((mkRat (152301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [218, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (198291) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 223, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (530691) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 220], ⟨areaIndex (3, 5, 9), true, ((mkRat (315309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [212, 205, 20, 24, 62], ⟨areaIndex (1, 4, 7), true, ((mkRat (31449) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [223, 19, 38, 20, 225], ⟨areaIndex (3, 6, 7), true, ((mkRat (37077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 8, 9⟩), [40, 19, 38, 21, 225], ⟨areaIndex (3, 6, 8), true, ((mkRat (34479) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 227, 41, 20, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (54837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [226, 27, 213, 44, 214], ⟨areaIndex (1, 5, 9), true, ((mkRat (32271) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [212, 13, 31, 3, 19, 10, 55], ⟨areaIndex (1, 4, 6), true, ((mkRat (206209) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [19, 210, 38, 3, 213, 13, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (26397) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [31, 19, 232], ⟨areaIndex (1, 3, 4), true, ((mkRat (392209) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [38, 19, 233], ⟨areaIndex (1, 3, 9), true, ((mkRat (63597) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [61, 235, 27], ⟨areaIndex (3, 7, 9), false, ((mkRat (365007) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 231, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (69471) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 233, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (63597) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [98, 228, 219], ⟨areaIndex (3, 5, 7), true, ((mkRat (376319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 237, 221, 2, 224, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (211117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [55, 228, 13, 72, 12, 226, 44], ⟨areaIndex (5, 6, 9), true, ((mkRat (118751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 240, 11, 9, 50, 227, 230], ⟨areaIndex (1, 5, 7), false, ((mkRat (653563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [61, 228, 238, 19, 21, 230], ⟨areaIndex (1, 6, 8), true, ((mkRat (29753) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [242, 44, 27, 231, 20, 239], ⟨areaIndex (3, 7, 9), true, ((mkRat (152303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [240, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (397117) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [61, 244, 27], ⟨areaIndex (1, 3, 9), false, ((mkRat (530689) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [98, 38, 241], ⟨areaIndex (3, 5, 9), true, ((mkRat (31531) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [244, 19, 38, 20, 246], ⟨areaIndex (3, 6, 7), true, ((mkRat (148309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [247, 27, 235, 44, 236], ⟨areaIndex (1, 5, 9), true, ((mkRat (161357) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [68, 47, 11, 244, 8, 44, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (127447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [249, 2, 12], ⟨areaIndex (0, 1, 9), true, ((mkRat (347357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [248, 72, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (212401) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 7, 9)), [27, 249, 44], ⟨areaIndex (1, 5, 7), true, ((mkRat (347357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 253, 221, 2, 245, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (105663) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (198663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 253, 221, 2, 255, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (13213) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [256, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (12419) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 4, 8, true⟩, [50, 253, 221, 2, 257, 24, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (211439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [258, 9, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (397439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [50, 27, 250, 251, 259, 24, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (124713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 103, 229, 98, 7, 9, 259], ⟨areaIndex (0, 4, 6), true, ((mkRat (21929) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 252 (0, 3, 7) true, [((mkRat (-212401) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 259 (0, 4, 8) false, [((mkRat (-397439) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 234 (1, 3, 4) true, [((mkRat (607791) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 43 (5, 7, 8) true, [((mkRat (-279) 1000), []), (1, [4, 9]), (-1, [4, 11]), (-1, [5, 8]), (1, [5, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 248 (3, 6, 7) false, [((mkRat (-148309) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 244 (3, 7, 9) true, [((mkRat (-152303) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 260 (4, 8, 9) false, [((mkRat (-124713) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 19 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 27 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 261 (0, 4, 6) false, [((mkRat (-21929) 62500), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 243 (1, 6, 8) true, [((mkRat (-29753) 100000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 36 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 247 (3, 5, 9) false, [((mkRat (-31531) 100000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 238 (1, 6, 7) true, [((mkRat (-63597) 200000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 235 (1, 3, 9) true, [((mkRat (-63597) 200000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 229 (3, 6, 8) false, [((mkRat (-34479) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 38 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 31 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 13 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 46 (6, 7, 9) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [6, 13]), (-1, [7, 8]), (1, [7, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 44 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩],
    [⟨0, 9, true, ((mkRat (251047) 500000))⟩,
    ⟨1, 8, true, ((mkRat (373151) 500000))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨2, 8, true, ((mkRat (388683) 500000))⟩,
    ⟨3, 10, true, ((mkRat (491831) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (186161) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (86099) 100000))⟩,
    ⟨4, 9, true, ((mkRat (798169) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (131563) 200000))⟩,
    ⟨6, 3, true, ((mkRat (73079) 500000))⟩,
    ⟨7, 9, false, ((mkRat (436649) 500000))⟩,
    ⟨7, 11, true, ((mkRat (922857) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (888659) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (503939) 1000000))⟩,
    ⟨9, 8, true, ((mkRat (54813) 62500))⟩,
    ⟨9, 10, false, ((mkRat (412081) 500000))⟩,
    ⟨10, 6, false, ((mkRat (807173) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (40099) 50000))⟩,
    ⟨12, 13, false, ((mkRat (816059) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (425291) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (31493) 250000))⟩,
    ⟨15, 5, true, ((mkRat (253899) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (38863) 125000))⟩,
    ⟨17, 13, false, ((mkRat (789127) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (79261) 200000))⟩,
    ⟨19, 7, false, ((mkRat (79587) 125000))⟩,
    ⟨20, 4, false, ((mkRat (195911) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (232079) 250000))⟩,
    ⟨21, 13, true, ((mkRat (249423) 500000))⟩,
    ⟨22, 7, false, ((mkRat (564587) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (67369) 125000))⟩,
    ⟨24, 6, false, ((mkRat (201367) 250000))⟩,
    ⟨25, 6, false, ((mkRat (201199) 250000))⟩,
    ⟨26, 1, false, ((mkRat (888659) 1000000))⟩,
    ⟨27, 3, false, ((mkRat (363381) 1000000))⟩,
    ⟨27, 9, false, ((mkRat (862833) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (116917) 125000))⟩,
    ⟨28, 1, true, ((mkRat (499567) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (26163) 250000))⟩,
    ⟨4, 2, false, ((mkRat (168833) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (445549) 500000))⟩,
    ⟨4, 9, true, ((mkRat (199663) 250000))⟩,
    ⟨5, 10, true, ((mkRat (329177) 500000))⟩,
    ⟨6, 3, true, ((mkRat (73139) 500000))⟩,
    ⟨7, 3, false, ((mkRat (90569) 250000))⟩,
    ⟨7, 9, false, ((mkRat (862809) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (941609) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (875409) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (497123) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (405447) 500000))⟩,
    ⟨29, 6, false, ((mkRat (24347) 31250))⟩,
    ⟨11, 12, false, ((mkRat (159823) 200000))⟩,
    ⟨13, 12, true, ((mkRat (451217) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (130139) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (53161) 200000))⟩,
    ⟨30, 6, true, ((mkRat (85777) 200000))⟩,
    ⟨16, 7, true, ((mkRat (81959) 250000))⟩,
    ⟨17, 13, false, ((mkRat (194181) 250000))⟩,
    ⟨20, 4, false, ((mkRat (95423) 500000))⟩,
    ⟨22, 7, false, ((mkRat (552021) 1000000))⟩,
    ⟨31, 12, false, ((mkRat (792183) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (545113) 1000000))⟩,
    ⟨32, 12, false, ((mkRat (99021) 125000))⟩,
    ⟨32, 13, true, ((mkRat (2761) 5000))⟩,
    ⟨26, 1, false, ((mkRat (875409) 1000000))⟩,
    ⟨27, 3, false, ((mkRat (21813) 62500))⟩,
    ⟨27, 9, false, ((mkRat (86007) 100000))⟩,
    ⟨28, 1, true, ((mkRat (13771) 25000))⟩,
    ⟨28, 2, true, ((mkRat (26559) 250000))⟩,
    ⟨4, 2, false, ((mkRat (16607) 100000))⟩,
    ⟨4, 8, true, ((mkRat (4491) 5000))⟩,
    ⟨4, 9, true, ((mkRat (200059) 250000))⟩,
    ⟨5, 10, true, ((mkRat (20629) 31250))⟩,
    ⟨6, 3, true, ((mkRat (9167) 62500))⟩,
    ⟨7, 3, false, ((mkRat (69069) 200000))⟩,
    ⟨7, 9, false, ((mkRat (859987) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (94719) 100000))⟩,
    ⟨8, 0, false, ((mkRat (27239) 31250))⟩,
    ⟨9, 5, false, ((mkRat (490611) 1000000))⟩,
    ⟨9, 10, false, ((mkRat (401547) 500000))⟩,
    ⟨29, 6, false, ((mkRat (76149) 100000))⟩,
    ⟨13, 12, true, ((mkRat (4639) 10000))⟩,
    ⟨14, 4, true, ((mkRat (65993) 500000))⟩,
    ⟨15, 5, true, ((mkRat (271469) 1000000))⟩,
    ⟨30, 6, true, ((mkRat (28159) 62500))⟩,
    ⟨16, 7, true, ((mkRat (339423) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (773239) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (187107) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (54841) 100000))⟩,
    ⟨31, 12, false, ((mkRat (78421) 100000))⟩,
    ⟨32, 12, false, ((mkRat (97827) 125000))⟩,
    ⟨32, 13, true, ((mkRat (282961) 500000))⟩,
    ⟨26, 1, false, ((mkRat (27239) 31250))⟩,
    ⟨27, 3, false, ((mkRat (67509) 200000))⟩,
    ⟨27, 9, false, ((mkRat (858323) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (27239) 31250)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (67509) 200000)), ((mkRat (65993) 500000), (mkRat (187107) 1000000)), ((mkRat (271469) 1000000), (mkRat (490611) 1000000)), ((mkRat (28159) 62500), (mkRat (76149) 100000)), ((mkRat (339423) 1000000), (mkRat (54841) 100000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (858323) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (4639) 10000), (mkRat (97827) 125000)), ((mkRat (282961) 500000), (mkRat (773239) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-24039614051) 100000000000)),
    .box (0, 3, 6) true ((mkRat (-2129623557) 10000000000)),
    .box (0, 3, 9) true ((mkRat (-5449412011) 12500000000)),
    .box (0, 4, 6) false ((mkRat (-5308618931) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-40579408349) 200000000000)),
    .box (0, 6, 8) true ((mkRat (683700459) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-2154250793) 15625000000)),
    .box (1, 3, 5) false ((mkRat (-23353560313) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-107958171) 5000000000)),
    .box (1, 5, 6) true ((mkRat (-25291854877) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-12294104031) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-41920077283) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-35193933377) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-11164558149) 62500000000)),
    .box (1, 6, 8) true ((mkRat (-1313632943) 6250000000)),
    .box (1, 6, 9) true ((mkRat (4142859177) 50000000000)),
    .box (1, 8, 9) false ((mkRat (-26909237767) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-20680466669) 125000000000)),
    .box (2, 5, 6) false ((mkRat (-25750705299) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-96342428207) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-187096282171) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-81595393243) 500000000000)),
    .box (2, 6, 7) false ((mkRat (6290376667) 100000000000)),
    .box (2, 7, 9) true ((mkRat (73750179) 31250000000)),
    .box (3, 4, 5) true ((mkRat (-99634137313) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-16395768169) 31250000000)),
    .box (3, 5, 9) false ((mkRat (-18881307717) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-12573344203) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-306905094321) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-98477318413) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-16849724247) 100000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (326411022609) 500000000000)),
    .capacity ⟨(6, 7, 8), [], 9, ((6, 8, 9), true)⟩ true ((mkRat (1664868527) 6250000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (7158263) 15625000))),
    (.floor (0, 3, 4) true, ((mkRat (18878878037) 20000000000))),
    (.floor (0, 3, 7) true, ((mkRat (317083) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (40691008971) 50000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (1419349101) 7812500000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 8) true, ((mkRat (164320231787) 1000000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 7) false .box, ((mkRat (27239) 31250))),
    (.cap (0, 3, 4) true .box, ((mkRat (15381533647) 15625000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (59573666913) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (7264614389) 7812500000))),
    (.cap (0, 4, 8) false .box, ((mkRat (4151048427) 6250000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (3685482889) 7812500000))),
    (.cap (1, 2, 7) true .box, ((mkRat (864308057) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (25219839969) 50000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (752087) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (97253717727) 125000000000))),
    (.cap (1, 6, 8) true .box, ((mkRat (52516546863) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (73335794051) 125000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (371632147799) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 5), [26, 6, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (4379) 12500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [41, 16, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (380087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [3, 7, 5, 6, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (24613) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 7⟩), [11, 18, 12, 14, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (3333) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 0, 13, 3, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (302001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 8⟩), [23, 3, 44, 35, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (403807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [25, 48, 23, 4, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (1556) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [21, 13, 20, 15, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (897) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [23, 13, 53, 49, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (3553) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [51, 7, 23, 6, 35], ⟨areaIndex (4, 5, 8), true, ((mkRat (107111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [52, 19, 14, 30, 47], ⟨areaIndex (1, 5, 7), true, ((mkRat (291639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 5, 6, 7⟩), [25, 28, 53, 29, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (102251) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 3 5 6 8), [54, 46, 28, 3, 53, 6, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (107591) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 5 7 9), [56, 10, 30, 2, 19, 7, 38], ⟨areaIndex (1, 5, 9), true, ((mkRat (2596) 15625))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [9, 22, 31, 3, 10, 20, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (1043) 5000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 7 9), [14, 31, 19, 53, 16, 57, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (208989) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [48, 32, 7, 61, 5, 30, 45], ⟨areaIndex (0, 7, 9), true, ((mkRat (79387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [59, 1, 8], ⟨areaIndex (0, 1, 9), true, ((mkRat (22009) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [24, 50, 60], ⟨areaIndex (0, 3, 9), true, ((mkRat (603601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 64, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (23327) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [55, 6, 7], ⟨areaIndex (0, 4, 8), true, ((mkRat (200111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [33, 19, 62, 63, 66, 17, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (62889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, true⟩, [34, 20, 58, 50, 10, 65, 67], ⟨areaIndex (6, 8, 9), false, ((mkRat (46149) 500000))⟩⟩]⟩, .interval 31 68⟩

def bittt_node_rmmppppmmmmpppmpmStage0Input : Box := [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]

def bittt_node_rmmppppmmmmpppmpmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmpmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmpmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmpmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts0 bittt_node_rmmppppmmmmpppmpmStage0SignData1 = some bittt_node_rmmppppmmmmpppmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmpmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmpmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts1 bittt_node_rmmppppmmmmpppmpmStage0SignData2 = some bittt_node_rmmppppmmmmpppmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmpmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmpmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts2 bittt_node_rmmppppmmmmpppmpmStage0SignData3 = some bittt_node_rmmppppmmmmpppmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmpmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmpmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts3 bittt_node_rmmppppmmmmpppmpmStage0SignData4 = some bittt_node_rmmppppmmmmpppmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmpmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmpmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts4 bittt_node_rmmppppmmmmpppmpmStage0SignData5 = some bittt_node_rmmppppmmmmpppmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts0 bittt_node_rmmppppmmmmpppmpmStage0.signs = some bittt_node_rmmppppmmmmpppmpmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmpmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmpmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmpmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmpmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmpmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmpmStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (222427) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (43713) 100000))⟩,
    ⟨28, true, ((mkRat (19805180049) 50000000000))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (14070474077) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (159095974003) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (199254211641) 250000000000))⟩,
    ⟨15, false, ((mkRat (93318654603) 500000000000))⟩,
    ⟨17, false, ((mkRat (446379) 500000))⟩,
    ⟨18, false, ((mkRat (392884494261) 500000000000))⟩,
    ⟨24, false, ((mkRat (446379) 500000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (117885366469) 200000000000))⟩,
    ⟨37, false, ((mkRat (802868331183) 1000000000000))⟩,
    ⟨38, false, ((mkRat (238206715003) 250000000000))⟩,
    ⟨47, false, ((mkRat (190400930819) 200000000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨127, false, ((mkRat (88725147339) 100000000000))⟩,
    ⟨134, false, ((mkRat (137941339027) 200000000000))⟩,
    ⟨137, false, ((mkRat (96999) 125000))⟩,
    ⟨138, false, ((mkRat (171000593783) 200000000000))⟩,
    ⟨157, false, ((mkRat (133139702497) 200000000000))⟩,
    ⟨347, false, ((mkRat (86894711169) 125000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨379, false, ((mkRat (50499) 125000))⟩,
    ⟨25, true, ((mkRat (98617) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨135, true, ((mkRat (29247) 250000))⟩,
    ⟨147, true, ((mkRat (52917) 500000))⟩,
    ⟨36, true, ((mkRat (183493) 1000000))⟩,
    ⟨367, true, ((mkRat (131199) 1000000))⟩,
    ⟨368, true, ((mkRat (131199) 1000000))⟩,
    ⟨356, true, ((mkRat (93439) 1000000))⟩,
    ⟨458, true, ((mkRat (1919) 12500))⟩,
    ⟨79, true, ((mkRat (113041) 1000000))⟩,
    ⟨178, true, ((mkRat (107003) 1000000))⟩,
    ⟨379, true, ((mkRat (13593) 100000))⟩,
    ⟨159, true, ((mkRat (128453) 1000000))⟩,
    ⟨146, true, ((mkRat (24137) 125000))⟩,
    ⟨169, true, ((mkRat (125801) 1000000))⟩,
    ⟨135, true, ((mkRat (121679) 1000000))⟩,
    ⟨567, true, ((mkRat (24857) 250000))⟩,
    ⟨79, true, ((mkRat (125487) 1000000))⟩,
    ⟨19, true, ((mkRat (314453) 1000000))⟩,
    ⟨19, false, ((mkRat (674271) 1000000))⟩,
    ⟨37, true, ((mkRat (101923) 250000))⟩,
    ⟨48, true, ((mkRat (1061) 3125))⟩,
    ⟨78, true, ((mkRat (311487) 1000000))⟩,
    ⟨134, true, ((mkRat (47387) 125000))⟩,
    ⟨139, true, ((mkRat (311801) 1000000))⟩,
    ⟨379, false, ((mkRat (371191) 1000000))⟩,
    ⟨157, true, ((mkRat (314453) 1000000))⟩,
    ⟨167, true, ((mkRat (311801) 1000000))⟩,
    ⟨357, true, ((mkRat (162033) 500000))⟩,
    ⟨359, true, ((mkRat (279439) 1000000))⟩,
    ⟨356, true, ((mkRat (103559) 1000000))⟩,
    ⟨458, true, ((mkRat (17983) 100000))⟩,
    ⟨139, false, ((mkRat (539741) 1000000))⟩,
    ⟨379, true, ((mkRat (140019) 1000000))⟩,
    ⟨567, true, ((mkRat (61589) 500000))⟩,
    ⟨568, true, ((mkRat (102563) 500000))⟩,
    ⟨569, true, ((mkRat (28649) 250000))⟩,
    ⟨57, true, ((mkRat (23801) 200000))⟩,
    ⟨157, false, ((mkRat (328121) 500000))⟩,
    ⟨159, true, ((mkRat (140933) 1000000))⟩,
    ⟨367, true, ((mkRat (28741) 200000))⟩,
    ⟨19, false, ((mkRat (166543) 250000))⟩,
    ⟨379, true, ((mkRat (36069) 250000))⟩,
    ⟨48, true, ((mkRat (36583) 100000))⟩,
    ⟨139, false, ((mkRat (134679) 250000))⟩,
    ⟨157, true, ((mkRat (326933) 1000000))⟩,
    ⟨357, true, ((mkRat (185221) 500000))⟩,
    ⟨359, true, ((mkRat (62231) 200000))⟩,
    ⟨135, true, ((mkRat (12459) 100000))⟩,
    ⟨147, true, ((mkRat (122931) 1000000))⟩,
    ⟨367, true, ((mkRat (144713) 1000000))⟩,
    ⟨178, true, ((mkRat (109291) 1000000))⟩,
    ⟨379, true, ((mkRat (2357) 15625))⟩,
    ⟨159, true, ((mkRat (78039) 500000))⟩,
    ⟨158, true, ((mkRat (88289) 500000))⟩,
    ⟨146, true, ((mkRat (204691) 1000000))⟩,
    ⟨169, true, ((mkRat (65521) 500000))⟩,
    ⟨79, true, ((mkRat (15909) 125000))⟩,
    ⟨78, true, ((mkRat (39159) 125000))⟩,
    ⟨134, true, ((mkRat (390691) 1000000))⟩,
    ⟨139, true, ((mkRat (158521) 500000))⟩,
    ⟨139, false, ((mkRat (33259) 62500))⟩,
    ⟨379, false, ((mkRat (7319) 20000))⟩,
    ⟨157, true, ((mkRat (171039) 500000))⟩,
    ⟨167, true, ((mkRat (158521) 500000))⟩,
    ⟨357, true, ((mkRat (7429) 20000))⟩,
    ⟨458, true, ((mkRat (9877) 50000))⟩,
    ⟨57, true, ((mkRat (7451) 62500))⟩,
    ⟨567, true, ((mkRat (124277) 1000000))⟩,
    ⟨569, true, ((mkRat (118269) 1000000))⟩,
    ⟨157, false, ((mkRat (163487) 250000))⟩,
    ⟨367, true, ((mkRat (147649) 1000000))⟩,
    ⟨19, false, ((mkRat (665377) 1000000))⟩,
    ⟨379, true, ((mkRat (947) 6250))⟩,
    ⟨48, true, ((mkRat (19177) 50000))⟩,
    ⟨139, false, ((mkRat (33217) 62500))⟩,
    ⟨357, true, ((mkRat (75097) 200000))⟩,
    ⟨359, true, ((mkRat (78707) 250000))⟩,
    ⟨147, true, ((mkRat (125427) 1000000))⟩,
    ⟨367, true, ((mkRat (147953) 1000000))⟩,
    ⟨178, true, ((mkRat (877) 8000))⟩,
    ⟨379, true, ((mkRat (76047) 500000))⟩,
    ⟨159, true, ((mkRat (160579) 1000000))⟩,
    ⟨146, true, ((mkRat (103017) 500000))⟩,
    ⟨169, true, ((mkRat (8241) 62500))⟩,
    ⟨79, true, ((mkRat (63711) 500000))⟩,
    ⟨78, true, ((mkRat (156711) 500000))⟩,
    ⟨134, true, ((mkRat (196017) 500000))⟩,
    ⟨139, true, ((mkRat (9933) 31250))⟩,
    ⟨139, false, ((mkRat (265449) 500000))⟩,
    ⟨379, false, ((mkRat (22821) 62500))⟩,
    ⟨157, true, ((mkRat (346579) 1000000))⟩,
    ⟨167, true, ((mkRat (9933) 31250))⟩,
    ⟨357, true, ((mkRat (375789) 1000000))⟩,
    ⟨458, true, ((mkRat (20579) 100000))⟩,
    ⟨567, true, ((mkRat (31107) 250000))⟩,
    ⟨569, true, ((mkRat (23739) 200000))⟩,
    ⟨57, true, ((mkRat (59617) 500000))⟩,
    ⟨157, false, ((mkRat (653613) 1000000))⟩,
    ⟨367, true, ((mkRat (74107) 500000))⟩,
    ⟨19, false, ((mkRat (33263) 50000))⟩,
    ⟨379, true, ((mkRat (19027) 125000))⟩,
    ⟨48, true, ((mkRat (39179) 100000))⟩,
    ⟨139, false, ((mkRat (66347) 125000))⟩,
    ⟨357, true, ((mkRat (376201) 1000000))⟩,
    ⟨359, true, ((mkRat (157627) 500000))⟩,
    ⟨147, true, ((mkRat (15719) 125000))⟩,
    ⟨367, true, ((mkRat (148269) 1000000))⟩,
    ⟨178, true, ((mkRat (27417) 250000))⟩,
    ⟨379, true, ((mkRat (76137) 500000))⟩,
    ⟨159, true, ((mkRat (40313) 250000))⟩,
    ⟨146, true, ((mkRat (206189) 1000000))⟩,
    ⟨169, true, ((mkRat (131967) 1000000))⟩,
    ⟨158, true, ((mkRat (91167) 500000))⟩,
    ⟨79, true, ((mkRat (127443) 1000000))⟩,
    ⟨78, true, ((mkRat (313443) 1000000))⟩,
    ⟨134, true, ((mkRat (392189) 1000000))⟩,
    ⟨139, true, ((mkRat (317967) 1000000))⟩,
    ⟨139, false, ((mkRat (265359) 500000))⟩,
    ⟨379, false, ((mkRat (14601) 40000))⟩,
    ⟨157, true, ((mkRat (86813) 250000))⟩,
    ⟨167, true, ((mkRat (317967) 1000000))⟩,
    ⟨357, true, ((mkRat (5879) 15625))⟩,
    ⟨458, true, ((mkRat (104609) 500000))⟩,
    ⟨57, true, ((mkRat (29809) 250000))⟩,
    ⟨567, true, ((mkRat (124449) 1000000))⟩,
    ⟨569, true, ((mkRat (14843) 125000))⟩,
    ⟨157, false, ((mkRat (653569) 1000000))⟩,
    ⟨367, true, ((mkRat (18537) 125000))⟩,
    ⟨19, false, ((mkRat (133049) 200000))⟩,
    ⟨379, true, ((mkRat (38073) 250000))⟩,
    ⟨48, true, ((mkRat (197609) 500000))⟩,
    ⟨139, false, ((mkRat (5307) 10000))⟩,
    ⟨357, true, ((mkRat (23519) 62500))⟩,
    ⟨359, true, ((mkRat (315303) 1000000))⟩,
    ⟨147, true, ((mkRat (3931) 31250))⟩,
    ⟨367, true, ((mkRat (9269) 62500))⟩,
    ⟨178, true, ((mkRat (109673) 1000000))⟩,
    ⟨379, true, ((mkRat (152299) 1000000))⟩,
    ⟨159, true, ((mkRat (80671) 500000))⟩,
    ⟨146, true, ((mkRat (206207) 1000000))⟩,
    ⟨169, true, ((mkRat (131983) 1000000))⟩,
    ⟨79, true, ((mkRat (63723) 500000))⟩,
    ⟨78, true, ((mkRat (156723) 500000))⟩,
    ⟨134, true, ((mkRat (392207) 1000000))⟩,
    ⟨139, true, ((mkRat (317983) 1000000))⟩,
    ⟨379, false, ((mkRat (365009) 1000000))⟩,
    ⟨157, true, ((mkRat (173671) 500000))⟩,
    ⟨167, true, ((mkRat (317983) 1000000))⟩,
    ⟨357, true, ((mkRat (47039) 125000))⟩,
    ⟨458, true, ((mkRat (105291) 500000))⟩,
    ⟨567, true, ((mkRat (31113) 250000))⟩,
    ⟨569, true, ((mkRat (19) 160))⟩,
    ⟨57, true, ((mkRat (119237) 1000000))⟩,
    ⟨157, false, ((mkRat (163391) 250000))⟩,
    ⟨379, true, ((mkRat (152301) 1000000))⟩,
    ⟨48, true, ((mkRat (198291) 500000))⟩,
    ⟨139, false, ((mkRat (530691) 1000000))⟩,
    ⟨359, true, ((mkRat (315309) 1000000))⟩,
    ⟨147, true, ((mkRat (31449) 250000))⟩,
    ⟨367, true, ((mkRat (37077) 250000))⟩,
    ⟨368, true, ((mkRat (34479) 250000))⟩,
    ⟨178, true, ((mkRat (54837) 500000))⟩,
    ⟨159, true, ((mkRat (32271) 200000))⟩,
    ⟨146, true, ((mkRat (206209) 1000000))⟩,
    ⟨169, true, ((mkRat (26397) 200000))⟩,
    ⟨134, true, ((mkRat (392209) 1000000))⟩,
    ⟨139, true, ((mkRat (63597) 200000))⟩,
    ⟨379, false, ((mkRat (365007) 1000000))⟩,
    ⟨157, true, ((mkRat (69471) 200000))⟩,
    ⟨167, true, ((mkRat (63597) 200000))⟩,
    ⟨357, true, ((mkRat (376319) 1000000))⟩,
    ⟨458, true, ((mkRat (211117) 1000000))⟩,
    ⟨569, true, ((mkRat (118751) 1000000))⟩,
    ⟨157, false, ((mkRat (653563) 1000000))⟩,
    ⟨168, true, ((mkRat (29753) 100000))⟩,
    ⟨379, true, ((mkRat (152303) 1000000))⟩,
    ⟨48, true, ((mkRat (397117) 1000000))⟩,
    ⟨139, false, ((mkRat (530689) 1000000))⟩,
    ⟨359, true, ((mkRat (31531) 100000))⟩,
    ⟨367, true, ((mkRat (148309) 1000000))⟩,
    ⟨159, true, ((mkRat (161357) 1000000))⟩,
    ⟨79, true, ((mkRat (127447) 1000000))⟩,
    ⟨19, true, ((mkRat (347357) 1000000))⟩,
    ⟨37, true, ((mkRat (212401) 500000))⟩,
    ⟨157, true, ((mkRat (347357) 1000000))⟩,
    ⟨458, true, ((mkRat (105663) 500000))⟩,
    ⟨48, true, ((mkRat (198663) 500000))⟩,
    ⟨458, true, ((mkRat (13213) 62500))⟩,
    ⟨48, true, ((mkRat (12419) 31250))⟩,
    ⟨458, true, ((mkRat (211439) 1000000))⟩,
    ⟨48, true, ((mkRat (397439) 1000000))⟩,
    ⟨489, true, ((mkRat (124713) 1000000))⟩,
    ⟨46, true, ((mkRat (21929) 62500))⟩]
theorem bittt_node_rmmppppmmmmpppmpmStage0Records_eq : bittt_node_rmmppppmmmmpppmpmStage0Records = bittt_node_rmmppppmmmmpppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmpmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records (192,4) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 4)] bittt_node_rmmppppmmmmpppmpmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpmStage0Area0_checked, bittt_node_rmmppppmmmmpppmpmStage0Area1_checked, bittt_node_rmmppppmmmmpppmpmStage0Area2_checked, bittt_node_rmmppppmmmmpppmpmStage0Area3_checked, bittt_node_rmmppppmmmmpppmpmStage0Area4_checked, bittt_node_rmmppppmmmmpppmpmStage0Area5_checked, bittt_node_rmmppppmmmmpppmpmStage0Area6_checked, bittt_node_rmmppppmmmmpppmpmStage0Area7_checked, bittt_node_rmmppppmmmmpppmpmStage0Area8_checked, bittt_node_rmmppppmmmmpppmpmStage0Area9_checked, bittt_node_rmmppppmmmmpppmpmStage0Area10_checked, bittt_node_rmmppppmmmmpppmpmStage0Area11_checked, bittt_node_rmmppppmmmmpppmpmStage0Area12_checked, bittt_node_rmmppppmmmmpppmpmStage0Area13_checked, bittt_node_rmmppppmmmmpppmpmStage0Area14_checked, bittt_node_rmmppppmmmmpppmpmStage0Area15_checked, bittt_node_rmmppppmmmmpppmpmStage0Area16_checked]

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Factors_checked : bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmpmStage0Factors1_checked, bittt_node_rmmppppmmmmpppmpmStage0Factors2_checked, bittt_node_rmmppppmmmmpppmpmStage0Factors3_checked, bittt_node_rmmppppmmmmpppmpmStage0Factors4_checked]

def bittt_node_rmmppppmmmmpppmpmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (388683) 500000), 1), ((mkRat (251047) 500000), (mkRat (880161) 1000000)), ((mkRat (491831) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0CutData1 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (86099) 100000), 1), ((mkRat (798169) 1000000), (mkRat (880161) 1000000)), ((mkRat (131563) 200000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox1 bittt_node_rmmppppmmmmpppmpmStage0CutData2 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (503939) 1000000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (436649) 500000)), ((mkRat (131563) 200000), (mkRat (880159) 1000000)), ((mkRat (922857) 1000000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox2 bittt_node_rmmppppmmmmpppmpmStage0CutData3 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (503939) 1000000)), ((mkRat (93047) 250000), (mkRat (807173) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (436649) 500000)), ((mkRat (131563) 200000), (mkRat (412081) 500000)), ((mkRat (922857) 1000000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (482273) 1000000), (mkRat (816059) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox3 bittt_node_rmmppppmmmmpppmpmStage0CutData4 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (394971) 1000000)), ((mkRat (31493) 250000), (mkRat (209057) 1000000)), ((mkRat (253899) 1000000), (mkRat (503939) 1000000)), ((mkRat (79261) 200000), (mkRat (807173) 1000000)), ((mkRat (38863) 125000), (mkRat (81589) 125000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (436649) 500000)), ((mkRat (131563) 200000), (mkRat (412081) 500000)), ((mkRat (922857) 1000000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (482273) 1000000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox4 bittt_node_rmmppppmmmmpppmpmStage0CutData5 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (394971) 1000000)), ((mkRat (31493) 250000), (mkRat (195911) 1000000)), ((mkRat (253899) 1000000), (mkRat (503939) 1000000)), ((mkRat (79261) 200000), (mkRat (807173) 1000000)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (436649) 500000)), ((mkRat (131563) 200000), (mkRat (412081) 500000)), ((mkRat (232079) 250000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (249423) 500000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox5 bittt_node_rmmppppmmmmpppmpmStage0CutData6 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (43713) 100000), (mkRat (888659) 1000000)), ((mkRat (104169) 1000000), (mkRat (186161) 1000000)), ((mkRat (73079) 500000), (mkRat (363381) 1000000)), ((mkRat (31493) 250000), (mkRat (195911) 1000000)), ((mkRat (253899) 1000000), (mkRat (503939) 1000000)), ((mkRat (79261) 200000), (mkRat (201199) 250000)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (436649) 500000)), ((mkRat (131563) 200000), (mkRat (412081) 500000)), ((mkRat (232079) 250000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (67369) 125000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox6 bittt_node_rmmppppmmmmpppmpmStage0CutData7 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (499567) 1000000), (mkRat (888659) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73079) 500000), (mkRat (363381) 1000000)), ((mkRat (31493) 250000), (mkRat (195911) 1000000)), ((mkRat (253899) 1000000), (mkRat (503939) 1000000)), ((mkRat (79261) 200000), (mkRat (201199) 250000)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (54813) 62500), 1), ((mkRat (798169) 1000000), (mkRat (862833) 1000000)), ((mkRat (131563) 200000), (mkRat (412081) 500000)), ((mkRat (116917) 125000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (67369) 125000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox7 bittt_node_rmmppppmmmmpppmpmStage0CutData8 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (888659) 1000000)), ((mkRat (499567) 1000000), (mkRat (888659) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73139) 500000), (mkRat (90569) 250000)), ((mkRat (31493) 250000), (mkRat (195911) 1000000)), ((mkRat (253899) 1000000), (mkRat (503939) 1000000)), ((mkRat (79261) 200000), (mkRat (201199) 250000)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (862833) 1000000)), ((mkRat (329177) 500000), (mkRat (412081) 500000)), ((mkRat (116917) 125000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (67369) 125000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox8 bittt_node_rmmppppmmmmpppmpmStage0CutData9 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (499567) 1000000), (mkRat (888659) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73139) 500000), (mkRat (90569) 250000)), ((mkRat (31493) 250000), (mkRat (195911) 1000000)), ((mkRat (253899) 1000000), (mkRat (497123) 1000000)), ((mkRat (79261) 200000), (mkRat (201199) 250000)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (862809) 1000000)), ((mkRat (329177) 500000), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (425291) 1000000), (mkRat (40099) 50000)), ((mkRat (67369) 125000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox9 bittt_node_rmmppppmmmmpppmpmStage0CutData10 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (499567) 1000000), (mkRat (888659) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73139) 500000), (mkRat (90569) 250000)), ((mkRat (130139) 1000000), (mkRat (195911) 1000000)), ((mkRat (53161) 200000), (mkRat (497123) 1000000)), ((mkRat (79261) 200000), (mkRat (24347) 31250)), ((mkRat (38863) 125000), (mkRat (564587) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (862809) 1000000)), ((mkRat (329177) 500000), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (451217) 1000000), (mkRat (159823) 200000)), ((mkRat (67369) 125000), (mkRat (789127) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox10 bittt_node_rmmppppmmmmpppmpmStage0CutData11 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (499567) 1000000), (mkRat (888659) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73139) 500000), (mkRat (90569) 250000)), ((mkRat (130139) 1000000), (mkRat (95423) 500000)), ((mkRat (53161) 200000), (mkRat (497123) 1000000)), ((mkRat (85777) 200000), (mkRat (24347) 31250)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (862809) 1000000)), ((mkRat (329177) 500000), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (451217) 1000000), (mkRat (159823) 200000)), ((mkRat (67369) 125000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox11 bittt_node_rmmppppmmmmpppmpmStage0CutData12 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (499567) 1000000), (mkRat (875409) 1000000)), ((mkRat (26163) 250000), (mkRat (168833) 1000000)), ((mkRat (73139) 500000), (mkRat (90569) 250000)), ((mkRat (130139) 1000000), (mkRat (95423) 500000)), ((mkRat (53161) 200000), (mkRat (497123) 1000000)), ((mkRat (85777) 200000), (mkRat (24347) 31250)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (862809) 1000000)), ((mkRat (329177) 500000), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (451217) 1000000), (mkRat (99021) 125000)), ((mkRat (2761) 5000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox12 bittt_node_rmmppppmmmmpppmpmStage0CutData13 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (13771) 25000), (mkRat (875409) 1000000)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (73139) 500000), (mkRat (21813) 62500)), ((mkRat (130139) 1000000), (mkRat (95423) 500000)), ((mkRat (53161) 200000), (mkRat (497123) 1000000)), ((mkRat (85777) 200000), (mkRat (24347) 31250)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (445549) 500000), 1), ((mkRat (199663) 250000), (mkRat (86007) 100000)), ((mkRat (329177) 500000), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (451217) 1000000), (mkRat (99021) 125000)), ((mkRat (2761) 5000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox13 bittt_node_rmmppppmmmmpppmpmStage0CutData14 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (875409) 1000000)), ((mkRat (13771) 25000), (mkRat (875409) 1000000)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (69069) 200000)), ((mkRat (130139) 1000000), (mkRat (95423) 500000)), ((mkRat (53161) 200000), (mkRat (497123) 1000000)), ((mkRat (85777) 200000), (mkRat (24347) 31250)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (86007) 100000)), ((mkRat (20629) 31250), (mkRat (405447) 500000)), ((mkRat (941609) 1000000), 1), ((mkRat (451217) 1000000), (mkRat (99021) 125000)), ((mkRat (2761) 5000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox14 bittt_node_rmmppppmmmmpppmpmStage0CutData15 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (875409) 1000000)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (69069) 200000)), ((mkRat (130139) 1000000), (mkRat (95423) 500000)), ((mkRat (53161) 200000), (mkRat (490611) 1000000)), ((mkRat (85777) 200000), (mkRat (24347) 31250)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (859987) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (451217) 1000000), (mkRat (99021) 125000)), ((mkRat (2761) 5000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox15 bittt_node_rmmppppmmmmpppmpmStage0CutData16 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData17 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (875409) 1000000)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (69069) 200000)), ((mkRat (65993) 500000), (mkRat (95423) 500000)), ((mkRat (271469) 1000000), (mkRat (490611) 1000000)), ((mkRat (28159) 62500), (mkRat (76149) 100000)), ((mkRat (81959) 250000), (mkRat (552021) 1000000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (859987) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (4639) 10000), (mkRat (99021) 125000)), ((mkRat (2761) 5000), (mkRat (194181) 250000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox16 bittt_node_rmmppppmmmmpppmpmStage0CutData17 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData18 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (875409) 1000000)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (69069) 200000)), ((mkRat (65993) 500000), (mkRat (187107) 1000000)), ((mkRat (271469) 1000000), (mkRat (490611) 1000000)), ((mkRat (28159) 62500), (mkRat (76149) 100000)), ((mkRat (339423) 1000000), (mkRat (54841) 100000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (859987) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (4639) 10000), (mkRat (78421) 100000)), ((mkRat (2761) 5000), (mkRat (773239) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox17 bittt_node_rmmppppmmmmpppmpmStage0CutData18 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox18 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmStage0CutData19 : List Cut := (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rmmppppmmmmpppmpmStage0CutBox19 : Box := [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (27239) 31250)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (67509) 200000)), ((mkRat (65993) 500000), (mkRat (187107) 1000000)), ((mkRat (271469) 1000000), (mkRat (490611) 1000000)), ((mkRat (28159) 62500), (mkRat (76149) 100000)), ((mkRat (339423) 1000000), (mkRat (54841) 100000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (858323) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (4639) 10000), (mkRat (97827) 125000)), ((mkRat (282961) 500000), (mkRat (773239) 1000000))]
theorem bittt_node_rmmppppmmmmpppmpmStage0Cut19_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0CutBox18 bittt_node_rmmppppmmmmpppmpmStage0CutData19 = some bittt_node_rmmppppmmmmpppmpmStage0CutBox19 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmpmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData12 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData13 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData14 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData15 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData16 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData17 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData18 ++ (bittt_node_rmmppppmmmmpppmpmStage0CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmpmStage0CutBox19 = bittt_node_rmmppppmmmmpppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0Input updates = some bittt_node_rmmppppmmmmpppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut17_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmpmStage0Cut18_checked (bittt_node_rmmppppmmmmpppmpmStage0Cut19_checked))))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmpmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmpmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input bittt_node_rmmppppmmmmpppmpmStage0Facts5 bittt_node_rmmppppmmmmpppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmpmStage0Factors_checked bittt_node_rmmppppmmmmpppmpmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmpmStage0_checked : bittt_node_rmmppppmmmmpppmpmStage0.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmpmStage0Signs_checked bittt_node_rmmppppmmmmpppmpmStage0Area_checked (bittt_node_rmmppppmmmmpppmpmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmpmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmpmEndInput : Box := [((mkRat (347) 500), (mkRat (27239) 31250)), ((mkRat (13771) 25000), (mkRat (27239) 31250)), ((mkRat (26559) 250000), (mkRat (16607) 100000)), ((mkRat (9167) 62500), (mkRat (67509) 200000)), ((mkRat (65993) 500000), (mkRat (187107) 1000000)), ((mkRat (271469) 1000000), (mkRat (490611) 1000000)), ((mkRat (28159) 62500), (mkRat (76149) 100000)), ((mkRat (339423) 1000000), (mkRat (54841) 100000)), ((mkRat (4491) 5000), 1), ((mkRat (200059) 250000), (mkRat (858323) 1000000)), ((mkRat (20629) 31250), (mkRat (401547) 500000)), ((mkRat (94719) 100000), 1), ((mkRat (4639) 10000), (mkRat (97827) 125000)), ((mkRat (282961) 500000), (mkRat (773239) 1000000))]

def bittt_node_rmmppppmmmmpppmpmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmpmEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmpmEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmpmEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmEndFacts0
theorem bittt_node_rmmppppmmmmpppmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts0 bittt_node_rmmppppmmmmpppmpmEndSignData1 = some bittt_node_rmmppppmmmmpppmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmpmEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmpmEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmEndFacts1
theorem bittt_node_rmmppppmmmmpppmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts1 bittt_node_rmmppppmmmmpppmpmEndSignData2 = some bittt_node_rmmppppmmmmpppmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmpmEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmpmEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmEndFacts2
theorem bittt_node_rmmppppmmmmpppmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts2 bittt_node_rmmppppmmmmpppmpmEndSignData3 = some bittt_node_rmmppppmmmmpppmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmpmEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmpmEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmEndFacts3
theorem bittt_node_rmmppppmmmmpppmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts3 bittt_node_rmmppppmmmmpppmpmEndSignData4 = some bittt_node_rmmppppmmmmpppmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmpmEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmpmEnd.signs.drop 32).take 6
def bittt_node_rmmppppmmmmpppmpmEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmpmEndFacts4
theorem bittt_node_rmmppppmmmmpppmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts4 bittt_node_rmmppppmmmmpppmpmEndSignData5 = some bittt_node_rmmppppmmmmpppmpmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts0 bittt_node_rmmppppmmmmpppmpmEnd.signs = some bittt_node_rmmppppmmmmpppmpmEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmpmEndSignData1 ++ (bittt_node_rmmppppmmmmpppmpmEndSignData2 ++ (bittt_node_rmmppppmmmmpppmpmEndSignData3 ++ (bittt_node_rmmppppmmmmpppmpmEndSignData4 ++ (bittt_node_rmmppppmmmmpppmpmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts0 steps = some bittt_node_rmmppppmmmmpppmpmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmpmEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmpmEndSigns4_checked (bittt_node_rmmppppmmmmpppmpmEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmpmEnd.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndSeeds_checked : bittt_node_rmmppppmmmmpppmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpmEndSeeds0_checked, bittt_node_rmmppppmmmmpppmpmEndSeeds1_checked, bittt_node_rmmppppmmmmpppmpmEndSeeds2_checked, bittt_node_rmmppppmmmmpppmpmEndSeeds3_checked, bittt_node_rmmppppmmmmpppmpmEndSeeds4_checked, bittt_node_rmmppppmmmmpppmpmEndSeeds5_checked]

def bittt_node_rmmppppmmmmpppmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (7158263) 15625000))⟩,
    ⟨34, true, ((mkRat (18878878037) 20000000000))⟩,
    ⟨37, true, ((mkRat (317083) 500000))⟩,
    ⟨38, true, ((mkRat (40691008971) 50000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (1419349101) 7812500000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨157, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (164320231787) 1000000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (279) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨17, false, ((mkRat (27239) 31250))⟩,
    ⟨34, false, ((mkRat (15381533647) 15625000000))⟩,
    ⟨35, false, ((mkRat (59573666913) 125000000000))⟩,
    ⟨38, false, ((mkRat (7264614389) 7812500000))⟩,
    ⟨48, false, ((mkRat (4151048427) 6250000000))⟩,
    ⟨78, false, ((mkRat (3685482889) 7812500000))⟩,
    ⟨127, false, ((mkRat (864308057) 1000000000))⟩,
    ⟨134, false, ((mkRat (25219839969) 50000000000))⟩,
    ⟨137, false, ((mkRat (752087) 1000000))⟩,
    ⟨138, false, ((mkRat (97253717727) 125000000000))⟩,
    ⟨168, false, ((mkRat (52516546863) 100000000000))⟩,
    ⟨348, false, ((mkRat (73335794051) 125000000000))⟩,
    ⟨358, false, ((mkRat (371632147799) 500000000000))⟩,
    ⟨48, true, ((mkRat (4379) 12500))⟩,
    ⟨379, false, ((mkRat (380087) 1000000))⟩,
    ⟨35, true, ((mkRat (24613) 100000))⟩,
    ⟨135, true, ((mkRat (3333) 25000))⟩,
    ⟨36, true, ((mkRat (302001) 1000000))⟩,
    ⟨345, true, ((mkRat (403807) 1000000))⟩,
    ⟨357, true, ((mkRat (1556) 3125))⟩,
    ⟨368, true, ((mkRat (897) 5000))⟩,
    ⟨356, true, ((mkRat (3553) 31250))⟩,
    ⟨458, true, ((mkRat (107111) 500000))⟩,
    ⟨157, true, ((mkRat (291639) 1000000))⟩,
    ⟨678, true, ((mkRat (102251) 1000000))⟩,
    ⟨46, true, ((mkRat (107591) 250000))⟩,
    ⟨159, true, ((mkRat (2596) 15625))⟩,
    ⟨69, true, ((mkRat (1043) 5000))⟩,
    ⟨379, true, ((mkRat (208989) 1000000))⟩,
    ⟨79, true, ((mkRat (79387) 500000))⟩,
    ⟨19, true, ((mkRat (22009) 62500))⟩,
    ⟨39, true, ((mkRat (603601) 1000000))⟩,
    ⟨389, false, ((mkRat (23327) 100000))⟩,
    ⟨48, true, ((mkRat (200111) 500000))⟩,
    ⟨489, true, ((mkRat (62889) 500000))⟩,
    ⟨689, false, ((mkRat (46149) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmpmEndRecords_eq : bittt_node_rmmppppmmmmpppmpmEndRecords = bittt_node_rmmppppmmmmpppmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmpmEndArea0_checked :
    bittt_node_rmmppppmmmmpppmpmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 bittt_node_rmmppppmmmmpppmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndArea1_checked :
    bittt_node_rmmppppmmmmpppmpmEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 bittt_node_rmmppppmmmmpppmpmEndRecords (12,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmpmEndArea_checked :
    bittt_node_rmmppppmmmmpppmpmEnd.area.check .bittt bittt_node_rmmppppmmmmpppmpmEndInput bittt_node_rmmppppmmmmpppmpmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmpmEndRecords [(0, 12), (12, 11)] bittt_node_rmmppppmmmmpppmpmEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmpmEndArea0_checked, bittt_node_rmmppppmmmmpppmpmEndArea1_checked]

theorem bittt_node_rmmppppmmmmpppmpmEnd_checked : bittt_node_rmmppppmmmmpppmpmEnd.check .bittt bittt_node_rmmppppmmmmpppmpmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmpmEndSigns_checked bittt_node_rmmppppmmmmpppmpmEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmpmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmpm : Branch :=
  .refine bittt_node_rmmppppmmmmpppmpmStage0 (.area bittt_node_rmmppppmmmmpppmpmEnd)

theorem bittt_node_rmmppppmmmmpppmpm_checked : bittt_node_rmmppppmmmmpppmpm.check .bittt [((mkRat (222427) 500000), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (300781) 500000)), ((mkRat (93047) 250000), (mkRat (831447) 1000000)), ((mkRat (254587) 1000000), (mkRat (81589) 125000)), ((mkRat (741993) 1000000), 1), ((mkRat (92149) 200000), (mkRat (880161) 1000000)), ((mkRat (113213) 250000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (92191) 250000), (mkRat (845607) 1000000)), ((mkRat (482273) 1000000), (mkRat (108707) 125000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmpmStage0.check .bittt bittt_node_rmmppppmmmmpppmpmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) && (bittt_node_rmmppppmmmmpppmpmEnd.check .bittt bittt_node_rmmppppmmmmpppmpmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmpmStage0_checked, bittt_node_rmmppppmmmmpppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
