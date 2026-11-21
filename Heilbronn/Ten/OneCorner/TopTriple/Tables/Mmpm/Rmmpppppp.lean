module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppppp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmppppppStage0 : Stage :=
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
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨2, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨2, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 7, 4, 1), [6, 9], 8, ((0, 7, 8), false), ((mkRat (199237138081) 200000000000))⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (420667) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (1974190231) 20000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420667) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (178707354029) 1000000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (774244937) 5000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (13495490811) 62500000000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (170593) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (152787014439) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (170593) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (11222484869) 20000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (36696910669) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890973) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13249023793) 25000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (528386536359) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (890973) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793832886729) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (555335452143) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (555335452143) 1000000000000)))], #[⟨.relation (.fan (0, 1, 8) 6), [22, 2, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (284709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [44, 34, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (53119) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [7, 11, 8, 9, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (144641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 55, 22, 0, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (61891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 23, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (69053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [30, 0, 17, 6, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (25167) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [28, 32, 29, 31, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (32949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [28, 1, 20, 5, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (365267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 57, 27, 5, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (70159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 61, 34, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (138293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 14, 35, 13, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (97693) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 60, 64, 9, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (86549) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [17, 12, 22, 6, 19, 9, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (113269) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [4, 17, 27, 0, 66, 15, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (162053) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 64, 13, 63, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (58977) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [0, 33, 62, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (161909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [62, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [20, 44, 37], ⟨areaIndex (0, 1, 7), false, ((mkRat (812761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 58, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (154891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 68, 66], ⟨areaIndex (0, 2, 4), true, ((mkRat (428151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 5, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 5, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [64, 5, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (117433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (151977) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [67, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (299269) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 65], ⟨areaIndex (4, 7, 8), true, ((mkRat (283693) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [74], ⟨areaIndex (0, 1, 3), true, ((mkRat (428151) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [71], ⟨areaIndex (0, 2, 4), false, ((mkRat (405709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [39, 22, 10, 58, 75, 20, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (336117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, false⟩, [39, 22, 10, 58, 78, 24, 65], ⟨areaIndex (6, 7, 9), true, ((mkRat (119441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [82, 27, 66, 68, 5, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (6203) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [41, 85, 66, 60, 14, 32, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (12219) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [44, 83, 9, 66, 76, 28], ⟨areaIndex (3, 6, 7), true, ((mkRat (347567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [44, 34, 78, 77, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (126559) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 78, 77, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (6199) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [44, 34, 78, 77, 12, 80], ⟨areaIndex (7, 8, 9), true, ((mkRat (13131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [45, 84, 11, 9, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (123827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 91, 16, 79, 26, 61], ⟨areaIndex (3, 6, 8), true, ((mkRat (16477) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 87, 59, 17, 81, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (15279) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 70, 79, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (99897) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [49, 92, 22, 17, 81, 73], ⟨areaIndex (0, 1, 6), true, ((mkRat (25899) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [49, 92, 22, 17, 20, 28, 80], ⟨areaIndex (4, 6, 7), true, ((mkRat (352649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [49, 92, 22, 17, 24, 89, 90], ⟨areaIndex (6, 7, 9), true, ((mkRat (26637) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [53, 90, 32, 31, 28, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (139381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 7, true⟩, [94, 90, 35, 34, 44, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (549541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [94, 90, 35, 34, 28, 98], ⟨areaIndex (3, 4, 9), true, ((mkRat (4849) 31250))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [80, 50], ⟨areaIndex (1, 7, 8), true, ((mkRat (10471) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 95, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (63099) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 97], ⟨areaIndex (0, 7, 9), true, ((mkRat (63837) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [10, 11, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (30819) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [85, 17, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (185951) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [92, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (39727) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 100, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (109133) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [34, 35, 90], ⟨areaIndex (4, 7, 8), true, ((mkRat (36381) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 102, 22, 81, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (65249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 101, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (75593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 81, 106, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (309343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [100, 111, 32, 5, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (159679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [100, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (5129) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [100, 20, 34, 105, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (12263) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [25, 96, 27, 28, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (9869) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 112, 34, 94], ⟨areaIndex (3, 4, 9), true, ((mkRat (39737) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 96, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (361147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [28, 103, 34, 76, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (321653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 104, 35, 103, 88], ⟨areaIndex (7, 8, 9), true, ((mkRat (57627) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 93, 116, 9, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (46759) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [17, 12, 22, 76, 106, 9, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (131903) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [74, 17, 27, 81, 120, 15, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (16753) 100000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [81, 108, 105, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (169867) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 119, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (31193) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [105, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (804783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 109, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (158249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 82, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (116353) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 122, 120], ⟨areaIndex (0, 2, 4), true, ((mkRat (223783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [34, 44, 103], ⟨areaIndex (0, 4, 9), false, ((mkRat (98201) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [115, 17, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (374731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [121, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (317903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 114, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (35513) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 119], ⟨areaIndex (4, 7, 8), true, ((mkRat (150627) 500000))⟩⟩,
    ⟨.relation (.contact 0), [128], ⟨areaIndex (0, 1, 3), true, ((mkRat (223783) 500000))⟩⟩,
    ⟨.relation (.contact 0), [125], ⟨areaIndex (0, 2, 4), false, ((mkRat (804783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [135, 27, 120, 122, 5, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (163993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [41, 136, 120, 93, 124, 32, 35], ⟨areaIndex (6, 8, 9), true, ((mkRat (64667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [44, 34, 103, 113, 12, 133], ⟨areaIndex (7, 8, 9), true, ((mkRat (58019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [99, 97, 11, 9, 1, 132, 114], ⟨areaIndex (1, 4, 6), true, ((mkRat (31551) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 139, 16, 131, 26, 112], ⟨areaIndex (3, 6, 8), true, ((mkRat (8699) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 117, 110, 17, 134, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (258859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 123, 131, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (482883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [49, 140, 22, 17, 134, 126], ⟨areaIndex (0, 1, 6), true, ((mkRat (134081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [49, 140, 22, 17, 132, 28, 133], ⟨areaIndex (4, 6, 7), true, ((mkRat (89761) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [49, 140, 22, 17, 24, 118, 138], ⟨areaIndex (6, 7, 9), true, ((mkRat (137167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 133, 31, 112, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (524417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [52, 34, 118, 116, 76, 44], ⟨areaIndex (0, 7, 9), false, ((mkRat (264807) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 118, 116, 130, 132], ⟨areaIndex (1, 4, 9), true, ((mkRat (50393) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [142, 138, 35, 34, 28, 112], ⟨areaIndex (3, 4, 9), true, ((mkRat (41103) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [133, 50], ⟨areaIndex (1, 7, 8), true, ((mkRat (177907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 143, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (320081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 145], ⟨areaIndex (0, 7, 9), true, ((mkRat (323167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [10, 11, 137], ⟨areaIndex (0, 8, 9), true, ((mkRat (157667) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [136, 17, 139], ⟨areaIndex (1, 3, 4), true, ((mkRat (383197) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [140, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (5081) 15625))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 148, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (143393) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 149, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (536421) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [34, 35, 138], ⟨areaIndex (4, 7, 8), true, ((mkRat (151019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 151, 22, 134, 146], ⟨areaIndex (0, 1, 6), true, ((mkRat (68067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 150, 146], ⟨areaIndex (1, 6, 7), true, ((mkRat (154623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 134, 155, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (63501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [149, 161, 32, 5, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (41149) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [149, 156, 34, 154, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (104289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [127, 144, 27, 28, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (33243) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 162, 34, 142], ⟨areaIndex (3, 4, 9), true, ((mkRat (165359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 144, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (229) 625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [28, 152, 34, 76, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (324713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 153, 35, 152, 129], ⟨areaIndex (7, 8, 9), true, ((mkRat (15117) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 141, 165, 9, 157], ⟨areaIndex (0, 4, 6), true, ((mkRat (96933) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [128, 17, 27, 134, 169, 15, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (174733) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [134, 158, 154, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (181627) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 168, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (159369) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [154, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (49593) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 159, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (161067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 135, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (239341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 170, 169], ⟨areaIndex (0, 2, 4), true, ((mkRat (461599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [34, 44, 152], ⟨areaIndex (0, 4, 9), false, ((mkRat (487023) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [164, 17, 139], ⟨areaIndex (1, 3, 4), true, ((mkRat (385419) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 163, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (290289) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 168], ⟨areaIndex (4, 7, 8), true, ((mkRat (38367) 125000))⟩⟩,
    ⟨.relation (.contact 0), [176], ⟨areaIndex (0, 1, 3), true, ((mkRat (461599) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [173], ⟨areaIndex (0, 2, 4), false, ((mkRat (49593) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [182, 27, 169, 170, 5, 175], ⟨areaIndex (3, 4, 6), true, ((mkRat (169951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [147, 145, 11, 9, 1, 179, 163], ⟨areaIndex (1, 4, 6), true, ((mkRat (64813) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 184, 16, 155, 26, 162], ⟨areaIndex (3, 6, 8), true, ((mkRat (35279) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 166, 160, 17, 181, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (267269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 171, 155, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (119099) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [146, 185, 22, 17, 181, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (138987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [146, 185, 22, 17, 179, 28, 180], ⟨areaIndex (4, 6, 7), true, ((mkRat (72967) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [146, 185, 22, 17, 24, 167, 168], ⟨areaIndex (6, 7, 9), true, ((mkRat (69523) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 180, 31, 162, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (12951) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [52, 34, 167, 165, 76, 44], ⟨areaIndex (0, 7, 9), false, ((mkRat (6529) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 167, 165, 178, 179], ⟨areaIndex (1, 4, 9), true, ((mkRat (105621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [187, 168, 35, 34, 28, 162], ⟨areaIndex (3, 4, 9), true, ((mkRat (167611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 188, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (324987) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 190], ⟨areaIndex (0, 7, 9), true, ((mkRat (162523) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [183, 17, 184], ⟨areaIndex (1, 3, 4), true, ((mkRat (392577) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [185, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (81779) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 193, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (291621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 194, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (266611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 195, 22, 181, 191], ⟨areaIndex (0, 1, 6), true, ((mkRat (14121) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 171, 191], ⟨areaIndex (1, 6, 7), true, ((mkRat (31439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 181, 198, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (320579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [194, 203, 32, 5, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (41597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [194, 199, 34, 197, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (26891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [175, 189, 27, 28, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (34089) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 204, 34, 187], ⟨areaIndex (3, 4, 9), true, ((mkRat (167961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 189, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (371157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [28, 196, 34, 76, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (326157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 172, 35, 196, 177], ⟨areaIndex (7, 8, 9), true, ((mkRat (61467) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 186, 207, 9, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (3939) 20000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [176, 17, 27, 181, 211, 15, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (22437) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [181, 180, 197, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (189087) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 210, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (80283) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [197, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (196027) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 201, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (32721) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 182, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (62659) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 212, 211], ⟨areaIndex (0, 2, 4), true, ((mkRat (234723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [34, 44, 196], ⟨areaIndex (0, 4, 9), false, ((mkRat (60643) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [206, 17, 184], ⟨areaIndex (1, 3, 4), true, ((mkRat (393071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 205, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (73391) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 210], ⟨areaIndex (4, 7, 8), true, ((mkRat (154467) 500000))⟩⟩,
    ⟨.relation (.contact 0), [218], ⟨areaIndex (0, 1, 3), true, ((mkRat (234723) 500000))⟩⟩,
    ⟨.relation (.contact 0), [215], ⟨areaIndex (0, 2, 4), false, ((mkRat (196027) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [224, 27, 211, 212, 5, 217], ⟨areaIndex (3, 4, 6), true, ((mkRat (175763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [192, 190, 11, 9, 1, 221, 205], ⟨areaIndex (1, 4, 6), true, ((mkRat (131303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 226, 16, 198, 26, 204], ⟨areaIndex (3, 6, 8), true, ((mkRat (70853) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 208, 202, 17, 223, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (136501) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 213, 198, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (18987) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [191, 227, 22, 17, 223, 216], ⟨areaIndex (0, 1, 6), true, ((mkRat (143017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [191, 227, 22, 17, 221, 28, 222], ⟨areaIndex (4, 6, 7), true, ((mkRat (36821) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [191, 227, 22, 17, 24, 209, 210], ⟨areaIndex (6, 7, 9), true, ((mkRat (14023) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 222, 31, 204, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (257899) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 209, 207, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (170877) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [52, 34, 209, 207, 76, 44], ⟨areaIndex (0, 7, 9), false, ((mkRat (1623) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 209, 207, 220, 221], ⟨areaIndex (1, 4, 9), true, ((mkRat (54081) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [229, 210, 35, 34, 28, 204], ⟨areaIndex (3, 4, 9), true, ((mkRat (16857) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 230, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (329017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 232], ⟨areaIndex (0, 7, 9), true, ((mkRat (32623) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [225, 17, 226], ⟨areaIndex (1, 3, 4), true, ((mkRat (200033) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [227, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (163853) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 236, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (147081) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 237, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (532263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 238, 22, 223, 233], ⟨areaIndex (0, 1, 6), true, ((mkRat (28793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 213, 233], ⟨areaIndex (1, 6, 7), true, ((mkRat (159223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [217, 223, 240, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (156729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 223, 241, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (321889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [237, 247, 32, 5, 234], ⟨areaIndex (3, 4, 8), true, ((mkRat (83519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [237, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (16811) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [237, 242, 34, 240, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (54667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [217, 231, 27, 28, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (176019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 248, 34, 229], ⟨areaIndex (3, 4, 9), true, ((mkRat (168697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 231, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (37393) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [28, 239, 34, 76, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (327067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 214, 35, 239, 219], ⟨areaIndex (7, 8, 9), true, ((mkRat (1939) 15625))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 228, 252, 9, 243], ⟨areaIndex (0, 4, 6), true, ((mkRat (39687) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [218, 17, 27, 223, 256, 246, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (91339) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 226, 217, 244, 218, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (46529) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [223, 222, 240, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (193179) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 255, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (80631) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [240, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (776619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 244, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (65993) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 224, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (16251) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 257, 256], ⟨areaIndex (0, 2, 4), true, ((mkRat (474113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [34, 44, 239], ⟨areaIndex (0, 4, 9), false, ((mkRat (12099) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [251, 17, 226], ⟨areaIndex (1, 3, 4), true, ((mkRat (200161) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 250, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (147667) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 255], ⟨areaIndex (4, 7, 8), true, ((mkRat (19381) 62500))⟩⟩,
    ⟨.relation (.contact 0), [264], ⟨areaIndex (0, 1, 3), true, ((mkRat (474113) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [261], ⟨areaIndex (0, 2, 4), false, ((mkRat (776619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [270, 27, 256, 257, 5, 263], ⟨areaIndex (3, 4, 6), true, ((mkRat (90167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [44, 34, 239, 249, 264, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (85719) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [235, 232, 11, 9, 1, 267, 250], ⟨areaIndex (1, 4, 6), true, ((mkRat (33039) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 273, 258, 241, 26, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (141909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 253, 245, 17, 269, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (138211) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 259, 241, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (474149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [233, 274, 22, 17, 269, 262], ⟨areaIndex (0, 1, 6), true, ((mkRat (144977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [233, 274, 22, 17, 267, 28, 268], ⟨areaIndex (4, 6, 7), true, ((mkRat (92469) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [233, 274, 22, 17, 24, 254, 255], ⟨areaIndex (6, 7, 9), true, ((mkRat (140809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 268, 31, 248, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (514493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 254, 252, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (427153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 254, 252, 266, 267], ⟨areaIndex (1, 4, 9), true, ((mkRat (5483) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [276, 255, 35, 34, 28, 248], ⟨areaIndex (3, 4, 9), true, ((mkRat (42221) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 277, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (330977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 279], ⟨areaIndex (0, 7, 9), true, ((mkRat (326809) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [271, 17, 273], ⟨areaIndex (1, 3, 4), true, ((mkRat (40549) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [274, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (327909) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 282, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (14783) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 283, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (531949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 284, 22, 269, 280], ⟨areaIndex (0, 1, 6), true, ((mkRat (18191) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 259, 280], ⟨areaIndex (1, 6, 7), true, ((mkRat (80183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [263, 269, 286, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (40731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 269, 287, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (64509) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [283, 293, 32, 5, 281], ⟨areaIndex (3, 4, 8), true, ((mkRat (83651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [283, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (26927) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [283, 288, 34, 286, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (27601) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [263, 278, 27, 28, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (90191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 294, 34, 276], ⟨areaIndex (3, 4, 9), true, ((mkRat (21117) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 278, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (187649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 260, 35, 285, 265], ⟨areaIndex (7, 8, 9), true, ((mkRat (62389) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 275, 298, 9, 289], ⟨areaIndex (0, 4, 6), true, ((mkRat (24899) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [264, 17, 27, 269, 301, 292, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (23263) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 287, 36, 269, 12, 17, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (46711) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 273, 263, 290, 264, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (23839) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 298, 285, 297, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (70439) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [269, 268, 286, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (97853) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 300, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (323341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [286, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (154239) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 290, 303], ⟨areaIndex (0, 1, 8), true, ((mkRat (6639) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 270, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (53501) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 302, 301], ⟨areaIndex (0, 2, 4), true, ((mkRat (59787) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [298, 5, 265], ⟨areaIndex (0, 3, 9), true, ((mkRat (6361) 10000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 305], ⟨areaIndex (0, 7, 9), true, ((mkRat (163439) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [297, 17, 273], ⟨areaIndex (1, 3, 4), true, ((mkRat (202769) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 296, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (74101) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 300], ⟨areaIndex (4, 7, 8), true, ((mkRat (155389) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [310, 272], ⟨areaIndex (2, 3, 9), true, ((mkRat (155431) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [311], ⟨areaIndex (0, 1, 3), true, ((mkRat (59787) 125000))⟩⟩,
    ⟨.relation (.contact 0), [308], ⟨areaIndex (0, 2, 4), false, ((mkRat (154239) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [319, 27, 301, 302, 5, 310], ⟨areaIndex (3, 4, 6), true, ((mkRat (11487) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [319, 27, 301, 302, 312, 317, 298], ⟨areaIndex (3, 6, 9), true, ((mkRat (108327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [281, 321, 11, 275, 1, 314, 296], ⟨areaIndex (1, 4, 6), true, ((mkRat (66327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [44, 34, 313, 295, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (30207) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [44, 34, 313, 295, 311, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (17101) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 313, 295, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (65513) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 322, 304, 287, 26, 294], ⟨areaIndex (3, 6, 8), true, ((mkRat (71137) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 299, 291, 17, 318, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (4358) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 306, 287, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (29623) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [280, 326, 22, 17, 318, 309], ⟨areaIndex (0, 1, 6), true, ((mkRat (7323) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [280, 326, 22, 17, 315, 28, 316], ⟨areaIndex (4, 6, 7), true, ((mkRat (370871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [280, 326, 22, 17, 24, 325, 300], ⟨areaIndex (6, 7, 9), true, ((mkRat (17643) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 316, 31, 294, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (8027) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 325, 298, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (21357) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 325, 298, 314, 315], ⟨areaIndex (1, 4, 9), true, ((mkRat (110587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [328, 300, 35, 34, 28, 294], ⟨areaIndex (3, 4, 9), true, ((mkRat (169001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 329, 303], ⟨areaIndex (0, 1, 8), true, ((mkRat (166441) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 11, 331], ⟨areaIndex (0, 7, 9), true, ((mkRat (40893) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [320, 17, 322], ⟨areaIndex (1, 3, 4), true, ((mkRat (204723) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [326, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (164137) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 334, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (296587) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 335, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (66479) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 336, 22, 318, 332], ⟨areaIndex (0, 1, 6), true, ((mkRat (146847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 306, 332], ⟨areaIndex (1, 6, 7), true, ((mkRat (161063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [310, 318, 338, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (84011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 318, 339, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (161643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [335, 345, 32, 5, 333], ⟨areaIndex (3, 4, 8), true, ((mkRat (83749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [335, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (269379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [335, 340, 34, 338, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (27777) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 346, 34, 328], ⟨areaIndex (3, 4, 9), true, ((mkRat (169039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 330, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (94029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 307, 35, 337, 323], ⟨areaIndex (7, 8, 9), true, ((mkRat (125167) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 327, 349, 9, 341], ⟨areaIndex (0, 4, 6), true, ((mkRat (199689) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [311, 17, 27, 318, 352, 344, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (188999) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 339, 36, 318, 12, 17, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (93897) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 322, 310, 342, 311, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (12157) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 349, 337, 320, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (142077) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [318, 316, 338, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (197721) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 351, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (323807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [338, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (767239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 342, 354], ⟨areaIndex (0, 1, 8), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 319, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (272929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 353, 352], ⟨areaIndex (0, 2, 4), true, ((mkRat (60211) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [349, 5, 323], ⟨areaIndex (0, 3, 9), true, ((mkRat (636851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 356], ⟨areaIndex (0, 7, 9), true, ((mkRat (328077) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 348, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (74277) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 351], ⟨areaIndex (4, 7, 8), true, ((mkRat (311167) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [361, 324], ⟨areaIndex (2, 3, 9), true, ((mkRat (39717) 250000))⟩⟩,
    ⟨.relation (.contact 0), [362], ⟨areaIndex (0, 1, 3), true, ((mkRat (60211) 125000))⟩⟩,
    ⟨.relation (.contact 0), [359], ⟨areaIndex (0, 2, 4), false, ((mkRat (767239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [369, 27, 352, 353, 5, 361], ⟨areaIndex (3, 4, 6), true, ((mkRat (46581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [369, 27, 352, 353, 363, 367, 349], ⟨areaIndex (3, 6, 9), true, ((mkRat (219311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [333, 371, 11, 327, 1, 338, 348], ⟨areaIndex (1, 4, 6), true, ((mkRat (133361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [44, 34, 364, 347, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (482113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [44, 34, 364, 347, 362, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (425993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 364, 347, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (164243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 372, 355, 339, 26, 346], ⟨areaIndex (3, 6, 8), true, ((mkRat (28521) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 350, 343, 17, 368, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (280783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 357, 339, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (473643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [332, 376, 22, 17, 368, 360], ⟨areaIndex (0, 1, 6), true, ((mkRat (147617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [332, 376, 22, 17, 365, 28, 366], ⟨areaIndex (4, 6, 7), true, ((mkRat (185751) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 366, 31, 346, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (513291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 375, 349, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (854269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 375, 349, 338, 365], ⟨areaIndex (1, 4, 9), true, ((mkRat (55617) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [378, 351, 35, 34, 28, 346], ⟨areaIndex (3, 4, 9), true, ((mkRat (33831) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 379, 354], ⟨areaIndex (0, 1, 8), true, ((mkRat (167257) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [370, 17, 372], ⟨areaIndex (1, 3, 4), true, ((mkRat (82537) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [376, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (65721) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 383, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (148617) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 384, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (265839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 385, 22, 368, 381], ⟨areaIndex (0, 1, 6), true, ((mkRat (73941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 357, 381], ⟨areaIndex (1, 6, 7), true, ((mkRat (32313) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [361, 368, 386, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (171889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 368, 387, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (80979) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [384, 393, 32, 5, 382], ⟨areaIndex (3, 4, 8), true, ((mkRat (167683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [384, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (269523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [384, 388, 34, 386, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (111683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 394, 34, 378], ⟨areaIndex (3, 4, 9), true, ((mkRat (169191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 380, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (188317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 358, 35, 364, 373], ⟨areaIndex (7, 8, 9), true, ((mkRat (31437) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 377, 397, 9, 389], ⟨areaIndex (0, 4, 6), true, ((mkRat (200101) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [362, 17, 27, 368, 400, 392, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (191273) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 387, 36, 368, 12, 17, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (18857) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 372, 361, 390, 362, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (49367) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 397, 364, 370, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (71553) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [368, 366, 386, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (99641) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 399, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (40563) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [386, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (191) 250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 390, 402], ⟨areaIndex (0, 1, 8), true, ((mkRat (335167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 369, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (55377) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 401, 400], ⟨areaIndex (0, 2, 4), true, ((mkRat (242187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [397, 5, 373], ⟨areaIndex (0, 3, 9), true, ((mkRat (319101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 404], ⟨areaIndex (0, 7, 9), true, ((mkRat (164553) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 396, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (297683) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 399], ⟨areaIndex (4, 7, 8), true, ((mkRat (77937) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [409, 374], ⟨areaIndex (2, 3, 9), true, ((mkRat (32317) 200000))⟩⟩,
    ⟨.relation (.contact 0), [410], ⟨areaIndex (0, 1, 3), true, ((mkRat (242187) 500000))⟩⟩,
    ⟨.relation (.contact 0), [407], ⟨areaIndex (0, 2, 4), false, ((mkRat (191) 250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [417, 27, 400, 401, 5, 409], ⟨areaIndex (3, 4, 6), true, ((mkRat (188297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [417, 27, 400, 401, 411, 415, 397], ⟨areaIndex (3, 6, 9), true, ((mkRat (110753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [382, 419, 11, 377, 1, 386, 396], ⟨areaIndex (1, 4, 6), true, ((mkRat (133943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [44, 34, 412, 395, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (120271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [44, 34, 412, 395, 410, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (212351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 412, 395, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (82319) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 420, 403, 387, 26, 394], ⟨areaIndex (3, 6, 8), true, ((mkRat (35719) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 398, 391, 17, 416, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (141099) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 405, 387, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (118337) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [381, 424, 22, 17, 416, 408], ⟨areaIndex (0, 1, 6), true, ((mkRat (148487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [381, 424, 22, 17, 413, 28, 414], ⟨areaIndex (4, 6, 7), true, ((mkRat (372037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 414, 31, 394, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (512639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 423, 397, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (854253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 423, 397, 386, 413], ⟨areaIndex (1, 4, 9), true, ((mkRat (111793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [426, 399, 35, 34, 28, 394], ⟨areaIndex (3, 4, 9), true, ((mkRat (169297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 427, 402], ⟨areaIndex (0, 1, 8), true, ((mkRat (83943) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [418, 17, 420], ⟨areaIndex (1, 3, 4), true, ((mkRat (10381) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [424, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (82219) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 431, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (297793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 432, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (33221) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 433, 22, 416, 429], ⟨areaIndex (0, 1, 6), true, ((mkRat (74393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [18, 22, 17, 405, 429], ⟨areaIndex (1, 6, 7), true, ((mkRat (81027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [409, 416, 434, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (174811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 416, 435, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (162211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [432, 441, 32, 5, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (1049) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [432, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (33707) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [432, 436, 34, 434, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (22431) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 442, 34, 426], ⟨areaIndex (3, 4, 9), true, ((mkRat (10583) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 428, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (188537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 406, 35, 412, 421], ⟨areaIndex (7, 8, 9), true, ((mkRat (126351) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 425, 445, 9, 437], ⟨areaIndex (0, 4, 6), true, ((mkRat (100213) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [410, 17, 27, 416, 448, 440, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (193033) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 435, 36, 416, 12, 17, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (47297) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 420, 409, 438, 410, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (99887) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 445, 412, 418, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (14397) 100000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [416, 414, 434, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (100327) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 447, 75, 32, 76, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (162613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [434, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (152289) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [22, 438, 450], ⟨areaIndex (0, 1, 8), true, ((mkRat (16819) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 417, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (70031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 449, 448], ⟨areaIndex (0, 2, 4), true, ((mkRat (486459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [445, 5, 421], ⟨areaIndex (0, 3, 9), true, ((mkRat (79921) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 452], ⟨areaIndex (0, 7, 9), true, ((mkRat (32997) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 444, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (59631) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 447], ⟨areaIndex (4, 7, 8), true, ((mkRat (312351) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [457, 422], ⟨areaIndex (2, 3, 9), true, ((mkRat (163829) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [458], ⟨areaIndex (0, 1, 3), true, ((mkRat (486459) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [455], ⟨areaIndex (0, 2, 4), false, ((mkRat (152289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [465, 27, 448, 449, 5, 457], ⟨areaIndex (3, 4, 6), true, ((mkRat (1899) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [465, 27, 448, 449, 459, 463, 445], ⟨areaIndex (3, 6, 9), true, ((mkRat (223303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [430, 467, 11, 425, 1, 434, 444], ⟨areaIndex (1, 4, 6), true, ((mkRat (134409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [44, 34, 460, 443, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (24011) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 4, false⟩, [44, 34, 460, 443, 458, 51], ⟨areaIndex (2, 4, 9), false, ((mkRat (84727) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 460, 443, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (16497) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 468, 451, 435, 26, 442], ⟨areaIndex (3, 6, 8), true, ((mkRat (35773) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 3, false⟩, [48, 446, 439, 17, 464, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (7083) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 453, 435, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (236553) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 1, true⟩, [429, 472, 22, 17, 464, 456], ⟨areaIndex (0, 1, 6), true, ((mkRat (74637) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [429, 472, 22, 17, 461, 28, 462], ⟨areaIndex (4, 6, 7), true, ((mkRat (186271) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [52, 462, 31, 442, 47, 48], ⟨areaIndex (1, 3, 8), false, ((mkRat (255981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [52, 34, 471, 445, 41, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (427119) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [52, 34, 471, 445, 434, 461], ⟨areaIndex (1, 4, 9), true, ((mkRat (28061) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [474, 447, 35, 34, 28, 442], ⟨areaIndex (3, 4, 9), true, ((mkRat (84707) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [22, 475, 450], ⟨areaIndex (0, 1, 8), true, ((mkRat (84217) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [466, 17, 468], ⟨areaIndex (1, 3, 4), true, ((mkRat (417309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [472, 17, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (82273) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [34, 479, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (74561) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [52, 480, 34], ⟨areaIndex (3, 7, 9), false, ((mkRat (531419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 75, 458, 76, 41], ⟨areaIndex (0, 2, 7), true, ((mkRat (108773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [17, 481, 22, 464, 477], ⟨areaIndex (0, 1, 6), true, ((mkRat (3739) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [457, 464, 482, 3, 41], ⟨areaIndex (1, 2, 3), true, ((mkRat (5537) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [31, 464, 483, 76, 48], ⟨areaIndex (0, 3, 8), true, ((mkRat (324819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [480, 489, 32, 5, 478], ⟨areaIndex (3, 4, 8), true, ((mkRat (83983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [480, 75, 34, 5, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (53953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [480, 484, 34, 482, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (56269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 35, 490, 34, 474], ⟨areaIndex (3, 4, 9), true, ((mkRat (169439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [28, 9, 476, 76, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (23593) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [34, 454, 35, 460, 469], ⟨areaIndex (7, 8, 9), true, ((mkRat (63443) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [28, 11, 34, 473, 493, 9, 485], ⟨areaIndex (0, 4, 6), true, ((mkRat (100343) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [458, 17, 27, 464, 496, 488, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (48609) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [3, 468, 457, 487, 458, 17, 41], ⟨areaIndex (1, 2, 6), true, ((mkRat (50417) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 493, 460, 466, 11, 28, 41], ⟨areaIndex (6, 7, 9), true, ((mkRat (3617) 25000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [464, 462, 482, 12, 1, 31, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (201803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [482, 41, 37], ⟨areaIndex (0, 1, 3), false, ((mkRat (47461) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [3, 465, 5], ⟨areaIndex (2, 3, 4), true, ((mkRat (282679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [27, 497, 496], ⟨areaIndex (0, 2, 4), true, ((mkRat (244061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [493, 5, 469], ⟨areaIndex (0, 3, 9), true, ((mkRat (640343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 499], ⟨areaIndex (0, 7, 9), true, ((mkRat (8267) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [34, 492, 24], ⟨areaIndex (1, 4, 7), true, ((mkRat (149269) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [34, 35, 495], ⟨areaIndex (4, 7, 8), true, ((mkRat (156443) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 8, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [502, 470], ⟨areaIndex (2, 3, 9), true, ((mkRat (82809) 500000))⟩⟩,
    ⟨.relation (.contact 0), [503], ⟨areaIndex (0, 1, 3), true, ((mkRat (244061) 500000))⟩⟩,
    ⟨.relation (.contact 0), [501], ⟨areaIndex (0, 2, 4), false, ((mkRat (47461) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [510, 27, 496, 497, 504, 508, 493], ⟨areaIndex (3, 6, 9), true, ((mkRat (44947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [478, 511, 11, 473, 1, 482, 492], ⟨areaIndex (1, 4, 6), true, ((mkRat (134787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [44, 34, 505, 491, 76, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (165243) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 8, false⟩, [46, 27, 512, 498, 483, 26, 490], ⟨areaIndex (3, 6, 8), true, ((mkRat (143269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [48, 31, 500, 483, 50, 52], ⟨areaIndex (4, 7, 8), false, ((mkRat (236457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [477, 514, 22, 17, 506, 28, 507], ⟨areaIndex (4, 6, 7), true, ((mkRat (372981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [515, 495, 35, 34, 28, 490], ⟨areaIndex (3, 4, 9), true, ((mkRat (42377) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 486 (0, 2, 7) true, [((mkRat (-108773) 250000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 503 (0, 2, 4) true, [((mkRat (-244061) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 510 (0, 2, 4) true, [((mkRat (47461) 62500), []), (-1, [1])]⟩,
    ⟨.endpoint 509 (0, 1, 3) false, [((mkRat (-244061) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 501 (0, 1, 3) false, [((mkRat (47461) 62500), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 482 (1, 3, 4) true, [((mkRat (582691) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 506 (1, 4, 7) false, [((mkRat (-149269) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 494 (3, 6, 7) false, [((mkRat (-23593) 62500), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 516 (4, 6, 7) true, [((mkRat (-372981) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 507 (4, 7, 8) false, [((mkRat (-156443) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 490 (3, 4, 8) false, [((mkRat (-583983) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 513 (3, 7, 9) true, [((mkRat (-165243) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 517 (3, 4, 9) false, [((mkRat (-292377) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 17 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 22 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 24 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 27 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 483 (1, 3, 8) true, [((mkRat (-82273) 250000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 505 (0, 7, 9) true, [((mkRat (-8267) 25000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 35 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (108773) 250000))⟩,
    ⟨1, 1, true, ((mkRat (244061) 500000))⟩,
    ⟨2, 1, false, ((mkRat (47461) 62500))⟩,
    ⟨3, 0, true, ((mkRat (244061) 500000))⟩,
    ⟨4, 0, false, ((mkRat (47461) 62500))⟩,
    ⟨5, 3, true, ((mkRat (30617) 250000))⟩,
    ⟨6, 2, false, ((mkRat (104573) 500000))⟩,
    ⟨6, 8, true, ((mkRat (901391) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (899881) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (717129) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (673771) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (1801) 3125))⟩,
    ⟨10, 7, false, ((mkRat (287483) 500000))⟩,
    ⟨11, 11, false, ((mkRat (80431) 125000))⟩,
    ⟨12, 10, true, ((mkRat (8277) 12500))⟩,
    ⟨12, 11, true, ((mkRat (406409) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (629073) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (894021) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (208549) 500000))⟩,
    ⟨15, 13, true, ((mkRat (678799) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (535589) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (249127) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (189041) 500000))⟩,
    ⟨19, 7, false, ((mkRat (561499) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (150573) 200000))⟩,
    ⟨21, 6, false, ((mkRat (92571) 200000))⟩,
    ⟨22, 11, true, ((mkRat (477687) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (313009) 500000))⟩,
    ⟨24, 1, false, ((mkRat (673771) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (138029) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (138029) 1000000))⟩,
    ⟨6, 2, false, ((mkRat (194869) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (194869) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (23579) 25000))⟩,
    ⟨6, 9, true, ((mkRat (23579) 25000))⟩,
    ⟨8, 0, false, ((mkRat (662759) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (223027) 250000))⟩,
    ⟨11, 11, false, ((mkRat (637011) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (17397) 25000))⟩,
    ⟨13, 12, false, ((mkRat (616593) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (223027) 250000))⟩,
    ⟨15, 12, true, ((mkRat (110643) 250000))⟩,
    ⟨27, 10, true, ((mkRat (174717) 250000))⟩,
    ⟨17, 6, true, ((mkRat (72953) 250000))⟩,
    ⟨18, 7, true, ((mkRat (419079) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (55009) 100000))⟩,
    ⟨20, 13, true, ((mkRat (782509) 1000000))⟩,
    ⟨21, 1, true, ((mkRat (521837) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (190037) 500000))⟩,
    ⟨22, 11, true, ((mkRat (504893) 1000000))⟩,
    ⟨23, 12, false, ((mkRat (595263) 1000000))⟩,
    ⟨24, 0, true, ((mkRat (521837) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (662759) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (70161) 500000))⟩,
    ⟨5, 3, true, ((mkRat (70161) 500000))⟩,
    ⟨6, 2, false, ((mkRat (192721) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (192721) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (947601) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (947601) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (330643) 500000))⟩,
    ⟨26, 10, false, ((mkRat (44591) 50000))⟩,
    ⟨11, 11, false, ((mkRat (636043) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (699661) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (44591) 50000))⟩,
    ⟨15, 12, true, ((mkRat (222839) 500000))⟩,
    ⟨28, 12, true, ((mkRat (225187) 500000))⟩,
    ⟨27, 10, true, ((mkRat (360273) 500000))⟩,
    ⟨17, 6, true, ((mkRat (157959) 500000))⟩,
    ⟨17, 7, false, ((mkRat (546119) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (586901) 1000000))⟩,
    ⟨18, 0, false, ((mkRat (322447) 500000))⟩,
    ⟨18, 7, true, ((mkRat (469833) 1000000))⟩,
    ⟨19, 0, true, ((mkRat (528119) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (268739) 500000))⟩,
    ⟨20, 13, true, ((mkRat (405021) 500000))⟩,
    ⟨21, 1, true, ((mkRat (600511) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (8723) 25000))⟩,
    ⟨22, 11, true, ((mkRat (102273) 200000))⟩,
    ⟨24, 0, true, ((mkRat (600511) 1000000))⟩,
    ⟨24, 1, false, ((mkRat (322447) 500000))⟩],
    [((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157959) 500000), (mkRat (8723) 25000)), ((mkRat (469833) 1000000), (mkRat (268739) 500000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (360273) 500000), (mkRat (44591) 50000)), ((mkRat (102273) 200000), (mkRat (636043) 1000000)), ((mkRat (225187) 500000), (mkRat (586901) 1000000)), ((mkRat (405021) 500000), (mkRat (44591) 50000))]⟩⟩

def mmpm_node_rmmppppppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10064719717) 25000000000)),
    .box (0, 3, 8) true ((mkRat (-16974627889) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-696933852379) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-106167351181) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-597967156997) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-13925077889) 50000000000)),
    .box (0, 7, 8) false ((mkRat (-23373555073) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-90347804621) 500000000000)),
    .box (0, 8, 9) true ((mkRat (-210378250189) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-187603039241) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-48702085123) 125000000000)),
    .box (1, 3, 8) true ((mkRat (-96141223229) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-184397481351) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-236457597) 2500000000)),
    .box (1, 7, 8) false ((mkRat (-10728115557) 50000000000)),
    .box (1, 8, 9) true ((mkRat (-61491495541) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-61375489229) 200000000000)),
    .box (2, 4, 9) false ((mkRat (-85879560633) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-401482219161) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-18505123587) 100000000000)),
    .box (2, 6, 9) false ((mkRat (-1923499099) 15625000000)),
    .box (2, 7, 9) true ((mkRat (-29405432739) 100000000000)),
    .box (2, 8, 9) true ((mkRat (-90936887829) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-55559506421) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-106218972899) 500000000000)),
    .box (4, 6, 8) true ((mkRat (-83219040599) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-11187366403) 125000000000)),
    .box (6, 7, 8) false ((mkRat (-1083359437) 15625000000)),
    .box (6, 7, 9) true ((mkRat (-23419223043) 500000000000)),
    .box (6, 8, 9) true ((mkRat (-77835271799) 1000000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (360613461121) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (600511) 1000000))),
    (.floor (0, 1, 8) false, ((mkRat (216347899503) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (135227270557) 500000000000))),
    (.floor (0, 3, 6) true, ((mkRat (10064719717) 25000000000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (151868937517) 500000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (6362860263) 50000000000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (322447) 500000))),
    (.cap (0, 3, 9) true .box, ((mkRat (207155654893) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (373359139597) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (22296887699) 50000000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [13, 10, 8], ⟨areaIndex (1, 2, 6), false, ((mkRat (76551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [4, 3, 1, 5, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (198799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [6, 16, 7, 0, 15], ⟨areaIndex (0, 1, 3), true, ((mkRat (306723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [15, 11, 7, 0, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (214651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [7, 2, 9, 17, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (113313) 250000))⟩⟩]⟩, .interval 19 14⟩

def mmpm_node_rmmppppppStage0Input : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmppppppStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmppppppStage0SignData1 : List SignStep := (mmpm_node_rmmppppppStage0.signs.drop 0).take 8
def mmpm_node_rmmppppppStage0Facts1 : List SFact := mmpm_node_rmmppppppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppStage0Facts0
theorem mmpm_node_rmmppppppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts0 mmpm_node_rmmppppppStage0SignData1 = some mmpm_node_rmmppppppStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmppppppStage0SignData2 : List SignStep := (mmpm_node_rmmppppppStage0.signs.drop 8).take 8
def mmpm_node_rmmppppppStage0Facts2 : List SFact := mmpm_node_rmmppppppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppStage0Facts1
theorem mmpm_node_rmmppppppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts1 mmpm_node_rmmppppppStage0SignData2 = some mmpm_node_rmmppppppStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmppppppStage0SignData3 : List SignStep := (mmpm_node_rmmppppppStage0.signs.drop 16).take 8
def mmpm_node_rmmppppppStage0Facts3 : List SFact := mmpm_node_rmmppppppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppStage0Facts2
theorem mmpm_node_rmmppppppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts2 mmpm_node_rmmppppppStage0SignData3 = some mmpm_node_rmmppppppStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmppppppStage0SignData4 : List SignStep := (mmpm_node_rmmppppppStage0.signs.drop 24).take 6
def mmpm_node_rmmppppppStage0Facts4 : List SFact := mmpm_node_rmmppppppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppStage0Facts3
theorem mmpm_node_rmmppppppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts3 mmpm_node_rmmppppppStage0SignData4 = some mmpm_node_rmmppppppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts0 mmpm_node_rmmppppppStage0.signs = some mmpm_node_rmmppppppStage0Facts4 := by
  let chunks := mmpm_node_rmmppppppStage0SignData1 ++ (mmpm_node_rmmppppppStage0SignData2 ++ (mmpm_node_rmmppppppStage0SignData3 ++ (mmpm_node_rmmppppppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmppppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts0 steps = some mmpm_node_rmmppppppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmppppppStage0Signs1_checked (replaySigns_compose mmpm_node_rmmppppppStage0Signs2_checked (replaySigns_compose mmpm_node_rmmppppppStage0Signs3_checked (mmpm_node_rmmppppppStage0Signs4_checked))))

theorem mmpm_node_rmmppppppStage0Seeds0_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds1_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds2_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds3_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds4_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds5_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds6_checked :
    (listSlice mmpm_node_rmmppppppStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Seeds_checked : mmpm_node_rmmppppppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppppStage0Seeds0_checked, mmpm_node_rmmppppppStage0Seeds1_checked, mmpm_node_rmmppppppStage0Seeds2_checked, mmpm_node_rmmppppppStage0Seeds3_checked, mmpm_node_rmmppppppStage0Seeds4_checked, mmpm_node_rmmppppppStage0Seeds5_checked, mmpm_node_rmmppppppStage0Seeds6_checked]

def mmpm_node_rmmppppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (420667) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (1974190231) 20000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420667) 1000000))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (178707354029) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (774244937) 5000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (13495490811) 62500000000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨17, false, ((mkRat (170593) 200000))⟩,
    ⟨18, false, ((mkRat (152787014439) 200000000000))⟩,
    ⟨24, false, ((mkRat (170593) 200000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨37, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨79, false, ((mkRat (11222484869) 20000000000))⟩,
    ⟨124, false, ((mkRat (36696910669) 62500000000))⟩,
    ⟨134, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨137, false, ((mkRat (890973) 1000000))⟩,
    ⟨138, false, ((mkRat (13249023793) 25000000000))⟩,
    ⟨147, false, ((mkRat (528386536359) 1000000000000))⟩,
    ⟨247, false, ((mkRat (890973) 1000000))⟩,
    ⟨347, false, ((mkRat (793832886729) 1000000000000))⟩,
    ⟨379, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨478, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨18, true, ((mkRat (284709) 1000000))⟩,
    ⟨49, false, ((mkRat (53119) 100000))⟩,
    ⟨46, true, ((mkRat (144641) 1000000))⟩,
    ⟨16, true, ((mkRat (61891) 500000))⟩,
    ⟨167, true, ((mkRat (69053) 500000))⟩,
    ⟨36, true, ((mkRat (25167) 125000))⟩,
    ⟨348, true, ((mkRat (32949) 250000))⟩,
    ⟨134, true, ((mkRat (365267) 1000000))⟩,
    ⟨346, true, ((mkRat (70159) 500000))⟩,
    ⟨349, true, ((mkRat (138293) 1000000))⟩,
    ⟨789, true, ((mkRat (97693) 1000000))⟩,
    ⟨46, true, ((mkRat (86549) 500000))⟩,
    ⟨368, true, ((mkRat (113269) 1000000))⟩,
    ⟨26, true, ((mkRat (162053) 1000000))⟩,
    ⟨679, true, ((mkRat (58977) 500000))⟩,
    ⟨178, true, ((mkRat (161909) 1000000))⟩,
    ⟨13, false, ((mkRat (405709) 500000))⟩,
    ⟨17, false, ((mkRat (812761) 1000000))⟩,
    ⟨18, true, ((mkRat (154891) 500000))⟩,
    ⟨24, true, ((mkRat (428151) 1000000))⟩,
    ⟨47, true, ((mkRat (148387) 200000))⟩,
    ⟨37, true, ((mkRat (148387) 200000))⟩,
    ⟨49, true, ((mkRat (117433) 500000))⟩,
    ⟨79, true, ((mkRat (151977) 500000))⟩,
    ⟨138, true, ((mkRat (299269) 1000000))⟩,
    ⟨478, true, ((mkRat (283693) 1000000))⟩,
    ⟨13, true, ((mkRat (428151) 1000000))⟩,
    ⟨24, false, ((mkRat (405709) 500000))⟩,
    ⟨467, true, ((mkRat (336117) 1000000))⟩,
    ⟨679, true, ((mkRat (119441) 1000000))⟩,
    ⟨346, true, ((mkRat (6203) 40000))⟩,
    ⟨689, true, ((mkRat (12219) 100000))⟩,
    ⟨367, true, ((mkRat (347567) 1000000))⟩,
    ⟨49, false, ((mkRat (126559) 250000))⟩,
    ⟨379, true, ((mkRat (6199) 20000))⟩,
    ⟨789, true, ((mkRat (13131) 125000))⟩,
    ⟨146, true, ((mkRat (123827) 1000000))⟩,
    ⟨368, true, ((mkRat (16477) 125000))⟩,
    ⟨36, true, ((mkRat (15279) 62500))⟩,
    ⟨478, false, ((mkRat (99897) 200000))⟩,
    ⟨16, true, ((mkRat (25899) 200000))⟩,
    ⟨467, true, ((mkRat (352649) 1000000))⟩,
    ⟨679, true, ((mkRat (26637) 200000))⟩,
    ⟨348, true, ((mkRat (139381) 1000000))⟩,
    ⟨79, false, ((mkRat (549541) 1000000))⟩,
    ⟨349, true, ((mkRat (4849) 31250))⟩,
    ⟨178, true, ((mkRat (10471) 62500))⟩,
    ⟨18, true, ((mkRat (63099) 200000))⟩,
    ⟨79, true, ((mkRat (63837) 200000))⟩,
    ⟨89, true, ((mkRat (30819) 100000))⟩,
    ⟨134, true, ((mkRat (185951) 500000))⟩,
    ⟨138, true, ((mkRat (39727) 125000))⟩,
    ⟨379, false, ((mkRat (109133) 200000))⟩,
    ⟨478, true, ((mkRat (36381) 125000))⟩,
    ⟨16, true, ((mkRat (65249) 500000))⟩,
    ⟨167, true, ((mkRat (75593) 500000))⟩,
    ⟨38, true, ((mkRat (309343) 1000000))⟩,
    ⟨348, true, ((mkRat (159679) 1000000))⟩,
    ⟨49, true, ((mkRat (5129) 20000))⟩,
    ⟨149, true, ((mkRat (12263) 125000))⟩,
    ⟨346, true, ((mkRat (9869) 62500))⟩,
    ⟨349, true, ((mkRat (39737) 250000))⟩,
    ⟨367, true, ((mkRat (361147) 1000000))⟩,
    ⟨379, true, ((mkRat (321653) 1000000))⟩,
    ⟨789, true, ((mkRat (57627) 500000))⟩,
    ⟨46, true, ((mkRat (46759) 250000))⟩,
    ⟨368, true, ((mkRat (131903) 1000000))⟩,
    ⟨26, true, ((mkRat (16753) 100000))⟩,
    ⟨178, true, ((mkRat (169867) 1000000))⟩,
    ⟨89, true, ((mkRat (31193) 100000))⟩,
    ⟨13, false, ((mkRat (804783) 1000000))⟩,
    ⟨18, true, ((mkRat (158249) 500000))⟩,
    ⟨234, true, ((mkRat (116353) 500000))⟩,
    ⟨24, true, ((mkRat (223783) 500000))⟩,
    ⟨49, false, ((mkRat (98201) 200000))⟩,
    ⟨134, true, ((mkRat (374731) 1000000))⟩,
    ⟨138, true, ((mkRat (317903) 1000000))⟩,
    ⟨147, true, ((mkRat (35513) 125000))⟩,
    ⟨478, true, ((mkRat (150627) 500000))⟩,
    ⟨13, true, ((mkRat (223783) 500000))⟩,
    ⟨24, false, ((mkRat (804783) 1000000))⟩,
    ⟨346, true, ((mkRat (163993) 1000000))⟩,
    ⟨689, true, ((mkRat (64667) 500000))⟩,
    ⟨789, true, ((mkRat (58019) 500000))⟩,
    ⟨146, true, ((mkRat (31551) 250000))⟩,
    ⟨368, true, ((mkRat (8699) 62500))⟩,
    ⟨36, true, ((mkRat (258859) 1000000))⟩,
    ⟨478, false, ((mkRat (482883) 1000000))⟩,
    ⟨16, true, ((mkRat (134081) 1000000))⟩,
    ⟨467, true, ((mkRat (89761) 250000))⟩,
    ⟨679, true, ((mkRat (137167) 1000000))⟩,
    ⟨138, false, ((mkRat (524417) 1000000))⟩,
    ⟨79, false, ((mkRat (264807) 500000))⟩,
    ⟨149, true, ((mkRat (50393) 500000))⟩,
    ⟨349, true, ((mkRat (41103) 250000))⟩,
    ⟨178, true, ((mkRat (177907) 1000000))⟩,
    ⟨18, true, ((mkRat (320081) 1000000))⟩,
    ⟨79, true, ((mkRat (323167) 1000000))⟩,
    ⟨89, true, ((mkRat (157667) 500000))⟩,
    ⟨134, true, ((mkRat (383197) 1000000))⟩,
    ⟨138, true, ((mkRat (5081) 15625))⟩,
    ⟨147, true, ((mkRat (143393) 500000))⟩,
    ⟨379, false, ((mkRat (536421) 1000000))⟩,
    ⟨478, true, ((mkRat (151019) 500000))⟩,
    ⟨16, true, ((mkRat (68067) 500000))⟩,
    ⟨167, true, ((mkRat (154623) 1000000))⟩,
    ⟨38, true, ((mkRat (63501) 200000))⟩,
    ⟨348, true, ((mkRat (41149) 250000))⟩,
    ⟨149, true, ((mkRat (104289) 1000000))⟩,
    ⟨346, true, ((mkRat (33243) 200000))⟩,
    ⟨349, true, ((mkRat (165359) 1000000))⟩,
    ⟨367, true, ((mkRat (229) 625))⟩,
    ⟨379, true, ((mkRat (324713) 1000000))⟩,
    ⟨789, true, ((mkRat (15117) 125000))⟩,
    ⟨46, true, ((mkRat (96933) 500000))⟩,
    ⟨26, true, ((mkRat (174733) 1000000))⟩,
    ⟨178, true, ((mkRat (181627) 1000000))⟩,
    ⟨89, true, ((mkRat (159369) 500000))⟩,
    ⟨13, false, ((mkRat (49593) 62500))⟩,
    ⟨18, true, ((mkRat (161067) 500000))⟩,
    ⟨234, true, ((mkRat (239341) 1000000))⟩,
    ⟨24, true, ((mkRat (461599) 1000000))⟩,
    ⟨49, false, ((mkRat (487023) 1000000))⟩,
    ⟨134, true, ((mkRat (385419) 1000000))⟩,
    ⟨147, true, ((mkRat (290289) 1000000))⟩,
    ⟨478, true, ((mkRat (38367) 125000))⟩,
    ⟨13, true, ((mkRat (461599) 1000000))⟩,
    ⟨24, false, ((mkRat (49593) 62500))⟩,
    ⟨346, true, ((mkRat (169951) 1000000))⟩,
    ⟨146, true, ((mkRat (64813) 500000))⟩,
    ⟨368, true, ((mkRat (35279) 250000))⟩,
    ⟨36, true, ((mkRat (267269) 1000000))⟩,
    ⟨478, false, ((mkRat (119099) 250000))⟩,
    ⟨16, true, ((mkRat (138987) 1000000))⟩,
    ⟨467, true, ((mkRat (72967) 200000))⟩,
    ⟨679, true, ((mkRat (69523) 500000))⟩,
    ⟨138, false, ((mkRat (12951) 25000))⟩,
    ⟨79, false, ((mkRat (6529) 12500))⟩,
    ⟨149, true, ((mkRat (105621) 1000000))⟩,
    ⟨349, true, ((mkRat (167611) 1000000))⟩,
    ⟨18, true, ((mkRat (324987) 1000000))⟩,
    ⟨79, true, ((mkRat (162523) 500000))⟩,
    ⟨134, true, ((mkRat (392577) 1000000))⟩,
    ⟨138, true, ((mkRat (81779) 250000))⟩,
    ⟨147, true, ((mkRat (291621) 1000000))⟩,
    ⟨379, false, ((mkRat (266611) 500000))⟩,
    ⟨16, true, ((mkRat (14121) 100000))⟩,
    ⟨167, true, ((mkRat (31439) 200000))⟩,
    ⟨38, true, ((mkRat (320579) 1000000))⟩,
    ⟨348, true, ((mkRat (41597) 250000))⟩,
    ⟨149, true, ((mkRat (26891) 250000))⟩,
    ⟨346, true, ((mkRat (34089) 200000))⟩,
    ⟨349, true, ((mkRat (167961) 1000000))⟩,
    ⟨367, true, ((mkRat (371157) 1000000))⟩,
    ⟨379, true, ((mkRat (326157) 1000000))⟩,
    ⟨789, true, ((mkRat (61467) 500000))⟩,
    ⟨46, true, ((mkRat (3939) 20000))⟩,
    ⟨26, true, ((mkRat (22437) 125000))⟩,
    ⟨178, true, ((mkRat (189087) 1000000))⟩,
    ⟨89, true, ((mkRat (80283) 250000))⟩,
    ⟨13, false, ((mkRat (196027) 250000))⟩,
    ⟨18, true, ((mkRat (32721) 100000))⟩,
    ⟨234, true, ((mkRat (62659) 250000))⟩,
    ⟨24, true, ((mkRat (234723) 500000))⟩,
    ⟨49, false, ((mkRat (60643) 125000))⟩,
    ⟨134, true, ((mkRat (393071) 1000000))⟩,
    ⟨147, true, ((mkRat (73391) 250000))⟩,
    ⟨478, true, ((mkRat (154467) 500000))⟩,
    ⟨13, true, ((mkRat (234723) 500000))⟩,
    ⟨24, false, ((mkRat (196027) 250000))⟩,
    ⟨346, true, ((mkRat (175763) 1000000))⟩,
    ⟨146, true, ((mkRat (131303) 1000000))⟩,
    ⟨368, true, ((mkRat (70853) 500000))⟩,
    ⟨36, true, ((mkRat (136501) 500000))⟩,
    ⟨478, false, ((mkRat (18987) 40000))⟩,
    ⟨16, true, ((mkRat (143017) 1000000))⟩,
    ⟨467, true, ((mkRat (36821) 100000))⟩,
    ⟨679, true, ((mkRat (14023) 100000))⟩,
    ⟨138, false, ((mkRat (257899) 500000))⟩,
    ⟨39, false, ((mkRat (170877) 200000))⟩,
    ⟨79, false, ((mkRat (1623) 3125))⟩,
    ⟨149, true, ((mkRat (54081) 500000))⟩,
    ⟨349, true, ((mkRat (16857) 100000))⟩,
    ⟨18, true, ((mkRat (329017) 1000000))⟩,
    ⟨79, true, ((mkRat (32623) 100000))⟩,
    ⟨134, true, ((mkRat (200033) 500000))⟩,
    ⟨138, true, ((mkRat (163853) 500000))⟩,
    ⟨147, true, ((mkRat (147081) 500000))⟩,
    ⟨379, false, ((mkRat (532263) 1000000))⟩,
    ⟨16, true, ((mkRat (28793) 200000))⟩,
    ⟨167, true, ((mkRat (159223) 1000000))⟩,
    ⟨123, true, ((mkRat (156729) 1000000))⟩,
    ⟨38, true, ((mkRat (321889) 1000000))⟩,
    ⟨348, true, ((mkRat (83519) 500000))⟩,
    ⟨49, true, ((mkRat (16811) 62500))⟩,
    ⟨149, true, ((mkRat (54667) 500000))⟩,
    ⟨346, true, ((mkRat (176019) 1000000))⟩,
    ⟨349, true, ((mkRat (168697) 1000000))⟩,
    ⟨367, true, ((mkRat (37393) 100000))⟩,
    ⟨379, true, ((mkRat (327067) 1000000))⟩,
    ⟨789, true, ((mkRat (1939) 15625))⟩,
    ⟨46, true, ((mkRat (39687) 200000))⟩,
    ⟨26, true, ((mkRat (91339) 500000))⟩,
    ⟨126, true, ((mkRat (46529) 500000))⟩,
    ⟨178, true, ((mkRat (193179) 1000000))⟩,
    ⟨89, true, ((mkRat (80631) 250000))⟩,
    ⟨13, false, ((mkRat (776619) 1000000))⟩,
    ⟨18, true, ((mkRat (65993) 200000))⟩,
    ⟨234, true, ((mkRat (16251) 62500))⟩,
    ⟨24, true, ((mkRat (474113) 1000000))⟩,
    ⟨49, false, ((mkRat (12099) 25000))⟩,
    ⟨134, true, ((mkRat (200161) 500000))⟩,
    ⟨147, true, ((mkRat (147667) 500000))⟩,
    ⟨478, true, ((mkRat (19381) 62500))⟩,
    ⟨13, true, ((mkRat (474113) 1000000))⟩,
    ⟨24, false, ((mkRat (776619) 1000000))⟩,
    ⟨346, true, ((mkRat (90167) 500000))⟩,
    ⟨249, false, ((mkRat (85719) 200000))⟩,
    ⟨146, true, ((mkRat (33039) 250000))⟩,
    ⟨368, true, ((mkRat (141909) 1000000))⟩,
    ⟨36, true, ((mkRat (138211) 500000))⟩,
    ⟨478, false, ((mkRat (474149) 1000000))⟩,
    ⟨16, true, ((mkRat (144977) 1000000))⟩,
    ⟨467, true, ((mkRat (92469) 250000))⟩,
    ⟨679, true, ((mkRat (140809) 1000000))⟩,
    ⟨138, false, ((mkRat (514493) 1000000))⟩,
    ⟨39, false, ((mkRat (427153) 500000))⟩,
    ⟨149, true, ((mkRat (5483) 50000))⟩,
    ⟨349, true, ((mkRat (42221) 250000))⟩,
    ⟨18, true, ((mkRat (330977) 1000000))⟩,
    ⟨79, true, ((mkRat (326809) 1000000))⟩,
    ⟨134, true, ((mkRat (40549) 100000))⟩,
    ⟨138, true, ((mkRat (327909) 1000000))⟩,
    ⟨147, true, ((mkRat (14783) 50000))⟩,
    ⟨379, false, ((mkRat (531949) 1000000))⟩,
    ⟨16, true, ((mkRat (18191) 125000))⟩,
    ⟨167, true, ((mkRat (80183) 500000))⟩,
    ⟨123, true, ((mkRat (40731) 250000))⟩,
    ⟨38, true, ((mkRat (64509) 200000))⟩,
    ⟨348, true, ((mkRat (83651) 500000))⟩,
    ⟨49, true, ((mkRat (26927) 100000))⟩,
    ⟨149, true, ((mkRat (27601) 250000))⟩,
    ⟨346, true, ((mkRat (90191) 500000))⟩,
    ⟨349, true, ((mkRat (21117) 125000))⟩,
    ⟨367, true, ((mkRat (187649) 500000))⟩,
    ⟨789, true, ((mkRat (62389) 500000))⟩,
    ⟨46, true, ((mkRat (24899) 125000))⟩,
    ⟨26, true, ((mkRat (23263) 125000))⟩,
    ⟨68, true, ((mkRat (46711) 500000))⟩,
    ⟨126, true, ((mkRat (23839) 250000))⟩,
    ⟨679, true, ((mkRat (70439) 500000))⟩,
    ⟨178, true, ((mkRat (97853) 500000))⟩,
    ⟨89, true, ((mkRat (323341) 1000000))⟩,
    ⟨13, false, ((mkRat (154239) 200000))⟩,
    ⟨18, true, ((mkRat (6639) 20000))⟩,
    ⟨234, true, ((mkRat (53501) 200000))⟩,
    ⟨24, true, ((mkRat (59787) 125000))⟩,
    ⟨39, true, ((mkRat (6361) 10000))⟩,
    ⟨79, true, ((mkRat (163439) 500000))⟩,
    ⟨134, true, ((mkRat (202769) 500000))⟩,
    ⟨147, true, ((mkRat (74101) 250000))⟩,
    ⟨478, true, ((mkRat (155389) 500000))⟩,
    ⟨239, true, ((mkRat (155431) 1000000))⟩,
    ⟨13, true, ((mkRat (59787) 125000))⟩,
    ⟨24, false, ((mkRat (154239) 200000))⟩,
    ⟨346, true, ((mkRat (11487) 62500))⟩,
    ⟨369, true, ((mkRat (108327) 500000))⟩,
    ⟨146, true, ((mkRat (66327) 500000))⟩,
    ⟨49, false, ((mkRat (30207) 62500))⟩,
    ⟨249, false, ((mkRat (17101) 40000))⟩,
    ⟨379, true, ((mkRat (65513) 200000))⟩,
    ⟨368, true, ((mkRat (71137) 500000))⟩,
    ⟨36, true, ((mkRat (4358) 15625))⟩,
    ⟨478, false, ((mkRat (29623) 62500))⟩,
    ⟨16, true, ((mkRat (7323) 50000))⟩,
    ⟨467, true, ((mkRat (370871) 1000000))⟩,
    ⟨679, true, ((mkRat (17643) 125000))⟩,
    ⟨138, false, ((mkRat (8027) 15625))⟩,
    ⟨39, false, ((mkRat (21357) 25000))⟩,
    ⟨149, true, ((mkRat (110587) 1000000))⟩,
    ⟨349, true, ((mkRat (169001) 1000000))⟩,
    ⟨18, true, ((mkRat (166441) 500000))⟩,
    ⟨79, true, ((mkRat (40893) 125000))⟩,
    ⟨134, true, ((mkRat (204723) 500000))⟩,
    ⟨138, true, ((mkRat (164137) 500000))⟩,
    ⟨147, true, ((mkRat (296587) 1000000))⟩,
    ⟨379, false, ((mkRat (66479) 125000))⟩,
    ⟨16, true, ((mkRat (146847) 1000000))⟩,
    ⟨167, true, ((mkRat (161063) 1000000))⟩,
    ⟨123, true, ((mkRat (84011) 500000))⟩,
    ⟨38, true, ((mkRat (161643) 500000))⟩,
    ⟨348, true, ((mkRat (83749) 500000))⟩,
    ⟨49, true, ((mkRat (269379) 1000000))⟩,
    ⟨149, true, ((mkRat (27777) 250000))⟩,
    ⟨349, true, ((mkRat (169039) 1000000))⟩,
    ⟨367, true, ((mkRat (94029) 250000))⟩,
    ⟨789, true, ((mkRat (125167) 1000000))⟩,
    ⟨46, true, ((mkRat (199689) 1000000))⟩,
    ⟨26, true, ((mkRat (188999) 1000000))⟩,
    ⟨68, true, ((mkRat (93897) 1000000))⟩,
    ⟨126, true, ((mkRat (12157) 125000))⟩,
    ⟨679, true, ((mkRat (142077) 1000000))⟩,
    ⟨178, true, ((mkRat (197721) 1000000))⟩,
    ⟨89, true, ((mkRat (323807) 1000000))⟩,
    ⟨13, false, ((mkRat (767239) 1000000))⟩,
    ⟨18, true, ((mkRat (20859) 62500))⟩,
    ⟨234, true, ((mkRat (272929) 1000000))⟩,
    ⟨24, true, ((mkRat (60211) 125000))⟩,
    ⟨39, true, ((mkRat (636851) 1000000))⟩,
    ⟨79, true, ((mkRat (328077) 1000000))⟩,
    ⟨147, true, ((mkRat (74277) 250000))⟩,
    ⟨478, true, ((mkRat (311167) 1000000))⟩,
    ⟨239, true, ((mkRat (39717) 250000))⟩,
    ⟨13, true, ((mkRat (60211) 125000))⟩,
    ⟨24, false, ((mkRat (767239) 1000000))⟩,
    ⟨346, true, ((mkRat (46581) 250000))⟩,
    ⟨369, true, ((mkRat (219311) 1000000))⟩,
    ⟨146, true, ((mkRat (133361) 1000000))⟩,
    ⟨49, false, ((mkRat (482113) 1000000))⟩,
    ⟨249, false, ((mkRat (425993) 1000000))⟩,
    ⟨379, true, ((mkRat (164243) 500000))⟩,
    ⟨368, true, ((mkRat (28521) 200000))⟩,
    ⟨36, true, ((mkRat (280783) 1000000))⟩,
    ⟨478, false, ((mkRat (473643) 1000000))⟩,
    ⟨16, true, ((mkRat (147617) 1000000))⟩,
    ⟨467, true, ((mkRat (185751) 500000))⟩,
    ⟨138, false, ((mkRat (513291) 1000000))⟩,
    ⟨39, false, ((mkRat (854269) 1000000))⟩,
    ⟨149, true, ((mkRat (55617) 500000))⟩,
    ⟨349, true, ((mkRat (33831) 200000))⟩,
    ⟨18, true, ((mkRat (167257) 500000))⟩,
    ⟨134, true, ((mkRat (82537) 200000))⟩,
    ⟨138, true, ((mkRat (65721) 200000))⟩,
    ⟨147, true, ((mkRat (148617) 500000))⟩,
    ⟨379, false, ((mkRat (265839) 500000))⟩,
    ⟨16, true, ((mkRat (73941) 500000))⟩,
    ⟨167, true, ((mkRat (32313) 200000))⟩,
    ⟨123, true, ((mkRat (171889) 1000000))⟩,
    ⟨38, true, ((mkRat (80979) 250000))⟩,
    ⟨348, true, ((mkRat (167683) 1000000))⟩,
    ⟨49, true, ((mkRat (269523) 1000000))⟩,
    ⟨149, true, ((mkRat (111683) 1000000))⟩,
    ⟨349, true, ((mkRat (169191) 1000000))⟩,
    ⟨367, true, ((mkRat (188317) 500000))⟩,
    ⟨789, true, ((mkRat (31437) 250000))⟩,
    ⟨46, true, ((mkRat (200101) 1000000))⟩,
    ⟨26, true, ((mkRat (191273) 1000000))⟩,
    ⟨68, true, ((mkRat (18857) 200000))⟩,
    ⟨126, true, ((mkRat (49367) 500000))⟩,
    ⟨679, true, ((mkRat (71553) 500000))⟩,
    ⟨178, true, ((mkRat (99641) 500000))⟩,
    ⟨89, true, ((mkRat (40563) 125000))⟩,
    ⟨13, false, ((mkRat (191) 250))⟩,
    ⟨18, true, ((mkRat (335167) 1000000))⟩,
    ⟨234, true, ((mkRat (55377) 200000))⟩,
    ⟨24, true, ((mkRat (242187) 500000))⟩,
    ⟨39, true, ((mkRat (319101) 500000))⟩,
    ⟨79, true, ((mkRat (164553) 500000))⟩,
    ⟨147, true, ((mkRat (297683) 1000000))⟩,
    ⟨478, true, ((mkRat (77937) 250000))⟩,
    ⟨239, true, ((mkRat (32317) 200000))⟩,
    ⟨13, true, ((mkRat (242187) 500000))⟩,
    ⟨24, false, ((mkRat (191) 250))⟩,
    ⟨346, true, ((mkRat (188297) 1000000))⟩,
    ⟨369, true, ((mkRat (110753) 500000))⟩,
    ⟨146, true, ((mkRat (133943) 1000000))⟩,
    ⟨49, false, ((mkRat (120271) 250000))⟩,
    ⟨249, false, ((mkRat (212351) 500000))⟩,
    ⟨379, true, ((mkRat (82319) 250000))⟩,
    ⟨368, true, ((mkRat (35719) 250000))⟩,
    ⟨36, true, ((mkRat (141099) 500000))⟩,
    ⟨478, false, ((mkRat (118337) 250000))⟩,
    ⟨16, true, ((mkRat (148487) 1000000))⟩,
    ⟨467, true, ((mkRat (372037) 1000000))⟩,
    ⟨138, false, ((mkRat (512639) 1000000))⟩,
    ⟨39, false, ((mkRat (854253) 1000000))⟩,
    ⟨149, true, ((mkRat (111793) 1000000))⟩,
    ⟨349, true, ((mkRat (169297) 1000000))⟩,
    ⟨18, true, ((mkRat (83943) 250000))⟩,
    ⟨134, true, ((mkRat (10381) 25000))⟩,
    ⟨138, true, ((mkRat (82219) 250000))⟩,
    ⟨147, true, ((mkRat (297793) 1000000))⟩,
    ⟨379, false, ((mkRat (33221) 62500))⟩,
    ⟨16, true, ((mkRat (74393) 500000))⟩,
    ⟨167, true, ((mkRat (81027) 500000))⟩,
    ⟨123, true, ((mkRat (174811) 1000000))⟩,
    ⟨38, true, ((mkRat (162211) 500000))⟩,
    ⟨348, true, ((mkRat (1049) 6250))⟩,
    ⟨49, true, ((mkRat (33707) 125000))⟩,
    ⟨149, true, ((mkRat (22431) 200000))⟩,
    ⟨349, true, ((mkRat (10583) 62500))⟩,
    ⟨367, true, ((mkRat (188537) 500000))⟩,
    ⟨789, true, ((mkRat (126351) 1000000))⟩,
    ⟨46, true, ((mkRat (100213) 500000))⟩,
    ⟨26, true, ((mkRat (193033) 1000000))⟩,
    ⟨68, true, ((mkRat (47297) 500000))⟩,
    ⟨126, true, ((mkRat (99887) 1000000))⟩,
    ⟨679, true, ((mkRat (14397) 100000))⟩,
    ⟨178, true, ((mkRat (100327) 500000))⟩,
    ⟨89, true, ((mkRat (162613) 500000))⟩,
    ⟨13, false, ((mkRat (152289) 200000))⟩,
    ⟨18, true, ((mkRat (16819) 50000))⟩,
    ⟨234, true, ((mkRat (70031) 250000))⟩,
    ⟨24, true, ((mkRat (486459) 1000000))⟩,
    ⟨39, true, ((mkRat (79921) 125000))⟩,
    ⟨79, true, ((mkRat (32997) 100000))⟩,
    ⟨147, true, ((mkRat (59631) 200000))⟩,
    ⟨478, true, ((mkRat (312351) 1000000))⟩,
    ⟨239, true, ((mkRat (163829) 1000000))⟩,
    ⟨13, true, ((mkRat (486459) 1000000))⟩,
    ⟨24, false, ((mkRat (152289) 200000))⟩,
    ⟨346, true, ((mkRat (1899) 10000))⟩,
    ⟨369, true, ((mkRat (223303) 1000000))⟩,
    ⟨146, true, ((mkRat (134409) 1000000))⟩,
    ⟨49, false, ((mkRat (24011) 50000))⟩,
    ⟨249, false, ((mkRat (84727) 200000))⟩,
    ⟨379, true, ((mkRat (16497) 50000))⟩,
    ⟨368, true, ((mkRat (35773) 250000))⟩,
    ⟨36, true, ((mkRat (7083) 25000))⟩,
    ⟨478, false, ((mkRat (236553) 500000))⟩,
    ⟨16, true, ((mkRat (74637) 500000))⟩,
    ⟨467, true, ((mkRat (186271) 500000))⟩,
    ⟨138, false, ((mkRat (255981) 500000))⟩,
    ⟨39, false, ((mkRat (427119) 500000))⟩,
    ⟨149, true, ((mkRat (28061) 250000))⟩,
    ⟨349, true, ((mkRat (84707) 500000))⟩,
    ⟨18, true, ((mkRat (84217) 250000))⟩,
    ⟨134, true, ((mkRat (417309) 1000000))⟩,
    ⟨138, true, ((mkRat (82273) 250000))⟩,
    ⟨147, true, ((mkRat (74561) 250000))⟩,
    ⟨379, false, ((mkRat (531419) 1000000))⟩,
    ⟨27, true, ((mkRat (108773) 250000))⟩,
    ⟨16, true, ((mkRat (3739) 25000))⟩,
    ⟨123, true, ((mkRat (5537) 31250))⟩,
    ⟨38, true, ((mkRat (324819) 1000000))⟩,
    ⟨348, true, ((mkRat (83983) 500000))⟩,
    ⟨49, true, ((mkRat (53953) 200000))⟩,
    ⟨149, true, ((mkRat (56269) 500000))⟩,
    ⟨349, true, ((mkRat (169439) 1000000))⟩,
    ⟨367, true, ((mkRat (23593) 62500))⟩,
    ⟨789, true, ((mkRat (63443) 500000))⟩,
    ⟨46, true, ((mkRat (100343) 500000))⟩,
    ⟨26, true, ((mkRat (48609) 250000))⟩,
    ⟨126, true, ((mkRat (50417) 500000))⟩,
    ⟨679, true, ((mkRat (3617) 25000))⟩,
    ⟨178, true, ((mkRat (201803) 1000000))⟩,
    ⟨13, false, ((mkRat (47461) 62500))⟩,
    ⟨234, true, ((mkRat (282679) 1000000))⟩,
    ⟨24, true, ((mkRat (244061) 500000))⟩,
    ⟨39, true, ((mkRat (640343) 1000000))⟩,
    ⟨79, true, ((mkRat (8267) 25000))⟩,
    ⟨147, true, ((mkRat (149269) 500000))⟩,
    ⟨478, true, ((mkRat (156443) 500000))⟩,
    ⟨239, true, ((mkRat (82809) 500000))⟩,
    ⟨13, true, ((mkRat (244061) 500000))⟩,
    ⟨24, false, ((mkRat (47461) 62500))⟩,
    ⟨369, true, ((mkRat (44947) 200000))⟩,
    ⟨146, true, ((mkRat (134787) 1000000))⟩,
    ⟨379, true, ((mkRat (165243) 500000))⟩,
    ⟨368, true, ((mkRat (143269) 1000000))⟩,
    ⟨478, false, ((mkRat (236457) 500000))⟩,
    ⟨467, true, ((mkRat (372981) 1000000))⟩,
    ⟨349, true, ((mkRat (42377) 250000))⟩]
theorem mmpm_node_rmmppppppStage0Records_eq : mmpm_node_rmmppppppStage0Records = mmpm_node_rmmppppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmppppppStage0Area0_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area1_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area2_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area3_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area4_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area5_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area6_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area7_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area8_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area9_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area10_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area11_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area12_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area13_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area14_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area15_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area16_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area17_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area18_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area19_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area20_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area21_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area22_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area23_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area24_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area25_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area26_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area27_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area28_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area29_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area30_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area31_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area32_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (384,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area33_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (396,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area34_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (408,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area35_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (420,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area36_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (432,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area37_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (444,12) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area38_checked :
    mmpm_node_rmmppppppStage0.area.checkSlice .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records (456,7) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Area_checked :
    mmpm_node_rmmppppppStage0.area.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 7)] mmpm_node_rmmppppppStage0Records_eq (by decide +kernel) mmpm_node_rmmppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppppStage0Area0_checked, mmpm_node_rmmppppppStage0Area1_checked, mmpm_node_rmmppppppStage0Area2_checked, mmpm_node_rmmppppppStage0Area3_checked, mmpm_node_rmmppppppStage0Area4_checked, mmpm_node_rmmppppppStage0Area5_checked, mmpm_node_rmmppppppStage0Area6_checked, mmpm_node_rmmppppppStage0Area7_checked, mmpm_node_rmmppppppStage0Area8_checked, mmpm_node_rmmppppppStage0Area9_checked, mmpm_node_rmmppppppStage0Area10_checked, mmpm_node_rmmppppppStage0Area11_checked, mmpm_node_rmmppppppStage0Area12_checked, mmpm_node_rmmppppppStage0Area13_checked, mmpm_node_rmmppppppStage0Area14_checked, mmpm_node_rmmppppppStage0Area15_checked, mmpm_node_rmmppppppStage0Area16_checked, mmpm_node_rmmppppppStage0Area17_checked, mmpm_node_rmmppppppStage0Area18_checked, mmpm_node_rmmppppppStage0Area19_checked, mmpm_node_rmmppppppStage0Area20_checked, mmpm_node_rmmppppppStage0Area21_checked, mmpm_node_rmmppppppStage0Area22_checked, mmpm_node_rmmppppppStage0Area23_checked, mmpm_node_rmmppppppStage0Area24_checked, mmpm_node_rmmppppppStage0Area25_checked, mmpm_node_rmmppppppStage0Area26_checked, mmpm_node_rmmppppppStage0Area27_checked, mmpm_node_rmmppppppStage0Area28_checked, mmpm_node_rmmppppppStage0Area29_checked, mmpm_node_rmmppppppStage0Area30_checked, mmpm_node_rmmppppppStage0Area31_checked, mmpm_node_rmmppppppStage0Area32_checked, mmpm_node_rmmppppppStage0Area33_checked, mmpm_node_rmmppppppStage0Area34_checked, mmpm_node_rmmppppppStage0Area35_checked, mmpm_node_rmmppppppStage0Area36_checked, mmpm_node_rmmppppppStage0Area37_checked, mmpm_node_rmmppppppStage0Area38_checked]

theorem mmpm_node_rmmppppppStage0Factors0_checked :
    (listSlice mmpm_node_rmmppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Factors1_checked :
    (listSlice mmpm_node_rmmppppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Factors2_checked :
    (listSlice mmpm_node_rmmppppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Factors3_checked :
    (listSlice mmpm_node_rmmppppppStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Factors_checked : mmpm_node_rmmppppppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppppStage0Factors0_checked, mmpm_node_rmmppppppStage0Factors1_checked, mmpm_node_rmmppppppStage0Factors2_checked, mmpm_node_rmmppppppStage0Factors3_checked]

def mmpm_node_rmmppppppStage0CutData1 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmppppppStage0CutBox1 : Box := [((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut1_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0CutData1 = some mmpm_node_rmmppppppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData2 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmppppppStage0CutBox2 : Box := [((mkRat (244061) 500000), (mkRat (717129) 1000000)), ((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (109027) 1000000), (mkRat (104573) 500000)), ((mkRat (30617) 250000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (901391) 1000000), 1), ((mkRat (899881) 1000000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut2_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox1 mmpm_node_rmmppppppStage0CutData2 = some mmpm_node_rmmppppppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData3 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmppppppStage0CutBox3 : Box := [((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (109027) 1000000), (mkRat (104573) 500000)), ((mkRat (30617) 250000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (1801) 3125)), ((mkRat (311019) 1000000), (mkRat (287483) 500000)), ((mkRat (901391) 1000000), 1), ((mkRat (899881) 1000000), 1), ((mkRat (8277) 12500), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (80431) 125000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut3_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox2 mmpm_node_rmmppppppStage0CutData3 = some mmpm_node_rmmppppppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData4 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmppppppStage0CutBox4 : Box := [((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (109027) 1000000), (mkRat (104573) 500000)), ((mkRat (30617) 250000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (1801) 3125)), ((mkRat (311019) 1000000), (mkRat (287483) 500000)), ((mkRat (901391) 1000000), 1), ((mkRat (899881) 1000000), 1), ((mkRat (8277) 12500), (mkRat (895623) 1000000)), ((mkRat (406409) 1000000), (mkRat (80431) 125000)), ((mkRat (208549) 500000), (mkRat (629073) 1000000)), ((mkRat (678799) 1000000), (mkRat (894021) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut4_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox3 mmpm_node_rmmppppppStage0CutData4 = some mmpm_node_rmmppppppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData5 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmppppppStage0CutBox5 : Box := [((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (244061) 500000), (mkRat (47461) 62500)), ((mkRat (109027) 1000000), (mkRat (104573) 500000)), ((mkRat (30617) 250000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (249127) 1000000), (mkRat (535589) 1000000)), ((mkRat (189041) 500000), (mkRat (561499) 1000000)), ((mkRat (901391) 1000000), 1), ((mkRat (899881) 1000000), 1), ((mkRat (8277) 12500), (mkRat (895623) 1000000)), ((mkRat (406409) 1000000), (mkRat (80431) 125000)), ((mkRat (208549) 500000), (mkRat (629073) 1000000)), ((mkRat (150573) 200000), (mkRat (894021) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut5_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox4 mmpm_node_rmmppppppStage0CutData5 = some mmpm_node_rmmppppppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData6 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmppppppStage0CutBox6 : Box := [((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (138029) 1000000), (mkRat (104573) 500000)), ((mkRat (30617) 250000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (249127) 1000000), (mkRat (92571) 200000)), ((mkRat (189041) 500000), (mkRat (561499) 1000000)), ((mkRat (901391) 1000000), 1), ((mkRat (899881) 1000000), 1), ((mkRat (8277) 12500), (mkRat (895623) 1000000)), ((mkRat (477687) 1000000), (mkRat (80431) 125000)), ((mkRat (208549) 500000), (mkRat (313009) 500000)), ((mkRat (150573) 200000), (mkRat (894021) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut6_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox5 mmpm_node_rmmppppppStage0CutData6 = some mmpm_node_rmmppppppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData7 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmppppppStage0CutBox7 : Box := [((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (249127) 1000000), (mkRat (92571) 200000)), ((mkRat (189041) 500000), (mkRat (561499) 1000000)), ((mkRat (23579) 25000), 1), ((mkRat (23579) 25000), 1), ((mkRat (8277) 12500), (mkRat (895623) 1000000)), ((mkRat (477687) 1000000), (mkRat (80431) 125000)), ((mkRat (208549) 500000), (mkRat (313009) 500000)), ((mkRat (150573) 200000), (mkRat (894021) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut7_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox6 mmpm_node_rmmppppppStage0CutData7 = some mmpm_node_rmmppppppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData8 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmppppppStage0CutBox8 : Box := [((mkRat (244061) 500000), (mkRat (662759) 1000000)), ((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (249127) 1000000), (mkRat (92571) 200000)), ((mkRat (189041) 500000), (mkRat (561499) 1000000)), ((mkRat (23579) 25000), 1), ((mkRat (23579) 25000), 1), ((mkRat (17397) 25000), (mkRat (223027) 250000)), ((mkRat (477687) 1000000), (mkRat (637011) 1000000)), ((mkRat (208549) 500000), (mkRat (616593) 1000000)), ((mkRat (150573) 200000), (mkRat (894021) 1000000))]
theorem mmpm_node_rmmppppppStage0Cut8_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox7 mmpm_node_rmmppppppStage0CutData8 = some mmpm_node_rmmppppppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData9 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmppppppStage0CutBox9 : Box := [((mkRat (244061) 500000), (mkRat (662759) 1000000)), ((mkRat (244061) 500000), (mkRat (673771) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72953) 250000), (mkRat (92571) 200000)), ((mkRat (419079) 1000000), (mkRat (561499) 1000000)), ((mkRat (23579) 25000), 1), ((mkRat (23579) 25000), 1), ((mkRat (174717) 250000), (mkRat (223027) 250000)), ((mkRat (477687) 1000000), (mkRat (637011) 1000000)), ((mkRat (110643) 250000), (mkRat (616593) 1000000)), ((mkRat (150573) 200000), (mkRat (223027) 250000))]
theorem mmpm_node_rmmppppppStage0Cut9_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox8 mmpm_node_rmmppppppStage0CutData9 = some mmpm_node_rmmppppppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData10 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmppppppStage0CutBox10 : Box := [((mkRat (244061) 500000), (mkRat (662759) 1000000)), ((mkRat (521837) 1000000), (mkRat (673771) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (138029) 1000000), (mkRat (194869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72953) 250000), (mkRat (190037) 500000)), ((mkRat (419079) 1000000), (mkRat (55009) 100000)), ((mkRat (23579) 25000), 1), ((mkRat (23579) 25000), 1), ((mkRat (174717) 250000), (mkRat (223027) 250000)), ((mkRat (504893) 1000000), (mkRat (637011) 1000000)), ((mkRat (110643) 250000), (mkRat (616593) 1000000)), ((mkRat (782509) 1000000), (mkRat (223027) 250000))]
theorem mmpm_node_rmmppppppStage0Cut10_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox9 mmpm_node_rmmppppppStage0CutData10 = some mmpm_node_rmmppppppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData11 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmppppppStage0CutBox11 : Box := [((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (70161) 500000), (mkRat (194869) 1000000)), ((mkRat (70161) 500000), (mkRat (194869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72953) 250000), (mkRat (190037) 500000)), ((mkRat (419079) 1000000), (mkRat (55009) 100000)), ((mkRat (23579) 25000), 1), ((mkRat (23579) 25000), 1), ((mkRat (174717) 250000), (mkRat (223027) 250000)), ((mkRat (504893) 1000000), (mkRat (637011) 1000000)), ((mkRat (110643) 250000), (mkRat (595263) 1000000)), ((mkRat (782509) 1000000), (mkRat (223027) 250000))]
theorem mmpm_node_rmmppppppStage0Cut11_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox10 mmpm_node_rmmppppppStage0CutData11 = some mmpm_node_rmmppppppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData12 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmppppppStage0CutBox12 : Box := [((mkRat (521837) 1000000), (mkRat (330643) 500000)), ((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72953) 250000), (mkRat (190037) 500000)), ((mkRat (419079) 1000000), (mkRat (55009) 100000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (174717) 250000), (mkRat (223027) 250000)), ((mkRat (504893) 1000000), (mkRat (637011) 1000000)), ((mkRat (110643) 250000), (mkRat (595263) 1000000)), ((mkRat (782509) 1000000), (mkRat (223027) 250000))]
theorem mmpm_node_rmmppppppStage0Cut12_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox11 mmpm_node_rmmppppppStage0CutData12 = some mmpm_node_rmmppppppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData13 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmppppppStage0CutBox13 : Box := [((mkRat (521837) 1000000), (mkRat (330643) 500000)), ((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (72953) 250000), (mkRat (190037) 500000)), ((mkRat (419079) 1000000), (mkRat (55009) 100000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (699661) 1000000), (mkRat (44591) 50000)), ((mkRat (504893) 1000000), (mkRat (636043) 1000000)), ((mkRat (222839) 500000), (mkRat (595263) 1000000)), ((mkRat (782509) 1000000), (mkRat (44591) 50000))]
theorem mmpm_node_rmmppppppStage0Cut13_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox12 mmpm_node_rmmppppppStage0CutData13 = some mmpm_node_rmmppppppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData14 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmppppppStage0CutBox14 : Box := [((mkRat (521837) 1000000), (mkRat (330643) 500000)), ((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157959) 500000), (mkRat (190037) 500000)), ((mkRat (419079) 1000000), (mkRat (546119) 1000000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (360273) 500000), (mkRat (44591) 50000)), ((mkRat (504893) 1000000), (mkRat (636043) 1000000)), ((mkRat (225187) 500000), (mkRat (586901) 1000000)), ((mkRat (782509) 1000000), (mkRat (44591) 50000))]
theorem mmpm_node_rmmppppppStage0Cut14_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox13 mmpm_node_rmmppppppStage0CutData14 = some mmpm_node_rmmppppppStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData15 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rmmppppppStage0CutBox15 : Box := [((mkRat (528119) 1000000), (mkRat (322447) 500000)), ((mkRat (521837) 1000000), (mkRat (662759) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157959) 500000), (mkRat (190037) 500000)), ((mkRat (469833) 1000000), (mkRat (268739) 500000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (360273) 500000), (mkRat (44591) 50000)), ((mkRat (504893) 1000000), (mkRat (636043) 1000000)), ((mkRat (225187) 500000), (mkRat (586901) 1000000)), ((mkRat (405021) 500000), (mkRat (44591) 50000))]
theorem mmpm_node_rmmppppppStage0Cut15_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox14 mmpm_node_rmmppppppStage0CutData15 = some mmpm_node_rmmppppppStage0CutBox15 := by
  decide +kernel

def mmpm_node_rmmppppppStage0CutData16 : List Cut := (mmpm_node_rmmppppppStage0.coordinate.updates.drop 75).take 5
def mmpm_node_rmmppppppStage0CutBox16 : Box := [((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157959) 500000), (mkRat (8723) 25000)), ((mkRat (469833) 1000000), (mkRat (268739) 500000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (360273) 500000), (mkRat (44591) 50000)), ((mkRat (102273) 200000), (mkRat (636043) 1000000)), ((mkRat (225187) 500000), (mkRat (586901) 1000000)), ((mkRat (405021) 500000), (mkRat (44591) 50000))]
theorem mmpm_node_rmmppppppStage0Cut16_checked : fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0CutBox15 mmpm_node_rmmppppppStage0CutData16 = some mmpm_node_rmmppppppStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rmmppppppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0.coordinate.updates = some mmpm_node_rmmppppppStage0.coordinate.final := by
  let chunks := mmpm_node_rmmppppppStage0CutData1 ++ (mmpm_node_rmmppppppStage0CutData2 ++ (mmpm_node_rmmppppppStage0CutData3 ++ (mmpm_node_rmmppppppStage0CutData4 ++ (mmpm_node_rmmppppppStage0CutData5 ++ (mmpm_node_rmmppppppStage0CutData6 ++ (mmpm_node_rmmppppppStage0CutData7 ++ (mmpm_node_rmmppppppStage0CutData8 ++ (mmpm_node_rmmppppppStage0CutData9 ++ (mmpm_node_rmmppppppStage0CutData10 ++ (mmpm_node_rmmppppppStage0CutData11 ++ (mmpm_node_rmmppppppStage0CutData12 ++ (mmpm_node_rmmppppppStage0CutData13 ++ (mmpm_node_rmmppppppStage0CutData14 ++ (mmpm_node_rmmppppppStage0CutData15 ++ (mmpm_node_rmmppppppStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmppppppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmppppppStage0CutBox16 = mmpm_node_rmmppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0Input updates = some mmpm_node_rmmppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut14_checked (fastRefineBox_compose mmpm_node_rmmppppppStage0Cut15_checked (mmpm_node_rmmppppppStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rmmppppppStage0Coordinate_checked :
    mmpm_node_rmmppppppStage0.coordinate.check .mmpm mmpm_node_rmmppppppStage0Input mmpm_node_rmmppppppStage0Facts4 mmpm_node_rmmppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmppppppStage0Factors_checked mmpm_node_rmmppppppStage0Cuts_checked

theorem mmpm_node_rmmppppppStage0_checked : mmpm_node_rmmppppppStage0.check .mmpm mmpm_node_rmmppppppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmppppppStage0Signs_checked mmpm_node_rmmppppppStage0Area_checked (mmpm_node_rmmppppppStage0Records_eq ▸ mmpm_node_rmmppppppStage0Coordinate_checked)

def mmpm_node_rmmppppppEndInput : Box := [((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (600511) 1000000), (mkRat (322447) 500000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (70161) 500000), (mkRat (192721) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (157959) 500000), (mkRat (8723) 25000)), ((mkRat (469833) 1000000), (mkRat (268739) 500000)), ((mkRat (947601) 1000000), 1), ((mkRat (947601) 1000000), 1), ((mkRat (360273) 500000), (mkRat (44591) 50000)), ((mkRat (102273) 200000), (mkRat (636043) 1000000)), ((mkRat (225187) 500000), (mkRat (586901) 1000000)), ((mkRat (405021) 500000), (mkRat (44591) 50000))]

def mmpm_node_rmmppppppEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmppppppEndSignData1 : List SignStep := (mmpm_node_rmmppppppEnd.signs.drop 0).take 8
def mmpm_node_rmmppppppEndFacts1 : List SFact := mmpm_node_rmmppppppEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppEndFacts0
theorem mmpm_node_rmmppppppEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts0 mmpm_node_rmmppppppEndSignData1 = some mmpm_node_rmmppppppEndFacts1 := by
  decide +kernel

def mmpm_node_rmmppppppEndSignData2 : List SignStep := (mmpm_node_rmmppppppEnd.signs.drop 8).take 8
def mmpm_node_rmmppppppEndFacts2 : List SFact := mmpm_node_rmmppppppEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppEndFacts1
theorem mmpm_node_rmmppppppEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts1 mmpm_node_rmmppppppEndSignData2 = some mmpm_node_rmmppppppEndFacts2 := by
  decide +kernel

def mmpm_node_rmmppppppEndSignData3 : List SignStep := (mmpm_node_rmmppppppEnd.signs.drop 16).take 8
def mmpm_node_rmmppppppEndFacts3 : List SFact := mmpm_node_rmmppppppEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppEndFacts2
theorem mmpm_node_rmmppppppEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts2 mmpm_node_rmmppppppEndSignData3 = some mmpm_node_rmmppppppEndFacts3 := by
  decide +kernel

def mmpm_node_rmmppppppEndSignData4 : List SignStep := (mmpm_node_rmmppppppEnd.signs.drop 24).take 6
def mmpm_node_rmmppppppEndFacts4 : List SFact := mmpm_node_rmmppppppEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmppppppEndFacts3
theorem mmpm_node_rmmppppppEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts3 mmpm_node_rmmppppppEndSignData4 = some mmpm_node_rmmppppppEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmppppppEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts0 mmpm_node_rmmppppppEnd.signs = some mmpm_node_rmmppppppEndFacts4 := by
  let chunks := mmpm_node_rmmppppppEndSignData1 ++ (mmpm_node_rmmppppppEndSignData2 ++ (mmpm_node_rmmppppppEndSignData3 ++ (mmpm_node_rmmppppppEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmppppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts0 steps = some mmpm_node_rmmppppppEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmppppppEndSigns1_checked (replaySigns_compose mmpm_node_rmmppppppEndSigns2_checked (replaySigns_compose mmpm_node_rmmppppppEndSigns3_checked (mmpm_node_rmmppppppEndSigns4_checked))))

theorem mmpm_node_rmmppppppEndSeeds0_checked :
    (listSlice mmpm_node_rmmppppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppEndSeeds1_checked :
    (listSlice mmpm_node_rmmppppppEnd.area.seeds (8,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppEndSeeds_checked : mmpm_node_rmmppppppEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppppEndSeeds0_checked, mmpm_node_rmmppppppEndSeeds1_checked]

def mmpm_node_rmmppppppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (360613461121) 1000000000000))⟩,
    ⟨13, true, ((mkRat (600511) 1000000))⟩,
    ⟨18, true, ((mkRat (216347899503) 500000000000))⟩,
    ⟨19, true, ((mkRat (135227270557) 500000000000))⟩,
    ⟨36, true, ((mkRat (10064719717) 25000000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (151868937517) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (6362860263) 50000000000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (322447) 500000))⟩,
    ⟨39, false, ((mkRat (207155654893) 250000000000))⟩,
    ⟨124, false, ((mkRat (373359139597) 1000000000000))⟩,
    ⟨138, false, ((mkRat (22296887699) 50000000000))⟩,
    ⟨126, false, ((mkRat (76551) 500000))⟩,
    ⟨16, true, ((mkRat (198799) 1000000))⟩,
    ⟨13, true, ((mkRat (306723) 500000))⟩,
    ⟨16, false, ((mkRat (214651) 1000000))⟩,
    ⟨138, true, ((mkRat (113313) 250000))⟩]
theorem mmpm_node_rmmppppppEndRecords_eq : mmpm_node_rmmppppppEndRecords = mmpm_node_rmmppppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmppppppEndArea0_checked :
    mmpm_node_rmmppppppEnd.area.checkSlice .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts4 mmpm_node_rmmppppppEndRecords (0,5) = true := by
  decide +kernel

theorem mmpm_node_rmmppppppEndArea_checked :
    mmpm_node_rmmppppppEnd.area.check .mmpm mmpm_node_rmmppppppEndInput mmpm_node_rmmppppppEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmppppppEndRecords [(0, 5)] mmpm_node_rmmppppppEndRecords_eq (by decide +kernel) mmpm_node_rmmppppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmppppppEndArea0_checked]

theorem mmpm_node_rmmppppppEnd_checked : mmpm_node_rmmppppppEnd.check .mmpm mmpm_node_rmmppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmppppppEndSigns_checked mmpm_node_rmmppppppEndArea_checked
  rw [← mmpm_node_rmmppppppEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpppppp : Branch :=
  .refine mmpm_node_rmmppppppStage0 (.area mmpm_node_rmmppppppEnd)

theorem mmpm_node_rmmpppppp_checked : mmpm_node_rmmpppppp.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmppppppStage0.check .mmpm mmpm_node_rmmppppppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) && (mmpm_node_rmmppppppEnd.check .mmpm mmpm_node_rmmppppppEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmppppppStage0_checked, mmpm_node_rmmppppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
