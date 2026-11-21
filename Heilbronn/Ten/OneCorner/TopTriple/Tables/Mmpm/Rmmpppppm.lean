module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpppppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpppppmStage0 : Stage :=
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
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 7, 4, 1), [6, 9], 8, ((0, 7, 8), false), ((mkRat (199237138081) 200000000000))⟩,
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (176960724889) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (420667) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (7470625253) 20000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (420667) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (7470625253) 20000000000))),
    (.floor (0, 3, 4) true, ((mkRat (951124960071) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (666873) 1000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (37714188661) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (170593) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (152787014439) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988113113271) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (18063789507) 20000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (121028399561) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (854551547857) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (18063789507) 20000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (16205735907) 25000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (890973) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (13249023793) 25000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (528386536359) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (890973) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (793832886729) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (555335452143) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (555335452143) 1000000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [41, 32, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (53119) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 21, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (69053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [26, 29, 27, 28, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (32949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [24, 2, 19, 5, 41], ⟨areaIndex (1, 2, 4), true, ((mkRat (100703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 19, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (365267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [23, 9, 30, 5, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (204167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 52, 32, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (138293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 15, 33, 14, 50], ⟨areaIndex (7, 8, 9), true, ((mkRat (97693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 8, 18, 10, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (113269) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [51, 5, 10, 53, 3, 23, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (125217) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 56, 14, 25, 12, 26, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (104593) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 31, 54, 13, 2, 28, 37], ⟨areaIndex (1, 7, 8), true, ((mkRat (161909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [19, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (812761) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 7, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 7, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (148387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [56, 7, 40], ⟨areaIndex (0, 4, 9), true, ((mkRat (117433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (290593) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [58, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (299269) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 57], ⟨areaIndex (4, 7, 8), true, ((mkRat (283693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [36, 20, 11, 59, 63, 19, 68], ⟨areaIndex (4, 6, 7), true, ((mkRat (168063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [41, 69, 10, 55, 6, 24], ⟨areaIndex (2, 6, 7), true, ((mkRat (210471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [41, 32, 66, 65, 64, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (74921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [41, 32, 66, 65, 13, 68], ⟨areaIndex (7, 8, 9), true, ((mkRat (100851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 61, 67, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (293117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 61, 67, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (99897) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [44, 58, 20, 16, 19, 26, 68], ⟨areaIndex (4, 6, 7), true, ((mkRat (352649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [44, 58, 20, 16, 22, 71, 72], ⟨areaIndex (6, 7, 9), true, ((mkRat (130647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 75, 70, 23, 0, 2, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (155513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [48, 72, 29, 28, 26, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (139381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [74, 72, 33, 32, 26, 78], ⟨areaIndex (3, 4, 9), true, ((mkRat (4849) 31250))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [68, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (10471) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (316647) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 33, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (286851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 63, 5, 64, 37], ⟨areaIndex (0, 2, 7), true, ((mkRat (96423) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [79, 73, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (156733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [79, 63, 32, 7, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (5129) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [79, 19, 32, 54, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (97327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 84, 32, 74], ⟨areaIndex (3, 4, 9), true, ((mkRat (158399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 75, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (55513) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 81, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (319703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [82, 81, 32, 13, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (55071) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 67, 10, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (129781) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [64, 20, 28, 77, 13, 16, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (76107) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 90, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (61161) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [92, 77, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (400727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 81], ⟨areaIndex (0, 4, 9), false, ((mkRat (493543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [91, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (315781) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 86, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (283327) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 90], ⟨areaIndex (4, 7, 8), true, ((mkRat (148071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [41, 32, 81, 85, 13, 98], ⟨areaIndex (7, 8, 9), true, ((mkRat (113399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 80, 96, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (306867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 80, 96, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (242387) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [44, 91, 20, 16, 97, 26, 98], ⟨areaIndex (4, 6, 7), true, ((mkRat (178821) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [44, 91, 20, 16, 22, 89, 99], ⟨areaIndex (6, 7, 9), true, ((mkRat (68181) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 102, 88, 23, 0, 2, 94], ⟨areaIndex (0, 1, 6), true, ((mkRat (79411) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [47, 98, 28, 84, 37, 38], ⟨areaIndex (0, 3, 8), false, ((mkRat (75341) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 89, 87, 54, 97], ⟨areaIndex (1, 4, 9), true, ((mkRat (49663) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [101, 99, 33, 32, 26, 84], ⟨areaIndex (3, 4, 9), true, ((mkRat (81603) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [98, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (21861) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 103], ⟨areaIndex (0, 7, 9), true, ((mkRat (161181) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 106, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (142663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [107, 100, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (40529) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 110, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (371929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [107, 110, 32, 112, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (102233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 111, 32, 101], ⟨areaIndex (3, 4, 9), true, ((mkRat (82119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 102, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (44837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 109, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (162047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 93, 33, 109, 95], ⟨areaIndex (7, 8, 9), true, ((mkRat (118367) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 96, 10, 62], ⟨areaIndex (3, 6, 8), true, ((mkRat (13167) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [64, 20, 28, 104, 13, 16, 105], ⟨areaIndex (1, 6, 7), true, ((mkRat (30667) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 117, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (15783) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [110, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (161287) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [119, 104, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (405157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 109], ⟨areaIndex (0, 4, 9), false, ((mkRat (121957) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [118, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (31767) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 113, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (288233) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 117], ⟨areaIndex (4, 7, 8), true, ((mkRat (304367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 108, 124, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (7711) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 108, 124, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (483091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [44, 118, 20, 16, 125, 26, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (36227) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [44, 118, 20, 16, 22, 116, 117], ⟨areaIndex (6, 7, 9), true, ((mkRat (34501) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 129, 115, 23, 0, 2, 122], ⟨areaIndex (0, 1, 6), true, ((mkRat (159721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [47, 126, 28, 111, 37, 38], ⟨areaIndex (0, 3, 8), false, ((mkRat (295957) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 126, 28, 111, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (520923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 116, 114, 112, 125], ⟨areaIndex (1, 4, 9), true, ((mkRat (20641) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [128, 117, 33, 32, 26, 111], ⟨areaIndex (3, 4, 9), true, ((mkRat (164811) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [126, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (35949) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 130], ⟨areaIndex (0, 7, 9), true, ((mkRat (81001) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 134, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (57841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [135, 127, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (40749) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 138, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (188007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [135, 138, 32, 140, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (52047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 139, 32, 128], ⟨areaIndex (3, 4, 9), true, ((mkRat (8249) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 129, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (226161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 137, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (81339) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 120, 33, 137, 123], ⟨areaIndex (7, 8, 9), true, ((mkRat (60973) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 124, 10, 121], ⟨areaIndex (3, 6, 8), true, ((mkRat (132921) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [64, 20, 28, 131, 13, 16, 132], ⟨areaIndex (1, 6, 7), true, ((mkRat (156277) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 145, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (79987) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [138, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (200639) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [147, 131, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (204499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 137], ⟨areaIndex (0, 4, 9), false, ((mkRat (243093) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [146, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (318921) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 141, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (145047) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 145], ⟨areaIndex (4, 7, 8), true, ((mkRat (153973) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 136, 152, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (154741) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 136, 152, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (60247) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [133, 146, 20, 16, 153, 26, 154], ⟨areaIndex (4, 6, 7), true, ((mkRat (36539) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [133, 146, 20, 16, 22, 144, 145], ⟨areaIndex (6, 7, 9), true, ((mkRat (2793) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 157, 143, 23, 0, 2, 150], ⟨areaIndex (0, 1, 6), true, ((mkRat (5013) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [47, 154, 28, 139, 37, 38], ⟨areaIndex (0, 3, 8), false, ((mkRat (117473) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 154, 28, 139, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (258453) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 144, 142, 140, 153], ⟨areaIndex (1, 4, 9), true, ((mkRat (5217) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [156, 145, 33, 32, 26, 139], ⟨areaIndex (3, 4, 9), true, ((mkRat (82681) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [154, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (181859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 158], ⟨areaIndex (0, 7, 9), true, ((mkRat (6513) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 162, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (14517) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [163, 155, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (163397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 166, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (377209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [163, 166, 32, 168, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (104671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 167, 32, 156], ⟨areaIndex (3, 4, 9), true, ((mkRat (165439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 157, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (227493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 165, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (326621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 148, 33, 165, 151], ⟨areaIndex (7, 8, 9), true, ((mkRat (123493) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 152, 10, 149], ⟨areaIndex (3, 6, 8), true, ((mkRat (33427) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [64, 20, 28, 159, 13, 16, 160], ⟨areaIndex (1, 6, 7), true, ((mkRat (78799) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 173, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (160901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [166, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (801421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [175, 159, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (205507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 165], ⟨areaIndex (0, 4, 9), false, ((mkRat (24227) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [174, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (79927) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 169, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (290671) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 173], ⟨areaIndex (4, 7, 8), true, ((mkRat (309493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 164, 180, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (155069) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 164, 180, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (19251) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [161, 174, 20, 16, 181, 26, 182], ⟨areaIndex (4, 6, 7), true, ((mkRat (183311) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [161, 174, 20, 16, 22, 172, 173], ⟨areaIndex (6, 7, 9), true, ((mkRat (70259) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 185, 171, 23, 0, 2, 178], ⟨areaIndex (0, 1, 6), true, ((mkRat (80371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 182, 28, 167, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (51517) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 172, 170, 168, 181], ⟨areaIndex (1, 4, 9), true, ((mkRat (1637) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [184, 173, 33, 32, 26, 167], ⟨areaIndex (3, 4, 9), true, ((mkRat (2071) 12500))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [182, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (45693) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 186], ⟨areaIndex (0, 7, 9), true, ((mkRat (163259) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 189, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (18173) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 191, 188], ⟨areaIndex (1, 6, 7), true, ((mkRat (158277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [190, 183, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (163639) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 193, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (18883) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [190, 193, 32, 196, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (104929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 195, 32, 184], ⟨areaIndex (3, 4, 9), true, ((mkRat (165727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 185, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (228019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 192, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (40911) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 176, 33, 192, 179], ⟨areaIndex (7, 8, 9), true, ((mkRat (24887) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 180, 10, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (133989) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 201, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (32293) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [193, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (800993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [194, 187, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (412019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 192], ⟨areaIndex (0, 4, 9), false, ((mkRat (60459) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [202, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (319989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 197, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (290929) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 201], ⟨areaIndex (4, 7, 8), true, ((mkRat (62087) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 191, 207, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (310371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 191, 207, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (7516) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [188, 202, 20, 16, 208, 26, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (367213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [188, 202, 20, 16, 22, 200, 201], ⟨areaIndex (6, 7, 9), true, ((mkRat (140969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 212, 199, 23, 0, 2, 205], ⟨areaIndex (0, 1, 6), true, ((mkRat (160903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 209, 28, 195, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (514113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 200, 198, 196, 208], ⟨areaIndex (1, 4, 9), true, ((mkRat (5249) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [211, 201, 33, 32, 26, 195], ⟨areaIndex (3, 4, 9), true, ((mkRat (165813) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [209, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (183329) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 213], ⟨areaIndex (0, 7, 9), true, ((mkRat (326969) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 216, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (14549) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 218, 215], ⟨areaIndex (1, 6, 7), true, ((mkRat (158703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [217, 210, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (40933) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 220, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (377883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [217, 220, 32, 223, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (105049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 222, 32, 211], ⟨areaIndex (3, 4, 9), true, ((mkRat (165831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 212, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (14267) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 219, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (163817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 203, 33, 219, 206], ⟨areaIndex (7, 8, 9), true, ((mkRat (124961) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 207, 10, 204], ⟨areaIndex (3, 6, 8), true, ((mkRat (134093) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 228, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (323561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [220, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (800781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [221, 214, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (206303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 219], ⟨areaIndex (0, 4, 9), false, ((mkRat (483221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [229, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (320093) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 224, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (291049) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 228], ⟨areaIndex (4, 7, 8), true, ((mkRat (310961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 218, 234, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (155229) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 218, 234, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (120233) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [215, 229, 20, 16, 235, 26, 236], ⟨areaIndex (4, 6, 7), true, ((mkRat (183771) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [215, 229, 20, 16, 22, 227, 228], ⟨areaIndex (6, 7, 9), true, ((mkRat (5649) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 239, 226, 23, 0, 2, 232], ⟨areaIndex (0, 1, 6), true, ((mkRat (32199) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 236, 28, 222, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (513523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 227, 225, 223, 235], ⟨areaIndex (1, 4, 9), true, ((mkRat (10507) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [238, 228, 33, 32, 26, 222], ⟨areaIndex (3, 4, 9), true, ((mkRat (165863) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [236, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (183639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 240], ⟨areaIndex (0, 7, 9), true, ((mkRat (13089) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 243, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (29107) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 245, 242], ⟨areaIndex (1, 6, 7), true, ((mkRat (79471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [244, 237, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (163767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 247, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (188989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [244, 247, 32, 250, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (105097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 249, 32, 238], ⟨areaIndex (3, 4, 9), true, ((mkRat (16587) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 239, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (57103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 246, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (327831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 230, 33, 246, 233], ⟨areaIndex (7, 8, 9), true, ((mkRat (125249) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 234, 10, 231], ⟨areaIndex (3, 6, 8), true, ((mkRat (134141) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 255, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (161953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [247, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (800691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [248, 241, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (412937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 246], ⟨areaIndex (0, 4, 9), false, ((mkRat (96593) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [256, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (320141) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 251, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (291097) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 255], ⟨areaIndex (4, 7, 8), true, ((mkRat (311249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 245, 261, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (155249) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 245, 261, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (480889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [242, 256, 20, 16, 262, 26, 263], ⟨areaIndex (4, 6, 7), true, ((mkRat (367713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [242, 256, 20, 16, 22, 254, 255], ⟨areaIndex (6, 7, 9), true, ((mkRat (17671) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 266, 253, 23, 0, 2, 259], ⟨areaIndex (0, 1, 6), true, ((mkRat (80523) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 263, 28, 249, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (513199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 254, 252, 250, 262], ⟨areaIndex (1, 4, 9), true, ((mkRat (21021) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [265, 255, 33, 32, 26, 249], ⟨areaIndex (3, 4, 9), true, ((mkRat (33177) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [263, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (183809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 267], ⟨areaIndex (0, 7, 9), true, ((mkRat (40921) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 270, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (58221) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 272, 269], ⟨areaIndex (1, 6, 7), true, ((mkRat (159073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [271, 264, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (163783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 274, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (75603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [271, 274, 32, 277, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (105117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [26, 33, 276, 32, 265], ⟨areaIndex (3, 4, 9), true, ((mkRat (2592) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 266, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (45697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 273, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (327941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 257, 33, 273, 260], ⟨areaIndex (7, 8, 9), true, ((mkRat (125409) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 261, 10, 258], ⟨areaIndex (3, 6, 8), true, ((mkRat (134161) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 282, 63, 29, 64, 33, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (324097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [274, 41, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (50041) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [275, 268, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (413119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [32, 41, 273], ⟨areaIndex (0, 4, 9), false, ((mkRat (241411) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [283, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (320161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 278, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (291117) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 282], ⟨areaIndex (4, 7, 8), true, ((mkRat (311409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [43, 28, 272, 288, 1, 64], ⟨areaIndex (0, 3, 8), true, ((mkRat (62103) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 272, 288, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (480871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [269, 283, 20, 16, 289, 26, 290], ⟨areaIndex (4, 6, 7), true, ((mkRat (367803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [269, 283, 20, 16, 22, 281, 282], ⟨areaIndex (6, 7, 9), true, ((mkRat (17681) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 293, 280, 23, 0, 2, 286], ⟨areaIndex (0, 1, 6), true, ((mkRat (161073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [47, 290, 28, 276, 42, 43], ⟨areaIndex (1, 3, 8), false, ((mkRat (25651) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [47, 32, 281, 279, 277, 289], ⟨areaIndex (1, 4, 9), true, ((mkRat (657) 6250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [292, 282, 33, 32, 26, 276], ⟨areaIndex (3, 4, 9), true, ((mkRat (82947) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (121588785561) 200000000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (21143282489) 40000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (20164) 15625)⟩, [290, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (5747) 31250))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 294], ⟨areaIndex (0, 7, 9), true, ((mkRat (40931) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [32, 297, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (3639) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [17, 20, 16, 299, 296], ⟨areaIndex (1, 6, 7), true, ((mkRat (31829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [298, 291, 29, 7, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (16379) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [26, 2, 301, 7, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (37803) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [298, 301, 32, 304, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (841) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [24, 10, 293, 83, 41], ⟨areaIndex (2, 6, 7), true, ((mkRat (57131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [26, 10, 293, 64, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (74719) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 300, 32, 64, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (328003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [32, 284, 33, 300, 287], ⟨areaIndex (7, 8, 9), true, ((mkRat (125499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [16, 13, 20, 64, 288, 10, 285], ⟨areaIndex (3, 6, 8), true, ((mkRat (134169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [304, 37, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (159731) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [302, 295, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (206609) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [310, 16, 20], ⟨areaIndex (1, 3, 8), true, ((mkRat (320169) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [32, 305, 22], ⟨areaIndex (1, 4, 7), true, ((mkRat (2329) 8000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 33, 309], ⟨areaIndex (4, 7, 8), true, ((mkRat (311499) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [311], ⟨areaIndex (0, 2, 4), false, ((mkRat (159731) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [43, 28, 299, 313, 45, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (15027) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [296, 310, 20, 16, 314, 26, 315], ⟨areaIndex (4, 6, 7), true, ((mkRat (367851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [46, 318, 306, 23, 0, 2, 312], ⟨areaIndex (0, 1, 6), true, ((mkRat (2517) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [317, 309, 33, 32, 26, 303], ⟨areaIndex (3, 4, 9), true, ((mkRat (82949) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 316 (0, 2, 4) true, [((mkRat (159731) 200000), []), (-1, [1])]⟩,
    ⟨.endpoint 311 (0, 1, 3) false, [((mkRat (159731) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 26 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 304 (1, 3, 4) true, [((mkRat (62197) 100000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 314 (1, 4, 7) false, [((mkRat (-2329) 8000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 307 (3, 6, 7) false, [((mkRat (-74719) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 318 (4, 6, 7) true, [((mkRat (-367851) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 319 (0, 1, 6) false, [((mkRat (-2517) 15625), []), (1, [0, 6])]⟩,
    ⟨.endpoint 315 (4, 7, 8) false, [((mkRat (-311499) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 303 (3, 4, 8) false, [((mkRat (-116379) 100000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 308 (3, 7, 9) true, [((mkRat (-328003) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 320 (3, 4, 9) false, [((mkRat (-582949) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 16 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 20 (1, 6, 8) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 22 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 23 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 313 (1, 3, 8) true, [((mkRat (-320169) 1000000), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 300 (0, 7, 9) true, [((mkRat (-40931) 125000), []), (1, [8, 13]), (-1, [9, 12])]⟩],
    [⟨0, 1, false, ((mkRat (159731) 200000))⟩,
    ⟨1, 0, false, ((mkRat (159731) 200000))⟩,
    ⟨2, 3, true, ((mkRat (23289) 200000))⟩,
    ⟨3, 2, false, ((mkRat (214537) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (111921) 125000))⟩,
    ⟨3, 9, true, ((mkRat (89449) 100000))⟩,
    ⟨4, 0, false, ((mkRat (191889) 250000))⟩,
    ⟨5, 0, false, ((mkRat (684413) 1000000))⟩,
    ⟨6, 6, false, ((mkRat (580689) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (58367) 100000))⟩,
    ⟨8, 6, true, ((mkRat (117683) 500000))⟩,
    ⟨9, 11, false, ((mkRat (647449) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (649893) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (49957) 125000))⟩,
    ⟨11, 12, false, ((mkRat (31593) 50000))⟩,
    ⟨12, 13, false, ((mkRat (111843) 125000))⟩,
    ⟨13, 12, true, ((mkRat (407023) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (668019) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (137137) 250000))⟩,
    ⟨15, 6, true, ((mkRat (15339) 62500))⟩,
    ⟨16, 7, true, ((mkRat (342717) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (285223) 500000))⟩,
    ⟨18, 13, true, ((mkRat (706523) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (85031) 250000))⟩,
    ⟨20, 11, true, ((mkRat (115431) 250000))⟩,
    ⟨21, 1, false, ((mkRat (684413) 1000000))⟩,
    ⟨22, 1, true, ((mkRat (433491) 1000000))⟩,
    ⟨22, 2, true, ((mkRat (67941) 500000))⟩,
    ⟨2, 3, true, ((mkRat (67941) 500000))⟩,
    ⟨3, 2, false, ((mkRat (196869) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (196869) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (939013) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (939013) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (336343) 500000))⟩,
    ⟨23, 10, false, ((mkRat (111547) 125000))⟩,
    ⟨9, 11, false, ((mkRat (319759) 500000))⟩,
    ⟨10, 10, true, ((mkRat (685909) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (620419) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (111547) 125000))⟩,
    ⟨13, 12, true, ((mkRat (435491) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (88431) 125000))⟩,
    ⟨14, 6, false, ((mkRat (63557) 125000))⟩,
    ⟨14, 7, true, ((mkRat (20619) 50000))⟩,
    ⟨17, 7, false, ((mkRat (555829) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (369701) 500000))⟩,
    ⟨19, 6, true, ((mkRat (361071) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (4867) 10000))⟩,
    ⟨24, 12, false, ((mkRat (601619) 1000000))⟩,
    ⟨21, 0, true, ((mkRat (433491) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (336343) 500000))⟩,
    ⟨22, 1, true, ((mkRat (94479) 200000))⟩,
    ⟨22, 2, true, ((mkRat (138251) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (94479) 200000))⟩,
    ⟨2, 3, true, ((mkRat (138251) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (97331) 500000))⟩,
    ⟨3, 3, false, ((mkRat (97331) 500000))⟩,
    ⟨3, 8, true, ((mkRat (943589) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (943589) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (33561) 50000))⟩,
    ⟨23, 10, false, ((mkRat (11151) 12500))⟩,
    ⟨9, 11, false, ((mkRat (638527) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (68979) 100000))⟩,
    ⟨12, 13, false, ((mkRat (11151) 12500))⟩,
    ⟨13, 12, true, ((mkRat (109671) 250000))⟩,
    ⟨14, 6, false, ((mkRat (490499) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (216851) 500000))⟩,
    ⟨17, 7, false, ((mkRat (553737) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (7721) 10000))⟩,
    ⟨19, 6, true, ((mkRat (380367) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (6181) 12500))⟩,
    ⟨24, 12, false, ((mkRat (149597) 250000))⟩,
    ⟨21, 1, false, ((mkRat (33561) 50000))⟩],
    [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (380367) 1000000), (mkRat (490499) 1000000)), ((mkRat (216851) 500000), (mkRat (553737) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (68979) 100000), (mkRat (11151) 12500)), ((mkRat (6181) 12500), (mkRat (638527) 1000000)), ((mkRat (109671) 250000), (mkRat (149597) 250000)), ((mkRat (7721) 10000), (mkRat (11151) 12500))]⟩⟩

def mmpm_node_rmmpppppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-169110241831) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-2005162019) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-81952074393) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-136287724053) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-282746528563) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-1656437019) 6250000000)),
    .box (0, 7, 8) false ((mkRat (-1235125631) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-1301570669) 10000000000)),
    .box (0, 8, 9) true ((mkRat (-37624991131) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-107611581) 320000000)),
    .box (1, 2, 9) true ((mkRat (-2138179263) 6250000000)),
    .box (1, 3, 8) true ((mkRat (-7599247141) 50000000000)),
    .box (1, 3, 9) true ((mkRat (-38742296209) 125000000000)),
    .box (1, 6, 9) true ((mkRat (-65323815039) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-7944645463) 50000000000)),
    .box (1, 8, 9) true ((mkRat (-20981977803) 250000000000)),
    .box (2, 4, 8) false ((mkRat (-1588864999) 6250000000)),
    .box (2, 4, 9) false ((mkRat (-677072159) 5000000000)),
    .box (2, 6, 7) false ((mkRat (-46563445047) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-41362376741) 500000000000)),
    .box (2, 6, 9) false ((mkRat (34817244327) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-1189079437) 5000000000)),
    .box (2, 8, 9) true ((mkRat (-1258796609) 25000000000)),
    .box (3, 6, 8) false ((mkRat (-10342228767) 250000000000)),
    .box (3, 6, 9) false ((mkRat (-89727759773) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-68063039797) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (-20738368743) 500000000000)),
    .box (6, 7, 8) false ((mkRat (171415763) 62500000000)),
    .box (6, 7, 9) true ((mkRat (-25692140063) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (-34369872323) 1000000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (8926281441) 40000000000))),
    (.floor (0, 1, 3) false, ((mkRat (94479) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (35936693793) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (94479) 200000))),
    (.floor (0, 2, 6) true, ((mkRat (20487865629) 100000000000))),
    (.floor (0, 2, 7) true, ((mkRat (89149345131) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (240526676439) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (748927) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (2005162019) 6250000000))),
    (.floor (0, 4, 6) false, ((mkRat (136287724053) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (775346451) 3125000000))),
    (.floor (1, 3, 4) true, ((mkRat (197332310029) 500000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (361021943331) 500000000000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 8) false, ((mkRat (231308996143) 1000000000000))),
    (.floor (1, 4, 9) false, ((mkRat (506187381) 5000000000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 7, 8) false, ((mkRat (7944645463) 50000000000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (197332310029) 500000000000))),
    (.floor (2, 3, 7) true, ((mkRat (12311610953) 50000000000))),
    (.floor (2, 3, 9) true, ((mkRat (16495008427) 62500000000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (361021943331) 500000000000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (3266525691) 25000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (33561) 50000))),
    (.cap (0, 1, 8) false .box, ((mkRat (374238711) 625000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (980886660999) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (869547877161) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (207857874579) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (869547877161) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (116667585573) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (9260158427) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (861749) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (362668109) 781250000))),
    (.cap (1, 4, 7) false .box, ((mkRat (231230979153) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (231230979153) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (861749) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (742611339001) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (84528097661) 250000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (303522647533) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (120928375421) 250000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (5445391931) 12500000000)))], #[⟨.relation (.fan (1, 4, 7) 9), [38, 22, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (287237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [19, 23, 18, 24, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (35297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [33, 36, 34, 35, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (15131) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [31, 60, 38, 16, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (29943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [33, 39, 62, 38, 59], ⟨areaIndex (3, 4, 9), true, ((mkRat (180459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 15, 38, 9, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (302773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [36, 21, 39, 20, 56], ⟨areaIndex (1, 8, 9), true, ((mkRat (140363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [28, 39, 31, 36, 57], ⟨areaIndex (2, 8, 9), true, ((mkRat (166351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [65, 39, 36, 38, 57], ⟨areaIndex (7, 8, 9), true, ((mkRat (24253) 200000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 8 9), [39, 4, 67, 8, 31, 10, 46], ⟨areaIndex (2, 4, 8), true, ((mkRat (77639) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 14, 23, 9, 20, 12, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (38827) 250000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 6 9), [29, 66, 32, 21, 31, 23, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (51867) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 69, 40, 5, 14, 29, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (23633) 250000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [17, 40, 33, 23, 60, 70, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (33851) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 1 3 4), [1, 37, 17, 14, 2, 35, 44], ⟨areaIndex (1, 7, 8), true, ((mkRat (90301) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 6 8), [18, 68, 70, 25, 23, 65, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (23213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [61, 3, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (28073) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 8, 45], ⟨areaIndex (0, 4, 7), true, ((mkRat (393279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [33, 8, 47], ⟨areaIndex (0, 3, 7), true, ((mkRat (393279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [64, 8, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (155567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 13, 75], ⟨areaIndex (0, 7, 9), true, ((mkRat (60413) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [70, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (85327) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 63, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (76443) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 32, 71], ⟨areaIndex (2, 4, 9), true, ((mkRat (144867) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 68], ⟨areaIndex (4, 7, 8), true, ((mkRat (61453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [43, 23, 72, 3, 77, 82, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (380893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [43, 23, 72, 3, 79, 63, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (65553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 85, 12, 11, 4, 26, 27], ⟨areaIndex (2, 3, 6), true, ((mkRat (173297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 85, 12, 11, 7, 30], ⟨areaIndex (2, 6, 7), true, ((mkRat (272477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 80, 79, 7, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (149249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [47, 38, 80, 79, 8, 55], ⟨areaIndex (3, 4, 9), false, ((mkRat (302319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [47, 38, 80, 79, 78, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (162603) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 74, 81, 1, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (90627) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 74, 81, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (26141) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [51, 70, 23, 18, 19, 74], ⟨areaIndex (1, 6, 7), true, ((mkRat (90417) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [51, 70, 23, 18, 82, 33, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (383847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [51, 70, 23, 18, 25, 91, 68], ⟨areaIndex (6, 7, 9), true, ((mkRat (72591) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [54, 95, 88, 29, 0, 2, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (189413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 95, 88, 29, 5, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (295303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 89, 83, 4, 44, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (827559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 89, 83, 16, 82], ⟨areaIndex (1, 4, 9), true, ((mkRat (129581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 89, 83, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (4627) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [101, 68, 36, 35, 87, 88, 32], ⟨areaIndex (2, 6, 8), true, ((mkRat (75059) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [101, 68, 36, 35, 33, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (175761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [93, 68, 39, 38, 33, 103], ⟨areaIndex (3, 4, 9), true, ((mkRat (12087) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (57) 100), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 8) false), ((mkRat (6517066941) 20000000000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (293773789) 625000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (93522519013) 200000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (346921) 250000)⟩, [84, 52], ⟨areaIndex (1, 7, 8), true, ((mkRat (40973) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [94, 97, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (463247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 96], ⟨areaIndex (0, 7, 9), true, ((mkRat (165591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 100, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (315581) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 88, 95], ⟨areaIndex (2, 4, 7), true, ((mkRat (187331) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 102, 73], ⟨areaIndex (2, 4, 8), true, ((mkRat (412373) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 32, 86], ⟨areaIndex (2, 4, 9), true, ((mkRat (158553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 77, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (453381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [19, 23, 18, 105, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (37139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [104, 92, 36, 8, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (96417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [109, 2, 108, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (50317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 2, 108, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (423397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [111, 77, 38, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (170209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [111, 108, 38, 115, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (71639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [109, 12, 95, 112, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (280279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 107, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (69689) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [120, 39, 36, 38, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (67899) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 14, 23, 78, 81, 12, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (33831) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 110, 40, 5, 14, 29, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (1319) 12500))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 7), [2, 119, 108, 6, 106, 29, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (153877) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 7), [116, 40, 33, 23, 108, 122, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (36507) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 121, 77, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (372943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [113, 97, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (117027) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [122, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (71031) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 118, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (164639) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 119, 95], ⟨areaIndex (2, 4, 7), true, ((mkRat (378563) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 121], ⟨areaIndex (4, 7, 8), true, ((mkRat (160899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [43, 23, 123, 97, 77, 129, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (3953) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 132, 12, 98, 4, 26, 27], ⟨areaIndex (2, 3, 6), true, ((mkRat (88651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 132, 12, 98, 112, 130], ⟨areaIndex (2, 6, 7), true, ((mkRat (57417) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 107, 117, 112, 130], ⟨areaIndex (2, 7, 9), true, ((mkRat (168427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [47, 38, 107, 117, 8, 55], ⟨areaIndex (3, 4, 9), false, ((mkRat (277453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [48, 102, 23, 124, 118, 111, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (141667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 105, 128, 1, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (375147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 105, 128, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (101581) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [51, 122, 23, 18, 129, 33, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (399089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [51, 122, 23, 18, 25, 120, 121], ⟨areaIndex (6, 7, 9), true, ((mkRat (152749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [54, 140, 134, 29, 0, 2, 127], ⟨areaIndex (0, 1, 6), true, ((mkRat (193759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 140, 134, 29, 5, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (151829) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 135, 111, 4, 44, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (824023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [54, 38, 135, 111, 112, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (203401) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 135, 111, 115, 129], ⟨areaIndex (1, 4, 9), true, ((mkRat (74159) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 135, 111, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (54889) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [55, 131, 35, 114, 44, 45], ⟨areaIndex (0, 3, 8), false, ((mkRat (21077) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 131, 35, 114, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (3637) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [147, 121, 36, 35, 133, 134, 32], ⟨areaIndex (2, 6, 8), true, ((mkRat (10011) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [139, 121, 39, 38, 33, 114], ⟨areaIndex (3, 4, 9), true, ((mkRat (202979) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 8, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (57) 100), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 8) false), ((mkRat (6517066941) 20000000000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 7, 8) false .box), ((mkRat (293773789) 625000000))⟩, ⟨.seed (.cost (1, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 8) false .box), ((mkRat (93522519013) 200000000000))⟩⟩) ⟨areaIndex (4, 7, 8), areaIndex (1, 4, 7), areaIndex (1, 7, 8), (mkRat (346921) 250000)⟩, [131, 52], ⟨areaIndex (1, 7, 8), true, ((mkRat (42911) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [113, 142, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (236227) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [140, 143, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (795747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 140, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (377459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 141], ⟨areaIndex (0, 7, 9), true, ((mkRat (338749) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 146, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (167159) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 134, 140], ⟨areaIndex (2, 4, 7), true, ((mkRat (389587) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 150, 125], ⟨areaIndex (2, 4, 8), true, ((mkRat (435711) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 32, 137], ⟨areaIndex (2, 4, 9), true, ((mkRat (327667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 154, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (113563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [78, 126, 148, 145, 144], ⟨areaIndex (0, 7, 8), true, ((mkRat (19171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [19, 23, 18, 152, 149], ⟨areaIndex (1, 6, 7), true, ((mkRat (95797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [151, 138, 36, 8, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (200993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [158, 2, 157, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (264957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 2, 157, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (444129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 7⟩), [140, 2, 157, 143, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (159431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 154, 140, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (6093) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [54, 155, 29, 154, 140], ⟨areaIndex (0, 2, 4), false, ((mkRat (629611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [160, 154, 38, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (353551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [140, 8, 55, 155, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (29803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [160, 157, 38, 165, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (155713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [158, 12, 140, 161, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (145909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 156, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (70897) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [174, 39, 36, 38, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (149993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [165, 12, 29, 153, 167, 161, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (81077) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 162, 23, 78, 128, 12, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (171469) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [26, 12, 171, 161, 29, 78, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (18861) 100000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 159, 40, 5, 162, 29, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (108347) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [164, 32, 39, 178, 36, 29, 136], ⟨areaIndex (2, 6, 8), true, ((mkRat (40441) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 175, 154, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (98121) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [166, 44, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (667419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [157, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (665891) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [163, 142, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (478353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [4, 169, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (85099) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [140, 168, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (796739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 47, 156], ⟨areaIndex (0, 4, 9), false, ((mkRat (437799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [145, 181, 175], ⟨areaIndex (0, 7, 8), true, ((mkRat (5427) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [177, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (357469) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 172, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (341713) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 173, 140], ⟨areaIndex (2, 4, 7), true, ((mkRat (783907) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 175], ⟨areaIndex (4, 7, 8), true, ((mkRat (335993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [43, 23, 179, 142, 186, 190, 192], ⟨areaIndex (4, 6, 7), true, ((mkRat (102147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 193, 12, 168, 161, 191], ⟨areaIndex (2, 6, 7), true, ((mkRat (148643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 156, 170, 161, 191], ⟨areaIndex (2, 7, 9), true, ((mkRat (353969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [47, 38, 156, 170, 8, 55], ⟨areaIndex (3, 4, 9), false, ((mkRat (27099) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 8, false⟩, [145, 141, 13, 12, 188, 181], ⟨areaIndex (0, 6, 8), true, ((mkRat (120743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [48, 180, 23, 176, 172, 160, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (147803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 35, 152, 189, 182, 183], ⟨areaIndex (0, 1, 8), false, ((mkRat (297379) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 152, 189, 1, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (377259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 152, 189, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (40433) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [149, 177, 23, 18, 190, 33, 192], ⟨areaIndex (4, 6, 7), true, ((mkRat (82277) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [149, 177, 23, 18, 25, 174, 175], ⟨areaIndex (6, 7, 9), true, ((mkRat (158149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [54, 202, 194, 29, 0, 2, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (98361) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 202, 194, 29, 5, 186], ⟨areaIndex (0, 4, 6), true, ((mkRat (311497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [54, 202, 194, 29, 54], ⟨areaIndex (2, 6, 7), false, ((mkRat (89341) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 195, 160, 4, 44, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (411329) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [54, 38, 195, 160, 161, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (396051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 195, 160, 165, 190], ⟨areaIndex (1, 4, 9), true, ((mkRat (6341) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 195, 160, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (430011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, true⟩, [55, 192, 35, 164, 44, 45], ⟨areaIndex (0, 3, 8), false, ((mkRat (63369) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 192, 35, 164, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (438153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 7, true⟩, [210, 175, 36, 35, 210], ⟨areaIndex (3, 7, 8), false, ((mkRat (93509) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [201, 175, 39, 38, 33, 164], ⟨areaIndex (3, 4, 9), true, ((mkRat (205857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [163, 204, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (120329) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [23, 204, 197], ⟨areaIndex (0, 1, 8), true, ((mkRat (82093) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [202, 205, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (407941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 202, 12], ⟨areaIndex (0, 4, 6), false, ((mkRat (365163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 203], ⟨areaIndex (0, 7, 9), true, ((mkRat (344149) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 209, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (13781) 40000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 194, 202], ⟨areaIndex (2, 4, 7), true, ((mkRat (801671) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 32, 198], ⟨areaIndex (2, 4, 9), true, ((mkRat (333803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 217, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (456161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [188, 13, 181, 12, 208], ⟨areaIndex (0, 6, 8), true, ((mkRat (124021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [214, 200, 36, 8, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (203167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [221, 2, 220, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (68227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [33, 2, 220, 8, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (227711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 217, 202, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (313563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [54, 218, 29, 217, 202], ⟨areaIndex (0, 2, 4), false, ((mkRat (580483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [222, 217, 38, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (367017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [202, 8, 55, 218, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (71659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [29, 220, 202, 226, 54], ⟨areaIndex (1, 4, 6), true, ((mkRat (167463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [222, 220, 38, 226, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (32581) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 203, 32, 202, 206], ⟨areaIndex (4, 6, 9), true, ((mkRat (74107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [221, 12, 202, 223, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (301551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [33, 12, 202, 78, 47], ⟨areaIndex (3, 6, 7), true, ((mkRat (446347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [192, 78, 213, 47, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (136891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 219, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (179397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 181, 39, 219, 187], ⟨areaIndex (7, 8, 9), true, ((mkRat (489) 3125))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [226, 12, 29, 215, 232, 223, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (42129) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 237, 23, 78, 189, 12, 183], ⟨areaIndex (3, 6, 8), true, ((mkRat (11181) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [185, 12, 231, 223, 29, 78, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (40963) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [78, 23, 35, 204, 237, 18, 211], ⟨areaIndex (1, 6, 7), true, ((mkRat (102747) 500000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 8 9), [225, 32, 39, 242, 36, 29, 196], ⟨areaIndex (2, 6, 8), true, ((mkRat (17193) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 7 8), [215, 39, 237, 233, 216, 38, 187], ⟨areaIndex (1, 7, 8), true, ((mkRat (120187) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 239, 217, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (40341) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [227, 44, 41], ⟨areaIndex (0, 1, 3), false, ((mkRat (328063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [220, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (163921) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [243, 204, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (30951) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [4, 229, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (474623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [202, 228, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (204487) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 47, 219], ⟨areaIndex (0, 4, 9), false, ((mkRat (432399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [208, 246, 239], ⟨areaIndex (0, 7, 8), true, ((mkRat (163839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [236, 18, 243], ⟨areaIndex (1, 3, 7), true, ((mkRat (744841) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [241, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (11403) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 233, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (69781) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [250, 54, 33], ⟨areaIndex (2, 3, 7), true, ((mkRat (153437) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 235, 202], ⟨areaIndex (2, 4, 7), true, ((mkRat (50371) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 32, 234], ⟨areaIndex (2, 4, 9), true, ((mkRat (167107) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 239], ⟨areaIndex (4, 7, 8), true, ((mkRat (4281) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [199, 23, 224, 204, 251, 256, 260], ⟨areaIndex (4, 6, 7), true, ((mkRat (209083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 261, 12, 228, 41, 248], ⟨areaIndex (0, 1, 6), false, ((mkRat (284213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 3, false⟩, [47, 261, 12, 228, 4, 250, 257], ⟨areaIndex (2, 3, 6), true, ((mkRat (210939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 261, 12, 228, 223, 258], ⟨areaIndex (2, 6, 7), true, ((mkRat (76391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [47, 261, 12, 228, 78, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (1414) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, true⟩, [47, 261, 12, 228, 253, 260], ⟨areaIndex (6, 7, 8), true, ((mkRat (115419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 219, 230, 223, 258], ⟨areaIndex (2, 7, 9), true, ((mkRat (4597) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [48, 244, 23, 240, 233, 259, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (152059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 35, 245, 255, 247, 248], ⟨areaIndex (0, 1, 8), false, ((mkRat (58513) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 245, 255, 1, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (192019) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 245, 255, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (397929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 7, true⟩, [212, 241, 23, 18, 254, 245], ⟨areaIndex (1, 6, 7), true, ((mkRat (52279) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 4, 7, true⟩, [212, 241, 23, 18, 256, 33, 260], ⟨areaIndex (4, 6, 7), true, ((mkRat (83943) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [212, 241, 23, 18, 25, 238, 239], ⟨areaIndex (6, 7, 9), true, ((mkRat (162889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [54, 273, 264, 29, 0, 2, 249], ⟨areaIndex (0, 1, 6), true, ((mkRat (999) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, true⟩, [54, 273, 264, 29, 4, 44, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (89167) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 273, 264, 29, 5, 251], ⟨areaIndex (0, 4, 6), true, ((mkRat (318353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [54, 273, 264, 29, 54], ⟨areaIndex (2, 6, 7), false, ((mkRat (174517) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 267, 259, 4, 44, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (205453) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [54, 38, 267, 259, 223, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (389239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 267, 259, 226, 256], ⟨areaIndex (1, 4, 9), true, ((mkRat (5149) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 267, 259, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (42437) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 260, 35, 225, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (689) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [282, 239, 36, 35, 263, 264, 32], ⟨areaIndex (2, 6, 8), true, ((mkRat (183071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [271, 239, 39, 38, 33, 225], ⟨areaIndex (3, 4, 9), true, ((mkRat (52419) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [272, 275, 12], ⟨areaIndex (0, 1, 7), true, ((mkRat (125479) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [273, 277, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (207767) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 274], ⟨areaIndex (0, 7, 9), true, ((mkRat (348889) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [283, 18, 23], ⟨areaIndex (3, 6, 8), false, ((mkRat (1957) 8000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 281, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (21923) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 264, 273], ⟨areaIndex (2, 4, 7), true, ((mkRat (818279) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 32, 268], ⟨areaIndex (2, 4, 9), true, ((mkRat (338059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 287, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (457601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [253, 13, 246, 12, 280], ⟨areaIndex (0, 6, 8), true, ((mkRat (135531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [285, 270, 36, 8, 279], ⟨areaIndex (3, 4, 8), true, ((mkRat (206859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [291, 2, 290, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (69519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 7⟩), [273, 2, 290, 277, 47], ⟨areaIndex (1, 4, 6), true, ((mkRat (17331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 287, 273, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (39971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [292, 287, 38, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (377003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [292, 290, 38, 296, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (83807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [265, 23, 18, 266, 289], ⟨areaIndex (1, 6, 7), true, ((mkRat (2159) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 274, 32, 273, 278], ⟨areaIndex (4, 6, 9), true, ((mkRat (77617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [260, 286, 290, 253, 47], ⟨areaIndex (1, 7, 8), true, ((mkRat (10551) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [291, 12, 273, 293, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (38549) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 288, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (362577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 246, 39, 288, 252], ⟨areaIndex (7, 8, 9), true, ((mkRat (161803) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [296, 12, 29, 286, 297, 293, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (87313) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 253, 23, 78, 255, 12, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (46639) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [301, 5, 12, 296, 286, 29, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (202529) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 306, 287, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (25763) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 276, 262], ⟨areaIndex (0, 1, 3), false, ((mkRat (79631) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [290, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (649441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [273, 298, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (832483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 47, 288], ⟨areaIndex (0, 4, 9), false, ((mkRat (427659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [280, 310, 306], ⟨areaIndex (0, 7, 8), true, ((mkRat (46193) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [308, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (93139) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 300, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (176807) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 304, 273], ⟨areaIndex (2, 4, 7), true, ((mkRat (821107) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 32, 302], ⟨areaIndex (2, 4, 9), true, ((mkRat (170617) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 306], ⟨areaIndex (4, 7, 8), true, ((mkRat (347803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [269, 23, 294, 309, 313, 317, 320], ⟨areaIndex (4, 6, 7), true, ((mkRat (426183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 321, 12, 298, 41, 312], ⟨areaIndex (0, 1, 6), false, ((mkRat (275653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 321, 12, 298, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (70073) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 321, 12, 298, 293, 318], ⟨areaIndex (2, 6, 7), true, ((mkRat (156049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [47, 321, 12, 298, 78, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (114933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, true⟩, [47, 321, 12, 298, 315, 320], ⟨areaIndex (6, 7, 8), true, ((mkRat (63879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 288, 299, 293, 318], ⟨areaIndex (2, 7, 9), true, ((mkRat (189197) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 4, 9, true⟩, [48, 284, 23, 307, 300, 319, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (155991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 35, 303, 316, 311, 312], ⟨areaIndex (0, 1, 8), false, ((mkRat (14389) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 303, 316, 1, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (391029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 303, 316, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (12229) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [283, 308, 23, 18, 25, 305, 306], ⟨areaIndex (6, 7, 9), true, ((mkRat (83039) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, true⟩, [54, 321, 324, 29, 4, 44, 45], ⟨areaIndex (0, 3, 6), false, ((mkRat (17511) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 321, 324, 29, 5, 313], ⟨areaIndex (0, 4, 6), true, ((mkRat (323467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [54, 321, 324, 29, 54], ⟨areaIndex (2, 6, 7), false, ((mkRat (171283) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 3, 7, true⟩, [54, 321, 324, 29, 53, 55], ⟨areaIndex (3, 6, 7), false, ((mkRat (6549) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 327, 319, 4, 44, 45], ⟨areaIndex (0, 3, 9), false, ((mkRat (164181) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [54, 38, 327, 319, 5, 313], ⟨areaIndex (0, 4, 9), true, ((mkRat (190313) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [54, 38, 327, 319, 293, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (191) 500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 327, 319, 296, 317], ⟨areaIndex (1, 4, 9), true, ((mkRat (170033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 327, 319, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (5229) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 320, 35, 295, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (6632) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [341, 306, 36, 35, 8, 313, 338], ⟨areaIndex (0, 4, 8), true, ((mkRat (352997) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [331, 306, 39, 38, 33, 295], ⟨areaIndex (3, 4, 9), true, ((mkRat (214091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [321, 334, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (16853) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 334, 12], ⟨areaIndex (4, 6, 7), false, ((mkRat (453081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 332], ⟨areaIndex (0, 7, 9), true, ((mkRat (176039) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [342, 18, 23], ⟨areaIndex (3, 6, 8), false, ((mkRat (14903) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 340, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (356033) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 324, 321], ⟨areaIndex (2, 4, 7), true, ((mkRat (831281) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 32, 328], ⟨areaIndex (2, 4, 9), true, ((mkRat (341991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 345, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (458699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 12, 78, 334, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (197747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [315, 13, 310, 12, 339], ⟨areaIndex (0, 6, 8), true, ((mkRat (72669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [344, 330, 36, 8, 337], ⟨areaIndex (3, 4, 8), true, ((mkRat (6593) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [350, 2, 349, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (282327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 345, 321, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (81141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [54, 323, 29, 345, 321], ⟨areaIndex (0, 2, 4), false, ((mkRat (131141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [351, 345, 38, 5, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (24087) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [351, 349, 38, 356, 54], ⟨areaIndex (1, 4, 9), true, ((mkRat (85881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [325, 23, 18, 326, 348], ⟨areaIndex (1, 6, 7), true, ((mkRat (114567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 332, 32, 321, 335], ⟨areaIndex (4, 6, 9), true, ((mkRat (160787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [350, 12, 321, 352, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (78431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 347, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (365123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 310, 39, 347, 314], ⟨areaIndex (7, 8, 9), true, ((mkRat (166203) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [348, 41, 342, 323, 23, 8, 343], ⟨areaIndex (1, 3, 6), false, ((mkRat (25607) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 315, 23, 78, 316, 12, 312], ⟨areaIndex (3, 6, 8), true, ((mkRat (48111) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 315, 23, 78, 316, 12, 348], ⟨areaIndex (0, 1, 7), true, ((mkRat (104829) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [361, 5, 12, 356, 368, 29, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (212641) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 6 8), [369, 320, 23, 345, 354, 349, 346], ⟨areaIndex (0, 1, 8), true, ((mkRat (225201) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 7 8), [368, 39, 315, 360, 370, 38, 314], ⟨areaIndex (1, 7, 8), true, ((mkRat (143069) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 365, 345, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (419359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 333, 322], ⟨areaIndex (0, 1, 3), false, ((mkRat (155107) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [366, 353, 369], ⟨areaIndex (0, 1, 3), true, ((mkRat (4801) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [349, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (40261) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [4, 358, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (265271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [336, 333, 12], ⟨areaIndex (0, 3, 7), false, ((mkRat (173739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [321, 357, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (843747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 47, 347], ⟨areaIndex (0, 4, 9), false, ((mkRat (42447) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [339, 372, 365], ⟨areaIndex (0, 7, 8), true, ((mkRat (101781) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [367, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (94611) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 360, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (178881) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 363, 321], ⟨areaIndex (2, 4, 7), true, ((mkRat (832907) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 32, 362], ⟨areaIndex (2, 4, 9), true, ((mkRat (346787) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 365], ⟨areaIndex (4, 7, 8), true, ((mkRat (352203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [329, 23, 354, 369, 378, 382, 385], ⟨areaIndex (4, 6, 7), true, ((mkRat (433031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [47, 386, 12, 357, 41, 375], ⟨areaIndex (0, 1, 6), false, ((mkRat (134229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 386, 12, 357, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (343517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 386, 12, 357, 352, 383], ⟨areaIndex (2, 6, 7), true, ((mkRat (317511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [47, 386, 12, 357, 78, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (465927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, true⟩, [47, 386, 12, 357, 380, 385], ⟨areaIndex (6, 7, 8), true, ((mkRat (139041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 347, 359, 352, 383], ⟨areaIndex (2, 7, 9), true, ((mkRat (386301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 35, 371, 381, 373, 375], ⟨areaIndex (0, 1, 8), false, ((mkRat (141693) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, false⟩, [50, 35, 371, 381, 374, 78], ⟨areaIndex (0, 3, 8), true, ((mkRat (79447) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [50, 35, 371, 381, 52, 55], ⟨areaIndex (4, 7, 8), false, ((mkRat (193127) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [342, 367, 23, 18, 25, 364, 365], ⟨areaIndex (6, 7, 9), true, ((mkRat (168663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, true⟩, [54, 386, 389, 29, 4, 44, 377], ⟨areaIndex (0, 3, 6), false, ((mkRat (429149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 386, 389, 29, 5, 378], ⟨areaIndex (0, 4, 6), true, ((mkRat (82109) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [54, 386, 389, 29, 54], ⟨areaIndex (2, 6, 7), false, ((mkRat (167859) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, true⟩, [54, 38, 392, 384, 4, 44, 377], ⟨areaIndex (0, 3, 9), false, ((mkRat (163969) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 7, true⟩, [54, 38, 392, 384, 352, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (188139) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 392, 384, 356, 382], ⟨areaIndex (1, 4, 9), true, ((mkRat (4361) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 392, 384, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (82707) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 385, 35, 355, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (209671) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [403, 365, 36, 35, 376, 383, 384], ⟨areaIndex (2, 4, 8), true, ((mkRat (529963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [395, 365, 39, 38, 33, 355], ⟨areaIndex (3, 4, 9), true, ((mkRat (108947) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [386, 398, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (854467) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 398, 12], ⟨areaIndex (4, 6, 7), false, ((mkRat (28007) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 396], ⟨areaIndex (0, 7, 9), true, ((mkRat (354663) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [404, 18, 23], ⟨areaIndex (3, 6, 8), false, ((mkRat (116671) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 402, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (9011) 25000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 389, 386], ⟨areaIndex (2, 4, 7), true, ((mkRat (421771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 407, 5, 78, 44], ⟨areaIndex (0, 2, 7), true, ((mkRat (22991) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 7⟩), [5, 12, 413, 398, 47], ⟨areaIndex (0, 2, 6), true, ((mkRat (224201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [406, 394, 36, 8, 400], ⟨areaIndex (3, 4, 8), true, ((mkRat (26839) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [412, 2, 411, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (286033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 407, 386, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (329593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [54, 388, 29, 407, 386], ⟨areaIndex (0, 2, 4), false, ((mkRat (500103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [390, 23, 18, 391, 410], ⟨areaIndex (1, 6, 7), true, ((mkRat (120557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 396, 32, 386, 399], ⟨areaIndex (4, 6, 9), true, ((mkRat (4167) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [412, 12, 386, 413, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (159603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [33, 409, 38, 78, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (183593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 372, 39, 409, 379], ⟨areaIndex (7, 8, 9), true, ((mkRat (33917) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 380, 23, 78, 381, 12, 375], ⟨areaIndex (3, 6, 8), true, ((mkRat (9879) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [18, 380, 23, 78, 381, 12, 410], ⟨areaIndex (0, 1, 7), true, ((mkRat (10909) 20000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [419, 5, 12, 416, 425, 29, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (221907) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 405, 391, 5, 380, 29, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (155381) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 4 7), [2, 421, 411, 414, 425, 29, 47], ⟨areaIndex (1, 2, 6), true, ((mkRat (185411) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [407, 32, 38, 414, 409, 29, 399], ⟨areaIndex (0, 4, 9), true, ((mkRat (198529) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 7 9), [411, 32, 38, 428, 25, 29, 399], ⟨areaIndex (1, 4, 9), true, ((mkRat (176973) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 6 8), [426, 385, 23, 407, 427, 411, 408], ⟨areaIndex (0, 1, 8), true, ((mkRat (476727) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 1 7 8), [425, 39, 380, 430, 431, 38, 379], ⟨areaIndex (1, 7, 8), true, ((mkRat (154413) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [44, 399, 4, 386, 376, 12, 5], ⟨areaIndex (3, 6, 7), false, ((mkRat (7928) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 423, 407, 36, 78, 39, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (425221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 397, 387], ⟨areaIndex (0, 1, 3), false, ((mkRat (604607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [411, 47, 41], ⟨areaIndex (0, 1, 7), false, ((mkRat (639769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [4, 418, 8], ⟨areaIndex (2, 3, 4), true, ((mkRat (555003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [433, 397, 12], ⟨areaIndex (0, 3, 7), false, ((mkRat (843541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [386, 417, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (106953) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [38, 47, 409], ⟨areaIndex (0, 4, 9), false, ((mkRat (84377) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [401, 434, 423], ⟨areaIndex (0, 7, 8), true, ((mkRat (6829) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [424, 18, 23], ⟨areaIndex (1, 3, 8), true, ((mkRat (19179) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 430, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (362973) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [29, 421, 386], ⟨areaIndex (2, 4, 7), true, ((mkRat (845237) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 32, 420], ⟨areaIndex (2, 4, 9), true, ((mkRat (8817) 25000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 423], ⟨areaIndex (4, 7, 8), true, ((mkRat (71117) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [393, 23, 427, 426, 439, 443, 446], ⟨areaIndex (4, 6, 7), true, ((mkRat (21983) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [47, 447, 12, 417, 47], ⟨areaIndex (0, 4, 6), false, ((mkRat (42111) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 2, 7, false⟩, [47, 447, 12, 417, 413, 444], ⟨areaIndex (2, 6, 7), true, ((mkRat (322893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [47, 447, 12, 417, 78, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (471923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 7, 8, true⟩, [47, 447, 12, 417, 441, 446], ⟨areaIndex (6, 7, 8), true, ((mkRat (74261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [47, 38, 409, 429, 413, 444], ⟨areaIndex (2, 7, 9), true, ((mkRat (196963) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [50, 35, 432, 442, 435, 436], ⟨areaIndex (0, 1, 8), false, ((mkRat (893) 1600))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 7, 9, false⟩, [404, 424, 23, 18, 25, 422, 423], ⟨areaIndex (6, 7, 9), true, ((mkRat (21349) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, true⟩, [54, 447, 449, 29, 4, 44, 438], ⟨areaIndex (0, 3, 6), false, ((mkRat (418173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [54, 447, 449, 29, 5, 439], ⟨areaIndex (0, 4, 6), true, ((mkRat (41669) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 7, true⟩, [54, 447, 449, 29, 54], ⟨areaIndex (2, 6, 7), false, ((mkRat (329089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [54, 38, 452, 445, 5, 439], ⟨areaIndex (0, 4, 9), true, ((mkRat (200577) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 4, true⟩, [54, 38, 452, 445, 416, 443], ⟨areaIndex (1, 4, 9), true, ((mkRat (179419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [54, 38, 452, 445, 53, 55], ⟨areaIndex (3, 7, 9), false, ((mkRat (51057) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, true⟩, [55, 446, 35, 415, 49, 50], ⟨areaIndex (1, 3, 8), false, ((mkRat (415417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [460, 423, 36, 35, 8, 439, 458], ⟨areaIndex (0, 4, 8), true, ((mkRat (73753) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [460, 423, 36, 35, 437, 444, 445], ⟨areaIndex (2, 4, 8), true, ((mkRat (54883) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [8, 455, 448], ⟨areaIndex (3, 4, 6), true, ((mkRat (41409) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [447, 456, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (216503) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [47, 456, 12], ⟨areaIndex (4, 6, 7), false, ((mkRat (110799) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 454], ⟨areaIndex (0, 7, 9), true, ((mkRat (44599) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [461, 18, 23], ⟨areaIndex (3, 6, 8), false, ((mkRat (229417) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [38, 459, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (365419) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 449, 447], ⟨areaIndex (2, 4, 7), true, ((mkRat (855553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 12, 78, 456, 47], ⟨areaIndex (0, 3, 6), true, ((mkRat (101109) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [462, 12, 456, 441, 47], ⟨areaIndex (0, 6, 8), true, ((mkRat (32531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [470, 2, 469, 5, 47], ⟨areaIndex (1, 2, 4), true, ((mkRat (145011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [29, 8, 464, 5, 448], ⟨areaIndex (2, 3, 4), true, ((mkRat (6949) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [29, 465, 447, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (334473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [29, 469, 447, 473, 54], ⟨areaIndex (1, 4, 6), true, ((mkRat (187403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [18, 472, 23, 471, 468], ⟨areaIndex (0, 1, 6), true, ((mkRat (57471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [450, 23, 18, 451, 468], ⟨areaIndex (1, 6, 7), true, ((mkRat (251513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 6⟩), [469, 12, 478, 465, 466], ⟨areaIndex (0, 1, 7), true, ((mkRat (568139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [38, 434, 39, 467, 440], ⟨areaIndex (7, 8, 9), true, ((mkRat (86193) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 476, 474, 477, 5, 18, 44], ⟨areaIndex (1, 2, 6), true, ((mkRat (48211) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 7), [478, 5, 12, 473, 479, 29, 54], ⟨areaIndex (0, 1, 6), true, ((mkRat (230487) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [12, 463, 451, 5, 441, 29, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (16423) 100000))⟩⟩,
    ⟨.relation (.six 2 6 1 4 7 9), [469, 32, 38, 481, 25, 29, 457], ⟨areaIndex (1, 4, 9), true, ((mkRat (36809) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [447, 475, 12], ⟨areaIndex (0, 4, 7), true, ((mkRat (867133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [47, 475, 12], ⟨areaIndex (4, 6, 7), false, ((mkRat (17683) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [38, 484, 25], ⟨areaIndex (1, 4, 7), true, ((mkRat (74009) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [38, 39, 480], ⟨areaIndex (4, 7, 8), true, ((mkRat (179193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 7, true⟩, [453, 23, 483, 482, 485, 487, 488], ⟨areaIndex (4, 6, 7), true, ((mkRat (111647) 250000))⟩⟩]⟩, .interval 489 486⟩

def mmpm_node_rmmpppppmStage0Input : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]

def mmpm_node_rmmpppppmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmpppppmStage0SignData1 : List SignStep := (mmpm_node_rmmpppppmStage0.signs.drop 0).take 8
def mmpm_node_rmmpppppmStage0Facts1 : List SFact := mmpm_node_rmmpppppmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmStage0Facts0
theorem mmpm_node_rmmpppppmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts0 mmpm_node_rmmpppppmStage0SignData1 = some mmpm_node_rmmpppppmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0SignData2 : List SignStep := (mmpm_node_rmmpppppmStage0.signs.drop 8).take 8
def mmpm_node_rmmpppppmStage0Facts2 : List SFact := mmpm_node_rmmpppppmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmStage0Facts1
theorem mmpm_node_rmmpppppmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts1 mmpm_node_rmmpppppmStage0SignData2 = some mmpm_node_rmmpppppmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0SignData3 : List SignStep := (mmpm_node_rmmpppppmStage0.signs.drop 16).take 8
def mmpm_node_rmmpppppmStage0Facts3 : List SFact := mmpm_node_rmmpppppmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmStage0Facts2
theorem mmpm_node_rmmpppppmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts2 mmpm_node_rmmpppppmStage0SignData3 = some mmpm_node_rmmpppppmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0SignData4 : List SignStep := (mmpm_node_rmmpppppmStage0.signs.drop 24).take 5
def mmpm_node_rmmpppppmStage0Facts4 : List SFact := mmpm_node_rmmpppppmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmStage0Facts3
theorem mmpm_node_rmmpppppmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts3 mmpm_node_rmmpppppmStage0SignData4 = some mmpm_node_rmmpppppmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts0 mmpm_node_rmmpppppmStage0.signs = some mmpm_node_rmmpppppmStage0Facts4 := by
  let chunks := mmpm_node_rmmpppppmStage0SignData1 ++ (mmpm_node_rmmpppppmStage0SignData2 ++ (mmpm_node_rmmpppppmStage0SignData3 ++ (mmpm_node_rmmpppppmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmpppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts0 steps = some mmpm_node_rmmpppppmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppppmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmpppppmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmpppppmStage0Signs3_checked (mmpm_node_rmmpppppmStage0Signs4_checked))))

theorem mmpm_node_rmmpppppmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds6_checked :
    (listSlice mmpm_node_rmmpppppmStage0.area.seeds (48,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Seeds_checked : mmpm_node_rmmpppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppppmStage0Seeds0_checked, mmpm_node_rmmpppppmStage0Seeds1_checked, mmpm_node_rmmpppppmStage0Seeds2_checked, mmpm_node_rmmpppppmStage0Seeds3_checked, mmpm_node_rmmpppppmStage0Seeds4_checked, mmpm_node_rmmpppppmStage0Seeds5_checked, mmpm_node_rmmpppppmStage0Seeds6_checked]

def mmpm_node_rmmpppppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (176960724889) 1000000000000))⟩,
    ⟨13, true, ((mkRat (420667) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (420667) 1000000))⟩,
    ⟨27, true, ((mkRat (7470625253) 20000000000))⟩,
    ⟨34, true, ((mkRat (951124960071) 1000000000000))⟩,
    ⟨37, true, ((mkRat (666873) 1000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (37714188661) 200000000000))⟩,
    ⟨17, false, ((mkRat (170593) 200000))⟩,
    ⟨18, false, ((mkRat (152787014439) 200000000000))⟩,
    ⟨34, false, ((mkRat (988113113271) 1000000000000))⟩,
    ⟨37, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨38, false, ((mkRat (121028399561) 200000000000))⟩,
    ⟨39, false, ((mkRat (854551547857) 1000000000000))⟩,
    ⟨47, false, ((mkRat (18063789507) 20000000000))⟩,
    ⟨134, false, ((mkRat (16205735907) 25000000000))⟩,
    ⟨137, false, ((mkRat (890973) 1000000))⟩,
    ⟨138, false, ((mkRat (13249023793) 25000000000))⟩,
    ⟨147, false, ((mkRat (528386536359) 1000000000000))⟩,
    ⟨247, false, ((mkRat (890973) 1000000))⟩,
    ⟨347, false, ((mkRat (793832886729) 1000000000000))⟩,
    ⟨379, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨478, false, ((mkRat (555335452143) 1000000000000))⟩,
    ⟨49, false, ((mkRat (53119) 100000))⟩,
    ⟨167, true, ((mkRat (69053) 500000))⟩,
    ⟨348, true, ((mkRat (32949) 250000))⟩,
    ⟨124, true, ((mkRat (100703) 500000))⟩,
    ⟨134, true, ((mkRat (365267) 1000000))⟩,
    ⟨46, true, ((mkRat (204167) 1000000))⟩,
    ⟨349, true, ((mkRat (138293) 1000000))⟩,
    ⟨789, true, ((mkRat (97693) 1000000))⟩,
    ⟨368, true, ((mkRat (113269) 1000000))⟩,
    ⟨16, true, ((mkRat (125217) 1000000))⟩,
    ⟨679, true, ((mkRat (104593) 1000000))⟩,
    ⟨178, true, ((mkRat (161909) 1000000))⟩,
    ⟨17, false, ((mkRat (812761) 1000000))⟩,
    ⟨47, true, ((mkRat (148387) 200000))⟩,
    ⟨37, true, ((mkRat (148387) 200000))⟩,
    ⟨49, true, ((mkRat (117433) 500000))⟩,
    ⟨79, true, ((mkRat (290593) 1000000))⟩,
    ⟨138, true, ((mkRat (299269) 1000000))⟩,
    ⟨478, true, ((mkRat (283693) 1000000))⟩,
    ⟨467, true, ((mkRat (168063) 500000))⟩,
    ⟨267, true, ((mkRat (210471) 1000000))⟩,
    ⟨379, true, ((mkRat (74921) 250000))⟩,
    ⟨789, true, ((mkRat (100851) 1000000))⟩,
    ⟨38, true, ((mkRat (293117) 1000000))⟩,
    ⟨478, false, ((mkRat (99897) 200000))⟩,
    ⟨467, true, ((mkRat (352649) 1000000))⟩,
    ⟨679, true, ((mkRat (130647) 1000000))⟩,
    ⟨16, true, ((mkRat (155513) 1000000))⟩,
    ⟨348, true, ((mkRat (139381) 1000000))⟩,
    ⟨349, true, ((mkRat (4849) 31250))⟩,
    ⟨178, true, ((mkRat (10471) 62500))⟩,
    ⟨79, true, ((mkRat (316647) 1000000))⟩,
    ⟨478, true, ((mkRat (286851) 1000000))⟩,
    ⟨27, true, ((mkRat (96423) 250000))⟩,
    ⟨348, true, ((mkRat (156733) 1000000))⟩,
    ⟨49, true, ((mkRat (5129) 20000))⟩,
    ⟨149, true, ((mkRat (97327) 1000000))⟩,
    ⟨349, true, ((mkRat (158399) 1000000))⟩,
    ⟨267, true, ((mkRat (55513) 250000))⟩,
    ⟨379, true, ((mkRat (319703) 1000000))⟩,
    ⟨789, true, ((mkRat (55071) 500000))⟩,
    ⟨368, true, ((mkRat (129781) 1000000))⟩,
    ⟨167, true, ((mkRat (76107) 500000))⟩,
    ⟨89, true, ((mkRat (61161) 200000))⟩,
    ⟨17, true, ((mkRat (400727) 1000000))⟩,
    ⟨49, false, ((mkRat (493543) 1000000))⟩,
    ⟨138, true, ((mkRat (315781) 1000000))⟩,
    ⟨147, true, ((mkRat (283327) 1000000))⟩,
    ⟨478, true, ((mkRat (148071) 500000))⟩,
    ⟨789, true, ((mkRat (113399) 1000000))⟩,
    ⟨38, true, ((mkRat (306867) 1000000))⟩,
    ⟨478, false, ((mkRat (242387) 500000))⟩,
    ⟨467, true, ((mkRat (178821) 500000))⟩,
    ⟨679, true, ((mkRat (68181) 500000))⟩,
    ⟨16, true, ((mkRat (79411) 500000))⟩,
    ⟨38, false, ((mkRat (75341) 125000))⟩,
    ⟨149, true, ((mkRat (49663) 500000))⟩,
    ⟨349, true, ((mkRat (81603) 500000))⟩,
    ⟨178, true, ((mkRat (21861) 125000))⟩,
    ⟨79, true, ((mkRat (161181) 500000))⟩,
    ⟨147, true, ((mkRat (142663) 500000))⟩,
    ⟨348, true, ((mkRat (40529) 250000))⟩,
    ⟨134, true, ((mkRat (371929) 1000000))⟩,
    ⟨149, true, ((mkRat (102233) 1000000))⟩,
    ⟨349, true, ((mkRat (82119) 500000))⟩,
    ⟨267, true, ((mkRat (44837) 200000))⟩,
    ⟨379, true, ((mkRat (162047) 500000))⟩,
    ⟨789, true, ((mkRat (118367) 1000000))⟩,
    ⟨368, true, ((mkRat (13167) 100000))⟩,
    ⟨167, true, ((mkRat (30667) 200000))⟩,
    ⟨89, true, ((mkRat (15783) 50000))⟩,
    ⟨17, false, ((mkRat (161287) 200000))⟩,
    ⟨17, true, ((mkRat (405157) 1000000))⟩,
    ⟨49, false, ((mkRat (121957) 250000))⟩,
    ⟨138, true, ((mkRat (31767) 100000))⟩,
    ⟨147, true, ((mkRat (288233) 1000000))⟩,
    ⟨478, true, ((mkRat (304367) 1000000))⟩,
    ⟨38, true, ((mkRat (7711) 25000))⟩,
    ⟨478, false, ((mkRat (483091) 1000000))⟩,
    ⟨467, true, ((mkRat (36227) 100000))⟩,
    ⟨679, true, ((mkRat (34501) 250000))⟩,
    ⟨16, true, ((mkRat (159721) 1000000))⟩,
    ⟨38, false, ((mkRat (295957) 500000))⟩,
    ⟨138, false, ((mkRat (520923) 1000000))⟩,
    ⟨149, true, ((mkRat (20641) 200000))⟩,
    ⟨349, true, ((mkRat (164811) 1000000))⟩,
    ⟨178, true, ((mkRat (35949) 200000))⟩,
    ⟨79, true, ((mkRat (81001) 250000))⟩,
    ⟨147, true, ((mkRat (57841) 200000))⟩,
    ⟨348, true, ((mkRat (40749) 250000))⟩,
    ⟨134, true, ((mkRat (188007) 500000))⟩,
    ⟨149, true, ((mkRat (52047) 500000))⟩,
    ⟨349, true, ((mkRat (8249) 50000))⟩,
    ⟨267, true, ((mkRat (226161) 1000000))⟩,
    ⟨379, true, ((mkRat (81339) 250000))⟩,
    ⟨789, true, ((mkRat (60973) 500000))⟩,
    ⟨368, true, ((mkRat (132921) 1000000))⟩,
    ⟨167, true, ((mkRat (156277) 1000000))⟩,
    ⟨89, true, ((mkRat (79987) 250000))⟩,
    ⟨17, false, ((mkRat (200639) 250000))⟩,
    ⟨17, true, ((mkRat (204499) 500000))⟩,
    ⟨49, false, ((mkRat (243093) 500000))⟩,
    ⟨138, true, ((mkRat (318921) 1000000))⟩,
    ⟨147, true, ((mkRat (145047) 500000))⟩,
    ⟨478, true, ((mkRat (153973) 500000))⟩,
    ⟨38, true, ((mkRat (154741) 500000))⟩,
    ⟨478, false, ((mkRat (60247) 125000))⟩,
    ⟨467, true, ((mkRat (36539) 100000))⟩,
    ⟨679, true, ((mkRat (2793) 20000))⟩,
    ⟨16, true, ((mkRat (5013) 31250))⟩,
    ⟨38, false, ((mkRat (117473) 200000))⟩,
    ⟨138, false, ((mkRat (258453) 500000))⟩,
    ⟨149, true, ((mkRat (5217) 50000))⟩,
    ⟨349, true, ((mkRat (82681) 500000))⟩,
    ⟨178, true, ((mkRat (181859) 1000000))⟩,
    ⟨79, true, ((mkRat (6513) 20000))⟩,
    ⟨147, true, ((mkRat (14517) 50000))⟩,
    ⟨348, true, ((mkRat (163397) 1000000))⟩,
    ⟨134, true, ((mkRat (377209) 1000000))⟩,
    ⟨149, true, ((mkRat (104671) 1000000))⟩,
    ⟨349, true, ((mkRat (165439) 1000000))⟩,
    ⟨267, true, ((mkRat (227493) 1000000))⟩,
    ⟨379, true, ((mkRat (326621) 1000000))⟩,
    ⟨789, true, ((mkRat (123493) 1000000))⟩,
    ⟨368, true, ((mkRat (33427) 250000))⟩,
    ⟨167, true, ((mkRat (78799) 500000))⟩,
    ⟨89, true, ((mkRat (160901) 500000))⟩,
    ⟨17, false, ((mkRat (801421) 1000000))⟩,
    ⟨17, true, ((mkRat (205507) 500000))⟩,
    ⟨49, false, ((mkRat (24227) 50000))⟩,
    ⟨138, true, ((mkRat (79927) 250000))⟩,
    ⟨147, true, ((mkRat (290671) 1000000))⟩,
    ⟨478, true, ((mkRat (309493) 1000000))⟩,
    ⟨38, true, ((mkRat (155069) 500000))⟩,
    ⟨478, false, ((mkRat (19251) 40000))⟩,
    ⟨467, true, ((mkRat (183311) 500000))⟩,
    ⟨679, true, ((mkRat (70259) 500000))⟩,
    ⟨16, true, ((mkRat (80371) 500000))⟩,
    ⟨138, false, ((mkRat (51517) 100000))⟩,
    ⟨149, true, ((mkRat (1637) 15625))⟩,
    ⟨349, true, ((mkRat (2071) 12500))⟩,
    ⟨178, true, ((mkRat (45693) 250000))⟩,
    ⟨79, true, ((mkRat (163259) 500000))⟩,
    ⟨147, true, ((mkRat (18173) 62500))⟩,
    ⟨167, true, ((mkRat (158277) 1000000))⟩,
    ⟨348, true, ((mkRat (163639) 1000000))⟩,
    ⟨134, true, ((mkRat (18883) 50000))⟩,
    ⟨149, true, ((mkRat (104929) 1000000))⟩,
    ⟨349, true, ((mkRat (165727) 1000000))⟩,
    ⟨267, true, ((mkRat (228019) 1000000))⟩,
    ⟨379, true, ((mkRat (40911) 125000))⟩,
    ⟨789, true, ((mkRat (24887) 200000))⟩,
    ⟨368, true, ((mkRat (133989) 1000000))⟩,
    ⟨89, true, ((mkRat (32293) 100000))⟩,
    ⟨17, false, ((mkRat (800993) 1000000))⟩,
    ⟨17, true, ((mkRat (412019) 1000000))⟩,
    ⟨49, false, ((mkRat (60459) 125000))⟩,
    ⟨138, true, ((mkRat (319989) 1000000))⟩,
    ⟨147, true, ((mkRat (290929) 1000000))⟩,
    ⟨478, true, ((mkRat (62087) 200000))⟩,
    ⟨38, true, ((mkRat (310371) 1000000))⟩,
    ⟨478, false, ((mkRat (7516) 15625))⟩,
    ⟨467, true, ((mkRat (367213) 1000000))⟩,
    ⟨679, true, ((mkRat (140969) 1000000))⟩,
    ⟨16, true, ((mkRat (160903) 1000000))⟩,
    ⟨138, false, ((mkRat (514113) 1000000))⟩,
    ⟨149, true, ((mkRat (5249) 50000))⟩,
    ⟨349, true, ((mkRat (165813) 1000000))⟩,
    ⟨178, true, ((mkRat (183329) 1000000))⟩,
    ⟨79, true, ((mkRat (326969) 1000000))⟩,
    ⟨147, true, ((mkRat (14549) 50000))⟩,
    ⟨167, true, ((mkRat (158703) 1000000))⟩,
    ⟨348, true, ((mkRat (40933) 250000))⟩,
    ⟨134, true, ((mkRat (377883) 1000000))⟩,
    ⟨149, true, ((mkRat (105049) 1000000))⟩,
    ⟨349, true, ((mkRat (165831) 1000000))⟩,
    ⟨267, true, ((mkRat (14267) 62500))⟩,
    ⟨379, true, ((mkRat (163817) 500000))⟩,
    ⟨789, true, ((mkRat (124961) 1000000))⟩,
    ⟨368, true, ((mkRat (134093) 1000000))⟩,
    ⟨89, true, ((mkRat (323561) 1000000))⟩,
    ⟨17, false, ((mkRat (800781) 1000000))⟩,
    ⟨17, true, ((mkRat (206303) 500000))⟩,
    ⟨49, false, ((mkRat (483221) 1000000))⟩,
    ⟨138, true, ((mkRat (320093) 1000000))⟩,
    ⟨147, true, ((mkRat (291049) 1000000))⟩,
    ⟨478, true, ((mkRat (310961) 1000000))⟩,
    ⟨38, true, ((mkRat (155229) 500000))⟩,
    ⟨478, false, ((mkRat (120233) 250000))⟩,
    ⟨467, true, ((mkRat (183771) 500000))⟩,
    ⟨679, true, ((mkRat (5649) 40000))⟩,
    ⟨16, true, ((mkRat (32199) 200000))⟩,
    ⟨138, false, ((mkRat (513523) 1000000))⟩,
    ⟨149, true, ((mkRat (10507) 100000))⟩,
    ⟨349, true, ((mkRat (165863) 1000000))⟩,
    ⟨178, true, ((mkRat (183639) 1000000))⟩,
    ⟨79, true, ((mkRat (13089) 40000))⟩,
    ⟨147, true, ((mkRat (29107) 100000))⟩,
    ⟨167, true, ((mkRat (79471) 500000))⟩,
    ⟨348, true, ((mkRat (163767) 1000000))⟩,
    ⟨134, true, ((mkRat (188989) 500000))⟩,
    ⟨149, true, ((mkRat (105097) 1000000))⟩,
    ⟨349, true, ((mkRat (16587) 100000))⟩,
    ⟨267, true, ((mkRat (57103) 250000))⟩,
    ⟨379, true, ((mkRat (327831) 1000000))⟩,
    ⟨789, true, ((mkRat (125249) 1000000))⟩,
    ⟨368, true, ((mkRat (134141) 1000000))⟩,
    ⟨89, true, ((mkRat (161953) 500000))⟩,
    ⟨17, false, ((mkRat (800691) 1000000))⟩,
    ⟨17, true, ((mkRat (412937) 1000000))⟩,
    ⟨49, false, ((mkRat (96593) 200000))⟩,
    ⟨138, true, ((mkRat (320141) 1000000))⟩,
    ⟨147, true, ((mkRat (291097) 1000000))⟩,
    ⟨478, true, ((mkRat (311249) 1000000))⟩,
    ⟨38, true, ((mkRat (155249) 500000))⟩,
    ⟨478, false, ((mkRat (480889) 1000000))⟩,
    ⟨467, true, ((mkRat (367713) 1000000))⟩,
    ⟨679, true, ((mkRat (17671) 125000))⟩,
    ⟨16, true, ((mkRat (80523) 500000))⟩,
    ⟨138, false, ((mkRat (513199) 1000000))⟩,
    ⟨149, true, ((mkRat (21021) 200000))⟩,
    ⟨349, true, ((mkRat (33177) 200000))⟩,
    ⟨178, true, ((mkRat (183809) 1000000))⟩,
    ⟨79, true, ((mkRat (40921) 125000))⟩,
    ⟨147, true, ((mkRat (58221) 200000))⟩,
    ⟨167, true, ((mkRat (159073) 1000000))⟩,
    ⟨348, true, ((mkRat (163783) 1000000))⟩,
    ⟨134, true, ((mkRat (75603) 200000))⟩,
    ⟨149, true, ((mkRat (105117) 1000000))⟩,
    ⟨349, true, ((mkRat (2592) 15625))⟩,
    ⟨267, true, ((mkRat (45697) 200000))⟩,
    ⟨379, true, ((mkRat (327941) 1000000))⟩,
    ⟨789, true, ((mkRat (125409) 1000000))⟩,
    ⟨368, true, ((mkRat (134161) 1000000))⟩,
    ⟨89, true, ((mkRat (324097) 1000000))⟩,
    ⟨17, false, ((mkRat (50041) 62500))⟩,
    ⟨17, true, ((mkRat (413119) 1000000))⟩,
    ⟨49, false, ((mkRat (241411) 500000))⟩,
    ⟨138, true, ((mkRat (320161) 1000000))⟩,
    ⟨147, true, ((mkRat (291117) 1000000))⟩,
    ⟨478, true, ((mkRat (311409) 1000000))⟩,
    ⟨38, true, ((mkRat (62103) 200000))⟩,
    ⟨478, false, ((mkRat (480871) 1000000))⟩,
    ⟨467, true, ((mkRat (367803) 1000000))⟩,
    ⟨679, true, ((mkRat (17681) 125000))⟩,
    ⟨16, true, ((mkRat (161073) 1000000))⟩,
    ⟨138, false, ((mkRat (25651) 50000))⟩,
    ⟨149, true, ((mkRat (657) 6250))⟩,
    ⟨349, true, ((mkRat (82947) 500000))⟩,
    ⟨178, true, ((mkRat (5747) 31250))⟩,
    ⟨79, true, ((mkRat (40931) 125000))⟩,
    ⟨147, true, ((mkRat (3639) 12500))⟩,
    ⟨167, true, ((mkRat (31829) 200000))⟩,
    ⟨348, true, ((mkRat (16379) 100000))⟩,
    ⟨134, true, ((mkRat (37803) 100000))⟩,
    ⟨149, true, ((mkRat (841) 8000))⟩,
    ⟨267, true, ((mkRat (57131) 250000))⟩,
    ⟨367, true, ((mkRat (74719) 200000))⟩,
    ⟨379, true, ((mkRat (328003) 1000000))⟩,
    ⟨789, true, ((mkRat (125499) 1000000))⟩,
    ⟨368, true, ((mkRat (134169) 1000000))⟩,
    ⟨13, false, ((mkRat (159731) 200000))⟩,
    ⟨17, true, ((mkRat (206609) 500000))⟩,
    ⟨138, true, ((mkRat (320169) 1000000))⟩,
    ⟨147, true, ((mkRat (2329) 8000))⟩,
    ⟨478, true, ((mkRat (311499) 1000000))⟩,
    ⟨24, false, ((mkRat (159731) 200000))⟩,
    ⟨478, false, ((mkRat (15027) 31250))⟩,
    ⟨467, true, ((mkRat (367851) 1000000))⟩,
    ⟨16, true, ((mkRat (2517) 15625))⟩,
    ⟨349, true, ((mkRat (82949) 500000))⟩]
theorem mmpm_node_rmmpppppmStage0Records_eq : mmpm_node_rmmpppppmStage0Records = mmpm_node_rmmpppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppppmStage0Area0_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area1_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area2_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area3_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area4_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area5_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area6_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area7_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area8_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area9_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area10_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area11_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area12_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area13_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area14_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area15_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area16_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area17_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area18_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area19_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area20_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area21_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area22_checked :
    mmpm_node_rmmpppppmStage0.area.checkSlice .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records (264,7) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Area_checked :
    mmpm_node_rmmpppppmStage0.area.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 7)] mmpm_node_rmmpppppmStage0Records_eq (by decide +kernel) mmpm_node_rmmpppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppppmStage0Area0_checked, mmpm_node_rmmpppppmStage0Area1_checked, mmpm_node_rmmpppppmStage0Area2_checked, mmpm_node_rmmpppppmStage0Area3_checked, mmpm_node_rmmpppppmStage0Area4_checked, mmpm_node_rmmpppppmStage0Area5_checked, mmpm_node_rmmpppppmStage0Area6_checked, mmpm_node_rmmpppppmStage0Area7_checked, mmpm_node_rmmpppppmStage0Area8_checked, mmpm_node_rmmpppppmStage0Area9_checked, mmpm_node_rmmpppppmStage0Area10_checked, mmpm_node_rmmpppppmStage0Area11_checked, mmpm_node_rmmpppppmStage0Area12_checked, mmpm_node_rmmpppppmStage0Area13_checked, mmpm_node_rmmpppppmStage0Area14_checked, mmpm_node_rmmpppppmStage0Area15_checked, mmpm_node_rmmpppppmStage0Area16_checked, mmpm_node_rmmpppppmStage0Area17_checked, mmpm_node_rmmpppppmStage0Area18_checked, mmpm_node_rmmpppppmStage0Area19_checked, mmpm_node_rmmpppppmStage0Area20_checked, mmpm_node_rmmpppppmStage0Area21_checked, mmpm_node_rmmpppppmStage0Area22_checked]

theorem mmpm_node_rmmpppppmStage0Factors0_checked :
    (listSlice mmpm_node_rmmpppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Factors1_checked :
    (listSlice mmpm_node_rmmpppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Factors2_checked :
    (listSlice mmpm_node_rmmpppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Factors3_checked :
    (listSlice mmpm_node_rmmpppppmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Factors_checked : mmpm_node_rmmpppppmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppppmStage0Factors0_checked, mmpm_node_rmmpppppmStage0Factors1_checked, mmpm_node_rmmpppppmStage0Factors2_checked, mmpm_node_rmmpppppmStage0Factors3_checked]

def mmpm_node_rmmpppppmStage0CutData1 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpppppmStage0CutBox1 : Box := [((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (109027) 1000000), (mkRat (214537) 1000000)), ((mkRat (23289) 200000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (111921) 125000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppppmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0CutData1 = some mmpm_node_rmmpppppmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData2 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpppppmStage0CutBox2 : Box := [((mkRat (420667) 1000000), (mkRat (684413) 1000000)), ((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (109027) 1000000), (mkRat (214537) 1000000)), ((mkRat (23289) 200000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (580689) 1000000)), ((mkRat (311019) 1000000), (mkRat (58367) 100000)), ((mkRat (111921) 125000), 1), ((mkRat (89449) 100000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppppmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox1 mmpm_node_rmmpppppmStage0CutData2 = some mmpm_node_rmmpppppmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData3 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpppppmStage0CutBox3 : Box := [((mkRat (420667) 1000000), (mkRat (684413) 1000000)), ((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (109027) 1000000), (mkRat (214537) 1000000)), ((mkRat (23289) 200000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117683) 500000), (mkRat (580689) 1000000)), ((mkRat (311019) 1000000), (mkRat (58367) 100000)), ((mkRat (111921) 125000), 1), ((mkRat (89449) 100000), 1), ((mkRat (649893) 1000000), (mkRat (895623) 1000000)), ((mkRat (49957) 125000), (mkRat (647449) 1000000)), ((mkRat (376709) 1000000), (mkRat (31593) 50000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppppmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox2 mmpm_node_rmmpppppmStage0CutData3 = some mmpm_node_rmmpppppmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData4 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpppppmStage0CutBox4 : Box := [((mkRat (420667) 1000000), (mkRat (684413) 1000000)), ((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (109027) 1000000), (mkRat (214537) 1000000)), ((mkRat (23289) 200000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15339) 62500), (mkRat (137137) 250000)), ((mkRat (311019) 1000000), (mkRat (58367) 100000)), ((mkRat (111921) 125000), 1), ((mkRat (89449) 100000), 1), ((mkRat (649893) 1000000), (mkRat (895623) 1000000)), ((mkRat (49957) 125000), (mkRat (647449) 1000000)), ((mkRat (407023) 1000000), (mkRat (31593) 50000)), ((mkRat (668019) 1000000), (mkRat (111843) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox3 mmpm_node_rmmpppppmStage0CutData4 = some mmpm_node_rmmpppppmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData5 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpppppmStage0CutBox5 : Box := [((mkRat (420667) 1000000), (mkRat (684413) 1000000)), ((mkRat (420667) 1000000), (mkRat (159731) 200000)), ((mkRat (109027) 1000000), (mkRat (214537) 1000000)), ((mkRat (23289) 200000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85031) 250000), (mkRat (137137) 250000)), ((mkRat (342717) 1000000), (mkRat (285223) 500000)), ((mkRat (111921) 125000), 1), ((mkRat (89449) 100000), 1), ((mkRat (649893) 1000000), (mkRat (895623) 1000000)), ((mkRat (115431) 250000), (mkRat (647449) 1000000)), ((mkRat (407023) 1000000), (mkRat (31593) 50000)), ((mkRat (706523) 1000000), (mkRat (111843) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox4 mmpm_node_rmmpppppmStage0CutData5 = some mmpm_node_rmmpppppmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData6 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpppppmStage0CutBox6 : Box := [((mkRat (420667) 1000000), (mkRat (684413) 1000000)), ((mkRat (433491) 1000000), (mkRat (684413) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (67941) 500000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85031) 250000), (mkRat (137137) 250000)), ((mkRat (342717) 1000000), (mkRat (285223) 500000)), ((mkRat (111921) 125000), 1), ((mkRat (89449) 100000), 1), ((mkRat (649893) 1000000), (mkRat (895623) 1000000)), ((mkRat (115431) 250000), (mkRat (647449) 1000000)), ((mkRat (407023) 1000000), (mkRat (31593) 50000)), ((mkRat (706523) 1000000), (mkRat (111843) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox5 mmpm_node_rmmpppppmStage0CutData6 = some mmpm_node_rmmpppppmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData7 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpppppmStage0CutBox7 : Box := [((mkRat (420667) 1000000), (mkRat (336343) 500000)), ((mkRat (433491) 1000000), (mkRat (684413) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85031) 250000), (mkRat (137137) 250000)), ((mkRat (342717) 1000000), (mkRat (285223) 500000)), ((mkRat (939013) 1000000), 1), ((mkRat (939013) 1000000), 1), ((mkRat (649893) 1000000), (mkRat (111547) 125000)), ((mkRat (115431) 250000), (mkRat (647449) 1000000)), ((mkRat (407023) 1000000), (mkRat (31593) 50000)), ((mkRat (706523) 1000000), (mkRat (111843) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox6 mmpm_node_rmmpppppmStage0CutData7 = some mmpm_node_rmmpppppmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData8 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpppppmStage0CutBox8 : Box := [((mkRat (420667) 1000000), (mkRat (336343) 500000)), ((mkRat (433491) 1000000), (mkRat (684413) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85031) 250000), (mkRat (137137) 250000)), ((mkRat (342717) 1000000), (mkRat (285223) 500000)), ((mkRat (939013) 1000000), 1), ((mkRat (939013) 1000000), 1), ((mkRat (685909) 1000000), (mkRat (111547) 125000)), ((mkRat (115431) 250000), (mkRat (319759) 500000)), ((mkRat (435491) 1000000), (mkRat (620419) 1000000)), ((mkRat (706523) 1000000), (mkRat (111547) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox7 mmpm_node_rmmpppppmStage0CutData8 = some mmpm_node_rmmpppppmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData9 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpppppmStage0CutBox9 : Box := [((mkRat (420667) 1000000), (mkRat (336343) 500000)), ((mkRat (433491) 1000000), (mkRat (684413) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85031) 250000), (mkRat (63557) 125000)), ((mkRat (20619) 50000), (mkRat (555829) 1000000)), ((mkRat (939013) 1000000), 1), ((mkRat (939013) 1000000), 1), ((mkRat (685909) 1000000), (mkRat (111547) 125000)), ((mkRat (115431) 250000), (mkRat (319759) 500000)), ((mkRat (435491) 1000000), (mkRat (620419) 1000000)), ((mkRat (369701) 500000), (mkRat (111547) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox8 mmpm_node_rmmpppppmStage0CutData9 = some mmpm_node_rmmpppppmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData10 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpppppmStage0CutBox10 : Box := [((mkRat (433491) 1000000), (mkRat (336343) 500000)), ((mkRat (433491) 1000000), (mkRat (336343) 500000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (67941) 500000), (mkRat (196869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (361071) 1000000), (mkRat (63557) 125000)), ((mkRat (20619) 50000), (mkRat (555829) 1000000)), ((mkRat (939013) 1000000), 1), ((mkRat (939013) 1000000), 1), ((mkRat (685909) 1000000), (mkRat (111547) 125000)), ((mkRat (4867) 10000), (mkRat (319759) 500000)), ((mkRat (435491) 1000000), (mkRat (601619) 1000000)), ((mkRat (369701) 500000), (mkRat (111547) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox9 mmpm_node_rmmpppppmStage0CutData10 = some mmpm_node_rmmpppppmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData11 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpppppmStage0CutBox11 : Box := [((mkRat (94479) 200000), (mkRat (336343) 500000)), ((mkRat (94479) 200000), (mkRat (336343) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (196869) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (361071) 1000000), (mkRat (63557) 125000)), ((mkRat (20619) 50000), (mkRat (555829) 1000000)), ((mkRat (939013) 1000000), 1), ((mkRat (939013) 1000000), 1), ((mkRat (685909) 1000000), (mkRat (111547) 125000)), ((mkRat (4867) 10000), (mkRat (319759) 500000)), ((mkRat (435491) 1000000), (mkRat (601619) 1000000)), ((mkRat (369701) 500000), (mkRat (111547) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox10 mmpm_node_rmmpppppmStage0CutData11 = some mmpm_node_rmmpppppmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData12 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmpppppmStage0CutBox12 : Box := [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (336343) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (361071) 1000000), (mkRat (63557) 125000)), ((mkRat (20619) 50000), (mkRat (555829) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (685909) 1000000), (mkRat (11151) 12500)), ((mkRat (4867) 10000), (mkRat (319759) 500000)), ((mkRat (435491) 1000000), (mkRat (601619) 1000000)), ((mkRat (369701) 500000), (mkRat (111547) 125000))]
theorem mmpm_node_rmmpppppmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox11 mmpm_node_rmmpppppmStage0CutData12 = some mmpm_node_rmmpppppmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData13 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmpppppmStage0CutBox13 : Box := [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (336343) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (361071) 1000000), (mkRat (490499) 1000000)), ((mkRat (20619) 50000), (mkRat (555829) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (68979) 100000), (mkRat (11151) 12500)), ((mkRat (4867) 10000), (mkRat (638527) 1000000)), ((mkRat (109671) 250000), (mkRat (601619) 1000000)), ((mkRat (369701) 500000), (mkRat (11151) 12500))]
theorem mmpm_node_rmmpppppmStage0Cut13_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox12 mmpm_node_rmmpppppmStage0CutData13 = some mmpm_node_rmmpppppmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData14 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmpppppmStage0CutBox14 : Box := [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (336343) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (380367) 1000000), (mkRat (490499) 1000000)), ((mkRat (216851) 500000), (mkRat (553737) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (68979) 100000), (mkRat (11151) 12500)), ((mkRat (6181) 12500), (mkRat (638527) 1000000)), ((mkRat (109671) 250000), (mkRat (601619) 1000000)), ((mkRat (7721) 10000), (mkRat (11151) 12500))]
theorem mmpm_node_rmmpppppmStage0Cut14_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox13 mmpm_node_rmmpppppmStage0CutData14 = some mmpm_node_rmmpppppmStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmpppppmStage0CutData15 : List Cut := (mmpm_node_rmmpppppmStage0.coordinate.updates.drop 70).take 2
def mmpm_node_rmmpppppmStage0CutBox15 : Box := [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (380367) 1000000), (mkRat (490499) 1000000)), ((mkRat (216851) 500000), (mkRat (553737) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (68979) 100000), (mkRat (11151) 12500)), ((mkRat (6181) 12500), (mkRat (638527) 1000000)), ((mkRat (109671) 250000), (mkRat (149597) 250000)), ((mkRat (7721) 10000), (mkRat (11151) 12500))]
theorem mmpm_node_rmmpppppmStage0Cut15_checked : fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0CutBox14 mmpm_node_rmmpppppmStage0CutData15 = some mmpm_node_rmmpppppmStage0CutBox15 := by
  decide +kernel

theorem mmpm_node_rmmpppppmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0.coordinate.updates = some mmpm_node_rmmpppppmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmpppppmStage0CutData1 ++ (mmpm_node_rmmpppppmStage0CutData2 ++ (mmpm_node_rmmpppppmStage0CutData3 ++ (mmpm_node_rmmpppppmStage0CutData4 ++ (mmpm_node_rmmpppppmStage0CutData5 ++ (mmpm_node_rmmpppppmStage0CutData6 ++ (mmpm_node_rmmpppppmStage0CutData7 ++ (mmpm_node_rmmpppppmStage0CutData8 ++ (mmpm_node_rmmpppppmStage0CutData9 ++ (mmpm_node_rmmpppppmStage0CutData10 ++ (mmpm_node_rmmpppppmStage0CutData11 ++ (mmpm_node_rmmpppppmStage0CutData12 ++ (mmpm_node_rmmpppppmStage0CutData13 ++ (mmpm_node_rmmpppppmStage0CutData14 ++ (mmpm_node_rmmpppppmStage0CutData15))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmpppppmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpppppmStage0CutBox15 = mmpm_node_rmmpppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0Input updates = some mmpm_node_rmmpppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmpppppmStage0Cut14_checked (mmpm_node_rmmpppppmStage0Cut15_checked))))))))))))))))

theorem mmpm_node_rmmpppppmStage0Coordinate_checked :
    mmpm_node_rmmpppppmStage0.coordinate.check .mmpm mmpm_node_rmmpppppmStage0Input mmpm_node_rmmpppppmStage0Facts4 mmpm_node_rmmpppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpppppmStage0Factors_checked mmpm_node_rmmpppppmStage0Cuts_checked

theorem mmpm_node_rmmpppppmStage0_checked : mmpm_node_rmmpppppmStage0.check .mmpm mmpm_node_rmmpppppmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpppppmStage0Signs_checked mmpm_node_rmmpppppmStage0Area_checked (mmpm_node_rmmpppppmStage0Records_eq ▸ mmpm_node_rmmpppppmStage0Coordinate_checked)

def mmpm_node_rmmpppppmEndInput : Box := [((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (94479) 200000), (mkRat (33561) 50000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (138251) 1000000), (mkRat (97331) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (380367) 1000000), (mkRat (490499) 1000000)), ((mkRat (216851) 500000), (mkRat (553737) 1000000)), ((mkRat (943589) 1000000), 1), ((mkRat (943589) 1000000), 1), ((mkRat (68979) 100000), (mkRat (11151) 12500)), ((mkRat (6181) 12500), (mkRat (638527) 1000000)), ((mkRat (109671) 250000), (mkRat (149597) 250000)), ((mkRat (7721) 10000), (mkRat (11151) 12500))]

def mmpm_node_rmmpppppmEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmpppppmEndSignData1 : List SignStep := (mmpm_node_rmmpppppmEnd.signs.drop 0).take 8
def mmpm_node_rmmpppppmEndFacts1 : List SFact := mmpm_node_rmmpppppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmEndFacts0
theorem mmpm_node_rmmpppppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts0 mmpm_node_rmmpppppmEndSignData1 = some mmpm_node_rmmpppppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpppppmEndSignData2 : List SignStep := (mmpm_node_rmmpppppmEnd.signs.drop 8).take 8
def mmpm_node_rmmpppppmEndFacts2 : List SFact := mmpm_node_rmmpppppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmEndFacts1
theorem mmpm_node_rmmpppppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts1 mmpm_node_rmmpppppmEndSignData2 = some mmpm_node_rmmpppppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpppppmEndSignData3 : List SignStep := (mmpm_node_rmmpppppmEnd.signs.drop 16).take 8
def mmpm_node_rmmpppppmEndFacts3 : List SFact := mmpm_node_rmmpppppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmEndFacts2
theorem mmpm_node_rmmpppppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts2 mmpm_node_rmmpppppmEndSignData3 = some mmpm_node_rmmpppppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmpppppmEndSignData4 : List SignStep := (mmpm_node_rmmpppppmEnd.signs.drop 24).take 6
def mmpm_node_rmmpppppmEndFacts4 : List SFact := mmpm_node_rmmpppppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppppmEndFacts3
theorem mmpm_node_rmmpppppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts3 mmpm_node_rmmpppppmEndSignData4 = some mmpm_node_rmmpppppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts0 mmpm_node_rmmpppppmEnd.signs = some mmpm_node_rmmpppppmEndFacts4 := by
  let chunks := mmpm_node_rmmpppppmEndSignData1 ++ (mmpm_node_rmmpppppmEndSignData2 ++ (mmpm_node_rmmpppppmEndSignData3 ++ (mmpm_node_rmmpppppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmpppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts0 steps = some mmpm_node_rmmpppppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmpppppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmpppppmEndSigns3_checked (mmpm_node_rmmpppppmEndSigns4_checked))))

theorem mmpm_node_rmmpppppmEndSeeds0_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds1_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds2_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds3_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds4_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds5_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds6_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds7_checked :
    (listSlice mmpm_node_rmmpppppmEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndSeeds_checked : mmpm_node_rmmpppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppppmEndSeeds0_checked, mmpm_node_rmmpppppmEndSeeds1_checked, mmpm_node_rmmpppppmEndSeeds2_checked, mmpm_node_rmmpppppmEndSeeds3_checked, mmpm_node_rmmpppppmEndSeeds4_checked, mmpm_node_rmmpppppmEndSeeds5_checked, mmpm_node_rmmpppppmEndSeeds6_checked, mmpm_node_rmmpppppmEndSeeds7_checked]

def mmpm_node_rmmpppppmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (8926281441) 40000000000))⟩,
    ⟨13, true, ((mkRat (94479) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (35936693793) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (94479) 200000))⟩,
    ⟨26, true, ((mkRat (20487865629) 100000000000))⟩,
    ⟨27, true, ((mkRat (89149345131) 200000000000))⟩,
    ⟨34, true, ((mkRat (240526676439) 250000000000))⟩,
    ⟨37, true, ((mkRat (748927) 1000000))⟩,
    ⟨38, true, ((mkRat (2005162019) 6250000000))⟩,
    ⟨46, true, ((mkRat (136287724053) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (775346451) 3125000000))⟩,
    ⟨134, true, ((mkRat (197332310029) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (361021943331) 500000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (231308996143) 1000000000000))⟩,
    ⟨149, true, ((mkRat (506187381) 5000000000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (7944645463) 50000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (197332310029) 500000000000))⟩,
    ⟨237, true, ((mkRat (12311610953) 50000000000))⟩,
    ⟨239, true, ((mkRat (16495008427) 62500000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (361021943331) 500000000000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (3266525691) 25000000000))⟩,
    ⟨17, false, ((mkRat (33561) 50000))⟩,
    ⟨18, false, ((mkRat (374238711) 625000000))⟩,
    ⟨34, false, ((mkRat (980886660999) 1000000000000))⟩,
    ⟨37, false, ((mkRat (869547877161) 1000000000000))⟩,
    ⟨39, false, ((mkRat (207857874579) 250000000000))⟩,
    ⟨47, false, ((mkRat (869547877161) 1000000000000))⟩,
    ⟨128, false, ((mkRat (116667585573) 200000000000))⟩,
    ⟨134, false, ((mkRat (9260158427) 15625000000))⟩,
    ⟨137, false, ((mkRat (861749) 1000000))⟩,
    ⟨138, false, ((mkRat (362668109) 781250000))⟩,
    ⟨147, false, ((mkRat (231230979153) 500000000000))⟩,
    ⟨237, false, ((mkRat (231230979153) 500000000000))⟩,
    ⟨247, false, ((mkRat (861749) 1000000))⟩,
    ⟨347, false, ((mkRat (742611339001) 1000000000000))⟩,
    ⟨348, false, ((mkRat (84528097661) 250000000000))⟩,
    ⟨349, false, ((mkRat (303522647533) 1000000000000))⟩,
    ⟨379, false, ((mkRat (120928375421) 250000000000))⟩,
    ⟨478, false, ((mkRat (5445391931) 12500000000))⟩,
    ⟨147, true, ((mkRat (287237) 1000000))⟩,
    ⟨167, true, ((mkRat (35297) 200000))⟩,
    ⟨348, true, ((mkRat (15131) 100000))⟩,
    ⟨149, true, ((mkRat (29943) 250000))⟩,
    ⟨349, true, ((mkRat (180459) 1000000))⟩,
    ⟨379, true, ((mkRat (302773) 1000000))⟩,
    ⟨189, true, ((mkRat (140363) 1000000))⟩,
    ⟨289, true, ((mkRat (166351) 1000000))⟩,
    ⟨789, true, ((mkRat (24253) 200000))⟩,
    ⟨248, true, ((mkRat (77639) 250000))⟩,
    ⟨368, true, ((mkRat (38827) 250000))⟩,
    ⟨469, true, ((mkRat (51867) 500000))⟩,
    ⟨68, true, ((mkRat (23633) 250000))⟩,
    ⟨468, true, ((mkRat (33851) 200000))⟩,
    ⟨178, true, ((mkRat (90301) 500000))⟩,
    ⟨679, true, ((mkRat (23213) 200000))⟩,
    ⟨17, true, ((mkRat (28073) 62500))⟩,
    ⟨47, true, ((mkRat (393279) 500000))⟩,
    ⟨37, true, ((mkRat (393279) 500000))⟩,
    ⟨49, true, ((mkRat (155567) 500000))⟩,
    ⟨79, true, ((mkRat (60413) 200000))⟩,
    ⟨138, true, ((mkRat (85327) 250000))⟩,
    ⟨147, true, ((mkRat (76443) 250000))⟩,
    ⟨249, true, ((mkRat (144867) 500000))⟩,
    ⟨478, true, ((mkRat (61453) 200000))⟩,
    ⟨467, true, ((mkRat (380893) 1000000))⟩,
    ⟨469, true, ((mkRat (65553) 500000))⟩,
    ⟨236, true, ((mkRat (173297) 1000000))⟩,
    ⟨267, true, ((mkRat (272477) 1000000))⟩,
    ⟨279, true, ((mkRat (149249) 500000))⟩,
    ⟨349, false, ((mkRat (302319) 1000000))⟩,
    ⟨379, true, ((mkRat (162603) 500000))⟩,
    ⟨38, true, ((mkRat (90627) 250000))⟩,
    ⟨478, false, ((mkRat (26141) 62500))⟩,
    ⟨167, true, ((mkRat (90417) 500000))⟩,
    ⟨467, true, ((mkRat (383847) 1000000))⟩,
    ⟨679, true, ((mkRat (72591) 500000))⟩,
    ⟨16, true, ((mkRat (189413) 1000000))⟩,
    ⟨46, true, ((mkRat (295303) 1000000))⟩,
    ⟨39, false, ((mkRat (827559) 1000000))⟩,
    ⟨149, true, ((mkRat (129581) 1000000))⟩,
    ⟨379, false, ((mkRat (4627) 10000))⟩,
    ⟨268, true, ((mkRat (75059) 500000))⟩,
    ⟨348, true, ((mkRat (175761) 1000000))⟩,
    ⟨349, true, ((mkRat (12087) 62500))⟩,
    ⟨178, true, ((mkRat (40973) 200000))⟩,
    ⟨17, true, ((mkRat (463247) 1000000))⟩,
    ⟨79, true, ((mkRat (165591) 500000))⟩,
    ⟨147, true, ((mkRat (315581) 1000000))⟩,
    ⟨247, true, ((mkRat (187331) 250000))⟩,
    ⟨248, true, ((mkRat (412373) 1000000))⟩,
    ⟨249, true, ((mkRat (158553) 500000))⟩,
    ⟨27, true, ((mkRat (453381) 1000000))⟩,
    ⟨167, true, ((mkRat (37139) 200000))⟩,
    ⟨348, true, ((mkRat (96417) 500000))⟩,
    ⟨124, true, ((mkRat (50317) 200000))⟩,
    ⟨134, true, ((mkRat (423397) 1000000))⟩,
    ⟨49, true, ((mkRat (170209) 500000))⟩,
    ⟨149, true, ((mkRat (71639) 500000))⟩,
    ⟨267, true, ((mkRat (280279) 1000000))⟩,
    ⟨379, true, ((mkRat (69689) 200000))⟩,
    ⟨789, true, ((mkRat (67899) 500000))⟩,
    ⟨368, true, ((mkRat (33831) 200000))⟩,
    ⟨68, true, ((mkRat (1319) 12500))⟩,
    ⟨126, true, ((mkRat (153877) 1000000))⟩,
    ⟨468, true, ((mkRat (36507) 200000))⟩,
    ⟨89, true, ((mkRat (372943) 1000000))⟩,
    ⟨17, true, ((mkRat (117027) 250000))⟩,
    ⟨138, true, ((mkRat (71031) 200000))⟩,
    ⟨147, true, ((mkRat (164639) 500000))⟩,
    ⟨247, true, ((mkRat (378563) 500000))⟩,
    ⟨478, true, ((mkRat (160899) 500000))⟩,
    ⟨467, true, ((mkRat (3953) 10000))⟩,
    ⟨236, true, ((mkRat (88651) 500000))⟩,
    ⟨267, true, ((mkRat (57417) 200000))⟩,
    ⟨279, true, ((mkRat (168427) 500000))⟩,
    ⟨349, false, ((mkRat (277453) 1000000))⟩,
    ⟨469, true, ((mkRat (141667) 1000000))⟩,
    ⟨38, true, ((mkRat (375147) 1000000))⟩,
    ⟨478, false, ((mkRat (101581) 250000))⟩,
    ⟨467, true, ((mkRat (399089) 1000000))⟩,
    ⟨679, true, ((mkRat (152749) 1000000))⟩,
    ⟨16, true, ((mkRat (193759) 1000000))⟩,
    ⟨46, true, ((mkRat (151829) 500000))⟩,
    ⟨39, false, ((mkRat (824023) 1000000))⟩,
    ⟨79, false, ((mkRat (203401) 500000))⟩,
    ⟨149, true, ((mkRat (74159) 500000))⟩,
    ⟨379, false, ((mkRat (54889) 125000))⟩,
    ⟨38, false, ((mkRat (21077) 40000))⟩,
    ⟨138, false, ((mkRat (3637) 8000))⟩,
    ⟨268, true, ((mkRat (10011) 62500))⟩,
    ⟨349, true, ((mkRat (202979) 1000000))⟩,
    ⟨178, true, ((mkRat (42911) 200000))⟩,
    ⟨17, true, ((mkRat (236227) 500000))⟩,
    ⟨47, true, ((mkRat (795747) 1000000))⟩,
    ⟨46, false, ((mkRat (377459) 1000000))⟩,
    ⟨79, true, ((mkRat (338749) 1000000))⟩,
    ⟨147, true, ((mkRat (167159) 500000))⟩,
    ⟨247, true, ((mkRat (389587) 500000))⟩,
    ⟨248, true, ((mkRat (435711) 1000000))⟩,
    ⟨249, true, ((mkRat (327667) 1000000))⟩,
    ⟨27, true, ((mkRat (113563) 250000))⟩,
    ⟨78, true, ((mkRat (19171) 200000))⟩,
    ⟨167, true, ((mkRat (95797) 500000))⟩,
    ⟨348, true, ((mkRat (200993) 1000000))⟩,
    ⟨124, true, ((mkRat (264957) 1000000))⟩,
    ⟨134, true, ((mkRat (444129) 1000000))⟩,
    ⟨146, true, ((mkRat (159431) 1000000))⟩,
    ⟨46, true, ((mkRat (6093) 20000))⟩,
    ⟨24, false, ((mkRat (629611) 1000000))⟩,
    ⟨49, true, ((mkRat (353551) 1000000))⟩,
    ⟨346, true, ((mkRat (29803) 250000))⟩,
    ⟨149, true, ((mkRat (155713) 1000000))⟩,
    ⟨267, true, ((mkRat (145909) 500000))⟩,
    ⟨379, true, ((mkRat (70897) 200000))⟩,
    ⟨789, true, ((mkRat (149993) 1000000))⟩,
    ⟨126, true, ((mkRat (81077) 500000))⟩,
    ⟨368, true, ((mkRat (171469) 1000000))⟩,
    ⟨236, true, ((mkRat (18861) 100000))⟩,
    ⟨68, true, ((mkRat (108347) 1000000))⟩,
    ⟨268, true, ((mkRat (40441) 250000))⟩,
    ⟨89, true, ((mkRat (98121) 250000))⟩,
    ⟨13, false, ((mkRat (667419) 1000000))⟩,
    ⟨17, false, ((mkRat (665891) 1000000))⟩,
    ⟨17, true, ((mkRat (478353) 1000000))⟩,
    ⟨234, true, ((mkRat (85099) 200000))⟩,
    ⟨47, true, ((mkRat (796739) 1000000))⟩,
    ⟨49, false, ((mkRat (437799) 1000000))⟩,
    ⟨78, true, ((mkRat (5427) 40000))⟩,
    ⟨138, true, ((mkRat (357469) 1000000))⟩,
    ⟨147, true, ((mkRat (341713) 1000000))⟩,
    ⟨247, true, ((mkRat (783907) 1000000))⟩,
    ⟨478, true, ((mkRat (335993) 1000000))⟩,
    ⟨467, true, ((mkRat (102147) 250000))⟩,
    ⟨267, true, ((mkRat (148643) 500000))⟩,
    ⟨279, true, ((mkRat (353969) 1000000))⟩,
    ⟨349, false, ((mkRat (27099) 100000))⟩,
    ⟨68, true, ((mkRat (120743) 1000000))⟩,
    ⟨469, true, ((mkRat (147803) 1000000))⟩,
    ⟨18, false, ((mkRat (297379) 500000))⟩,
    ⟨38, true, ((mkRat (377259) 1000000))⟩,
    ⟨478, false, ((mkRat (40433) 100000))⟩,
    ⟨467, true, ((mkRat (82277) 200000))⟩,
    ⟨679, true, ((mkRat (158149) 1000000))⟩,
    ⟨16, true, ((mkRat (98361) 500000))⟩,
    ⟨46, true, ((mkRat (311497) 1000000))⟩,
    ⟨267, false, ((mkRat (89341) 250000))⟩,
    ⟨39, false, ((mkRat (411329) 500000))⟩,
    ⟨79, false, ((mkRat (396051) 1000000))⟩,
    ⟨149, true, ((mkRat (6341) 40000))⟩,
    ⟨379, false, ((mkRat (430011) 1000000))⟩,
    ⟨38, false, ((mkRat (63369) 125000))⟩,
    ⟨138, false, ((mkRat (438153) 1000000))⟩,
    ⟨378, false, ((mkRat (93509) 500000))⟩,
    ⟨349, true, ((mkRat (205857) 1000000))⟩,
    ⟨17, true, ((mkRat (120329) 250000))⟩,
    ⟨18, true, ((mkRat (82093) 200000))⟩,
    ⟨47, true, ((mkRat (407941) 500000))⟩,
    ⟨46, false, ((mkRat (365163) 1000000))⟩,
    ⟨79, true, ((mkRat (344149) 1000000))⟩,
    ⟨147, true, ((mkRat (13781) 40000))⟩,
    ⟨247, true, ((mkRat (801671) 1000000))⟩,
    ⟨249, true, ((mkRat (333803) 1000000))⟩,
    ⟨27, true, ((mkRat (456161) 1000000))⟩,
    ⟨68, true, ((mkRat (124021) 1000000))⟩,
    ⟨348, true, ((mkRat (203167) 1000000))⟩,
    ⟨124, true, ((mkRat (68227) 250000))⟩,
    ⟨134, true, ((mkRat (227711) 500000))⟩,
    ⟨46, true, ((mkRat (313563) 1000000))⟩,
    ⟨24, false, ((mkRat (580483) 1000000))⟩,
    ⟨49, true, ((mkRat (367017) 1000000))⟩,
    ⟨346, true, ((mkRat (71659) 500000))⟩,
    ⟨146, true, ((mkRat (167463) 1000000))⟩,
    ⟨149, true, ((mkRat (32581) 200000))⟩,
    ⟨469, true, ((mkRat (74107) 500000))⟩,
    ⟨267, true, ((mkRat (301551) 1000000))⟩,
    ⟨367, true, ((mkRat (446347) 1000000))⟩,
    ⟨78, true, ((mkRat (136891) 1000000))⟩,
    ⟨379, true, ((mkRat (179397) 500000))⟩,
    ⟨789, true, ((mkRat (489) 3125))⟩,
    ⟨126, true, ((mkRat (42129) 250000))⟩,
    ⟨368, true, ((mkRat (11181) 62500))⟩,
    ⟨236, true, ((mkRat (40963) 200000))⟩,
    ⟨167, true, ((mkRat (102747) 500000))⟩,
    ⟨268, true, ((mkRat (17193) 100000))⟩,
    ⟨178, true, ((mkRat (120187) 500000))⟩,
    ⟨89, true, ((mkRat (40341) 100000))⟩,
    ⟨13, false, ((mkRat (328063) 500000))⟩,
    ⟨17, false, ((mkRat (163921) 250000))⟩,
    ⟨17, true, ((mkRat (30951) 62500))⟩,
    ⟨234, true, ((mkRat (474623) 1000000))⟩,
    ⟨47, true, ((mkRat (204487) 250000))⟩,
    ⟨49, false, ((mkRat (432399) 1000000))⟩,
    ⟨78, true, ((mkRat (163839) 1000000))⟩,
    ⟨137, true, ((mkRat (744841) 1000000))⟩,
    ⟨138, true, ((mkRat (11403) 31250))⟩,
    ⟨147, true, ((mkRat (69781) 200000))⟩,
    ⟨237, true, ((mkRat (153437) 500000))⟩,
    ⟨247, true, ((mkRat (50371) 62500))⟩,
    ⟨249, true, ((mkRat (167107) 500000))⟩,
    ⟨478, true, ((mkRat (4281) 12500))⟩,
    ⟨467, true, ((mkRat (209083) 500000))⟩,
    ⟨16, false, ((mkRat (284213) 1000000))⟩,
    ⟨236, true, ((mkRat (210939) 1000000))⟩,
    ⟨267, true, ((mkRat (76391) 250000))⟩,
    ⟨367, true, ((mkRat (1414) 3125))⟩,
    ⟨678, true, ((mkRat (115419) 1000000))⟩,
    ⟨279, true, ((mkRat (4597) 12500))⟩,
    ⟨469, true, ((mkRat (152059) 1000000))⟩,
    ⟨18, false, ((mkRat (58513) 100000))⟩,
    ⟨38, true, ((mkRat (192019) 500000))⟩,
    ⟨478, false, ((mkRat (397929) 1000000))⟩,
    ⟨167, true, ((mkRat (52279) 250000))⟩,
    ⟨467, true, ((mkRat (83943) 200000))⟩,
    ⟨679, true, ((mkRat (162889) 1000000))⟩,
    ⟨16, true, ((mkRat (999) 5000))⟩,
    ⟨36, false, ((mkRat (89167) 200000))⟩,
    ⟨46, true, ((mkRat (318353) 1000000))⟩,
    ⟨267, false, ((mkRat (174517) 500000))⟩,
    ⟨39, false, ((mkRat (205453) 250000))⟩,
    ⟨79, false, ((mkRat (389239) 1000000))⟩,
    ⟨149, true, ((mkRat (5149) 31250))⟩,
    ⟨379, false, ((mkRat (42437) 100000))⟩,
    ⟨138, false, ((mkRat (689) 1600))⟩,
    ⟨268, true, ((mkRat (183071) 1000000))⟩,
    ⟨349, true, ((mkRat (52419) 250000))⟩,
    ⟨17, true, ((mkRat (125479) 250000))⟩,
    ⟨47, true, ((mkRat (207767) 250000))⟩,
    ⟨79, true, ((mkRat (348889) 1000000))⟩,
    ⟨368, false, ((mkRat (1957) 8000))⟩,
    ⟨147, true, ((mkRat (21923) 62500))⟩,
    ⟨247, true, ((mkRat (818279) 1000000))⟩,
    ⟨249, true, ((mkRat (338059) 1000000))⟩,
    ⟨27, true, ((mkRat (457601) 1000000))⟩,
    ⟨68, true, ((mkRat (135531) 1000000))⟩,
    ⟨348, true, ((mkRat (206859) 1000000))⟩,
    ⟨124, true, ((mkRat (69519) 250000))⟩,
    ⟨146, true, ((mkRat (17331) 100000))⟩,
    ⟨46, true, ((mkRat (39971) 125000))⟩,
    ⟨49, true, ((mkRat (377003) 1000000))⟩,
    ⟨149, true, ((mkRat (83807) 500000))⟩,
    ⟨167, true, ((mkRat (2159) 10000))⟩,
    ⟨469, true, ((mkRat (77617) 500000))⟩,
    ⟨178, true, ((mkRat (10551) 40000))⟩,
    ⟨267, true, ((mkRat (38549) 125000))⟩,
    ⟨379, true, ((mkRat (362577) 1000000))⟩,
    ⟨789, true, ((mkRat (161803) 1000000))⟩,
    ⟨126, true, ((mkRat (87313) 500000))⟩,
    ⟨368, true, ((mkRat (46639) 250000))⟩,
    ⟨16, true, ((mkRat (202529) 1000000))⟩,
    ⟨89, true, ((mkRat (25763) 62500))⟩,
    ⟨13, false, ((mkRat (79631) 125000))⟩,
    ⟨17, false, ((mkRat (649441) 1000000))⟩,
    ⟨47, true, ((mkRat (832483) 1000000))⟩,
    ⟨49, false, ((mkRat (427659) 1000000))⟩,
    ⟨78, true, ((mkRat (46193) 250000))⟩,
    ⟨138, true, ((mkRat (93139) 250000))⟩,
    ⟨147, true, ((mkRat (176807) 500000))⟩,
    ⟨247, true, ((mkRat (821107) 1000000))⟩,
    ⟨249, true, ((mkRat (170617) 500000))⟩,
    ⟨478, true, ((mkRat (347803) 1000000))⟩,
    ⟨467, true, ((mkRat (426183) 1000000))⟩,
    ⟨16, false, ((mkRat (275653) 1000000))⟩,
    ⟨46, false, ((mkRat (70073) 200000))⟩,
    ⟨267, true, ((mkRat (156049) 500000))⟩,
    ⟨367, true, ((mkRat (114933) 250000))⟩,
    ⟨678, true, ((mkRat (63879) 500000))⟩,
    ⟨279, true, ((mkRat (189197) 500000))⟩,
    ⟨469, true, ((mkRat (155991) 1000000))⟩,
    ⟨18, false, ((mkRat (14389) 25000))⟩,
    ⟨38, true, ((mkRat (391029) 1000000))⟩,
    ⟨478, false, ((mkRat (12229) 31250))⟩,
    ⟨679, true, ((mkRat (83039) 500000))⟩,
    ⟨36, false, ((mkRat (17511) 40000))⟩,
    ⟨46, true, ((mkRat (323467) 1000000))⟩,
    ⟨267, false, ((mkRat (171283) 500000))⟩,
    ⟨367, false, ((mkRat (6549) 12500))⟩,
    ⟨39, false, ((mkRat (164181) 200000))⟩,
    ⟨49, true, ((mkRat (190313) 500000))⟩,
    ⟨79, false, ((mkRat (191) 500))⟩,
    ⟨149, true, ((mkRat (170033) 1000000))⟩,
    ⟨379, false, ((mkRat (5229) 12500))⟩,
    ⟨138, false, ((mkRat (6632) 15625))⟩,
    ⟨48, true, ((mkRat (352997) 500000))⟩,
    ⟨349, true, ((mkRat (214091) 1000000))⟩,
    ⟨47, true, ((mkRat (16853) 20000))⟩,
    ⟨467, false, ((mkRat (453081) 1000000))⟩,
    ⟨79, true, ((mkRat (176039) 500000))⟩,
    ⟨368, false, ((mkRat (14903) 62500))⟩,
    ⟨147, true, ((mkRat (356033) 1000000))⟩,
    ⟨247, true, ((mkRat (831281) 1000000))⟩,
    ⟨249, true, ((mkRat (341991) 1000000))⟩,
    ⟨27, true, ((mkRat (458699) 1000000))⟩,
    ⟨36, true, ((mkRat (197747) 500000))⟩,
    ⟨68, true, ((mkRat (72669) 500000))⟩,
    ⟨348, true, ((mkRat (6593) 31250))⟩,
    ⟨124, true, ((mkRat (282327) 1000000))⟩,
    ⟨46, true, ((mkRat (81141) 250000))⟩,
    ⟨24, false, ((mkRat (131141) 250000))⟩,
    ⟨49, true, ((mkRat (24087) 62500))⟩,
    ⟨149, true, ((mkRat (85881) 500000))⟩,
    ⟨167, true, ((mkRat (114567) 500000))⟩,
    ⟨469, true, ((mkRat (160787) 1000000))⟩,
    ⟨267, true, ((mkRat (78431) 250000))⟩,
    ⟨379, true, ((mkRat (365123) 1000000))⟩,
    ⟨789, true, ((mkRat (166203) 1000000))⟩,
    ⟨136, false, ((mkRat (25607) 200000))⟩,
    ⟨368, true, ((mkRat (48111) 250000))⟩,
    ⟨17, true, ((mkRat (104829) 200000))⟩,
    ⟨16, true, ((mkRat (212641) 1000000))⟩,
    ⟨18, true, ((mkRat (225201) 500000))⟩,
    ⟨178, true, ((mkRat (143069) 500000))⟩,
    ⟨89, true, ((mkRat (419359) 1000000))⟩,
    ⟨13, false, ((mkRat (155107) 250000))⟩,
    ⟨13, true, ((mkRat (4801) 10000))⟩,
    ⟨17, false, ((mkRat (40261) 62500))⟩,
    ⟨234, true, ((mkRat (265271) 500000))⟩,
    ⟨37, false, ((mkRat (173739) 200000))⟩,
    ⟨47, true, ((mkRat (843747) 1000000))⟩,
    ⟨49, false, ((mkRat (42447) 100000))⟩,
    ⟨78, true, ((mkRat (101781) 500000))⟩,
    ⟨138, true, ((mkRat (94611) 250000))⟩,
    ⟨147, true, ((mkRat (178881) 500000))⟩,
    ⟨247, true, ((mkRat (832907) 1000000))⟩,
    ⟨249, true, ((mkRat (346787) 1000000))⟩,
    ⟨478, true, ((mkRat (352203) 1000000))⟩,
    ⟨467, true, ((mkRat (433031) 1000000))⟩,
    ⟨16, false, ((mkRat (134229) 500000))⟩,
    ⟨46, false, ((mkRat (343517) 1000000))⟩,
    ⟨267, true, ((mkRat (317511) 1000000))⟩,
    ⟨367, true, ((mkRat (465927) 1000000))⟩,
    ⟨678, true, ((mkRat (139041) 1000000))⟩,
    ⟨279, true, ((mkRat (386301) 1000000))⟩,
    ⟨18, false, ((mkRat (141693) 250000))⟩,
    ⟨38, true, ((mkRat (79447) 200000))⟩,
    ⟨478, false, ((mkRat (193127) 500000))⟩,
    ⟨679, true, ((mkRat (168663) 1000000))⟩,
    ⟨36, false, ((mkRat (429149) 1000000))⟩,
    ⟨46, true, ((mkRat (82109) 250000))⟩,
    ⟨267, false, ((mkRat (167859) 500000))⟩,
    ⟨39, false, ((mkRat (163969) 200000))⟩,
    ⟨79, false, ((mkRat (188139) 500000))⟩,
    ⟨149, true, ((mkRat (4361) 25000))⟩,
    ⟨379, false, ((mkRat (82707) 200000))⟩,
    ⟨138, false, ((mkRat (209671) 500000))⟩,
    ⟨248, true, ((mkRat (529963) 1000000))⟩,
    ⟨349, true, ((mkRat (108947) 500000))⟩,
    ⟨47, true, ((mkRat (854467) 1000000))⟩,
    ⟨467, false, ((mkRat (28007) 62500))⟩,
    ⟨79, true, ((mkRat (354663) 1000000))⟩,
    ⟨368, false, ((mkRat (116671) 500000))⟩,
    ⟨147, true, ((mkRat (9011) 25000))⟩,
    ⟨247, true, ((mkRat (421771) 500000))⟩,
    ⟨27, true, ((mkRat (22991) 50000))⟩,
    ⟨26, true, ((mkRat (224201) 1000000))⟩,
    ⟨348, true, ((mkRat (26839) 125000))⟩,
    ⟨124, true, ((mkRat (286033) 1000000))⟩,
    ⟨46, true, ((mkRat (329593) 1000000))⟩,
    ⟨24, false, ((mkRat (500103) 1000000))⟩,
    ⟨167, true, ((mkRat (120557) 500000))⟩,
    ⟨469, true, ((mkRat (4167) 25000))⟩,
    ⟨267, true, ((mkRat (159603) 500000))⟩,
    ⟨379, true, ((mkRat (183593) 500000))⟩,
    ⟨789, true, ((mkRat (33917) 200000))⟩,
    ⟨368, true, ((mkRat (9879) 50000))⟩,
    ⟨17, true, ((mkRat (10909) 20000))⟩,
    ⟨16, true, ((mkRat (221907) 1000000))⟩,
    ⟨68, true, ((mkRat (155381) 1000000))⟩,
    ⟨126, true, ((mkRat (185411) 1000000))⟩,
    ⟨49, true, ((mkRat (198529) 500000))⟩,
    ⟨149, true, ((mkRat (176973) 1000000))⟩,
    ⟨18, true, ((mkRat (476727) 1000000))⟩,
    ⟨178, true, ((mkRat (154413) 500000))⟩,
    ⟨367, false, ((mkRat (7928) 15625))⟩,
    ⟨89, true, ((mkRat (425221) 1000000))⟩,
    ⟨13, false, ((mkRat (604607) 1000000))⟩,
    ⟨17, false, ((mkRat (639769) 1000000))⟩,
    ⟨234, true, ((mkRat (555003) 1000000))⟩,
    ⟨37, false, ((mkRat (843541) 1000000))⟩,
    ⟨47, true, ((mkRat (106953) 125000))⟩,
    ⟨49, false, ((mkRat (84377) 200000))⟩,
    ⟨78, true, ((mkRat (6829) 31250))⟩,
    ⟨138, true, ((mkRat (19179) 50000))⟩,
    ⟨147, true, ((mkRat (362973) 1000000))⟩,
    ⟨247, true, ((mkRat (845237) 1000000))⟩,
    ⟨249, true, ((mkRat (8817) 25000))⟩,
    ⟨478, true, ((mkRat (71117) 200000))⟩,
    ⟨467, true, ((mkRat (21983) 50000))⟩,
    ⟨46, false, ((mkRat (42111) 125000))⟩,
    ⟨267, true, ((mkRat (322893) 1000000))⟩,
    ⟨367, true, ((mkRat (471923) 1000000))⟩,
    ⟨678, true, ((mkRat (74261) 500000))⟩,
    ⟨279, true, ((mkRat (196963) 500000))⟩,
    ⟨18, false, ((mkRat (893) 1600))⟩,
    ⟨679, true, ((mkRat (21349) 125000))⟩,
    ⟨36, false, ((mkRat (418173) 1000000))⟩,
    ⟨46, true, ((mkRat (41669) 125000))⟩,
    ⟨267, false, ((mkRat (329089) 1000000))⟩,
    ⟨49, true, ((mkRat (200577) 500000))⟩,
    ⟨149, true, ((mkRat (179419) 1000000))⟩,
    ⟨379, false, ((mkRat (51057) 125000))⟩,
    ⟨138, false, ((mkRat (415417) 1000000))⟩,
    ⟨48, true, ((mkRat (73753) 100000))⟩,
    ⟨248, true, ((mkRat (54883) 100000))⟩,
    ⟨346, true, ((mkRat (41409) 200000))⟩,
    ⟨47, true, ((mkRat (216503) 250000))⟩,
    ⟨467, false, ((mkRat (110799) 250000))⟩,
    ⟨79, true, ((mkRat (44599) 125000))⟩,
    ⟨368, false, ((mkRat (229417) 1000000))⟩,
    ⟨147, true, ((mkRat (365419) 1000000))⟩,
    ⟨247, true, ((mkRat (855553) 1000000))⟩,
    ⟨36, true, ((mkRat (101109) 250000))⟩,
    ⟨68, true, ((mkRat (32531) 200000))⟩,
    ⟨124, true, ((mkRat (145011) 500000))⟩,
    ⟨234, true, ((mkRat (6949) 12500))⟩,
    ⟨46, true, ((mkRat (334473) 1000000))⟩,
    ⟨146, true, ((mkRat (187403) 1000000))⟩,
    ⟨16, true, ((mkRat (57471) 250000))⟩,
    ⟨167, true, ((mkRat (251513) 1000000))⟩,
    ⟨17, true, ((mkRat (568139) 1000000))⟩,
    ⟨789, true, ((mkRat (86193) 500000))⟩,
    ⟨126, true, ((mkRat (48211) 250000))⟩,
    ⟨16, true, ((mkRat (230487) 1000000))⟩,
    ⟨68, true, ((mkRat (16423) 100000))⟩,
    ⟨149, true, ((mkRat (36809) 200000))⟩,
    ⟨47, true, ((mkRat (867133) 1000000))⟩,
    ⟨467, false, ((mkRat (17683) 40000))⟩,
    ⟨147, true, ((mkRat (74009) 200000))⟩,
    ⟨478, true, ((mkRat (179193) 500000))⟩,
    ⟨467, true, ((mkRat (111647) 250000))⟩]
theorem mmpm_node_rmmpppppmEndRecords_eq : mmpm_node_rmmpppppmEndRecords = mmpm_node_rmmpppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppppmEndArea0_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea1_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea2_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea3_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea4_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea5_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea6_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea7_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea8_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea9_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea10_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea11_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea12_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea13_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea14_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea15_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea16_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea17_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea18_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea19_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea20_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea21_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea22_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea23_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea24_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea25_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea26_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea27_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea28_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea29_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea30_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea31_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea32_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (384,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea33_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (396,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea34_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (408,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea35_checked :
    mmpm_node_rmmpppppmEnd.area.checkSlice .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 mmpm_node_rmmpppppmEndRecords (420,10) = true := by
  decide +kernel

theorem mmpm_node_rmmpppppmEndArea_checked :
    mmpm_node_rmmpppppmEnd.area.check .mmpm mmpm_node_rmmpppppmEndInput mmpm_node_rmmpppppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 10)] mmpm_node_rmmpppppmEndRecords_eq (by decide +kernel) mmpm_node_rmmpppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppppmEndArea0_checked, mmpm_node_rmmpppppmEndArea1_checked, mmpm_node_rmmpppppmEndArea2_checked, mmpm_node_rmmpppppmEndArea3_checked, mmpm_node_rmmpppppmEndArea4_checked, mmpm_node_rmmpppppmEndArea5_checked, mmpm_node_rmmpppppmEndArea6_checked, mmpm_node_rmmpppppmEndArea7_checked, mmpm_node_rmmpppppmEndArea8_checked, mmpm_node_rmmpppppmEndArea9_checked, mmpm_node_rmmpppppmEndArea10_checked, mmpm_node_rmmpppppmEndArea11_checked, mmpm_node_rmmpppppmEndArea12_checked, mmpm_node_rmmpppppmEndArea13_checked, mmpm_node_rmmpppppmEndArea14_checked, mmpm_node_rmmpppppmEndArea15_checked, mmpm_node_rmmpppppmEndArea16_checked, mmpm_node_rmmpppppmEndArea17_checked, mmpm_node_rmmpppppmEndArea18_checked, mmpm_node_rmmpppppmEndArea19_checked, mmpm_node_rmmpppppmEndArea20_checked, mmpm_node_rmmpppppmEndArea21_checked, mmpm_node_rmmpppppmEndArea22_checked, mmpm_node_rmmpppppmEndArea23_checked, mmpm_node_rmmpppppmEndArea24_checked, mmpm_node_rmmpppppmEndArea25_checked, mmpm_node_rmmpppppmEndArea26_checked, mmpm_node_rmmpppppmEndArea27_checked, mmpm_node_rmmpppppmEndArea28_checked, mmpm_node_rmmpppppmEndArea29_checked, mmpm_node_rmmpppppmEndArea30_checked, mmpm_node_rmmpppppmEndArea31_checked, mmpm_node_rmmpppppmEndArea32_checked, mmpm_node_rmmpppppmEndArea33_checked, mmpm_node_rmmpppppmEndArea34_checked, mmpm_node_rmmpppppmEndArea35_checked]

theorem mmpm_node_rmmpppppmEnd_checked : mmpm_node_rmmpppppmEnd.check .mmpm mmpm_node_rmmpppppmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmpppppmEndSigns_checked mmpm_node_rmmpppppmEndArea_checked
  rw [← mmpm_node_rmmpppppmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmpppppm : Branch :=
  .refine mmpm_node_rmmpppppmStage0 (.area mmpm_node_rmmpppppmEnd)

theorem mmpm_node_rmmpppppm_checked : mmpm_node_rmmpppppm.check .mmpm [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmpppppmStage0.check .mmpm mmpm_node_rmmpppppmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) && (mmpm_node_rmmpppppmEnd.check .mmpm mmpm_node_rmmpppppmEndInput (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmpppppmStage0_checked, mmpm_node_rmmpppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
