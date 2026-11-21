module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14255421721) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-13462689029) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((0, 4, 6), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false),
    .capacity ⟨(0, 7, 9), [5], 6, ((0, 6, 7), false)⟩ false ((mkRat (589124739957) 1000000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (907) 1000))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (589124739957) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 7) 5), [51, 5, 12], ⟨areaIndex (3, 5, 7), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 33, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [57, 28, 33], ⟨areaIndex (4, 7, 9), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [58, 28, 34], ⟨areaIndex (4, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 8, 12, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (31059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [9, 14, 10, 12, 56], ⟨areaIndex (0, 4, 5), true, ((mkRat (153599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [28, 6, 33, 4, 60], ⟨areaIndex (3, 4, 7), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 7, 34, 4, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 7, 34, 4, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [66, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (129681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 9, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (63211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [28, 17, 33, 10, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [61, 60, 28, 17, 10], ⟨areaIndex (3, 7, 9), false, ((mkRat (61843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 18, 34, 10, 60], ⟨areaIndex (4, 8, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 60, 28, 18, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (309211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [26, 15, 35, 6, 27, 12, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (51487) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [30, 17, 34, 15, 31, 69, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (14867) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 17, 26, 14, 65, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (58341) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [13, 28, 18, 26, 14, 66, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (58341) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [63, 39, 12, 27, 6, 35, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (132403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 78], ⟨areaIndex (0, 3, 6), false, ((mkRat (191487) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [33, 51, 67], ⟨areaIndex (0, 7, 9), false, ((mkRat (133497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 52, 67], ⟨areaIndex (0, 8, 9), false, ((mkRat (335341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [70, 10, 80], ⟨areaIndex (0, 4, 7), true, ((mkRat (71861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [72, 10, 81], ⟨areaIndex (0, 4, 8), true, ((mkRat (222611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (151341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [13, 14, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (151341) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 74, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (144487) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 70], ⟨areaIndex (3, 4, 7), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 29, 76], ⟨areaIndex (3, 5, 7), true, ((mkRat (151341) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 75], ⟨areaIndex (3, 6, 8), true, ((mkRat (38117) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [48, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (831) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [79, 74, 11, 63, 0, 68, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (97453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [51, 89, 12, 63, 46, 49], ⟨areaIndex (0, 2, 5), false, ((mkRat (504907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 89, 12, 63, 7, 69], ⟨areaIndex (0, 5, 8), true, ((mkRat (48573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 84, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (13449) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 84, 67, 83, 88, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (107347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [52, 34, 85, 67, 44, 45], ⟨areaIndex (0, 1, 9), false, ((mkRat (175807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 9, true⟩, [55, 38, 14, 64, 84, 70], ⟨areaIndex (5, 7, 9), true, ((mkRat (15091) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [55, 38, 14, 64, 85, 96], ⟨areaIndex (5, 8, 9), true, ((mkRat (122407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [55, 40, 16, 78, 69, 41, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (96643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [80, 98, 14, 12, 6, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (9721) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [80, 98, 14, 12, 82, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (45861) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [80, 98, 14, 12, 50, 87, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (281371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [80, 98, 14, 12, 51, 71], ⟨areaIndex (3, 5, 7), false, ((mkRat (592171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [80, 98, 14, 12, 52, 32, 73], ⟨areaIndex (3, 5, 8), false, ((mkRat (332527) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, true⟩, [103, 35, 74, 27, 46, 47, 93], ⟨areaIndex (0, 2, 6), false, ((mkRat (819423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 35, 74, 27, 4, 102], ⟨areaIndex (0, 4, 6), true, ((mkRat (33763) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [103, 35, 74, 27, 58, 105], ⟨areaIndex (3, 6, 8), false, ((mkRat (294547) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [103, 35, 74, 27, 87, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (54891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [103, 35, 74, 27, 88, 37], ⟨areaIndex (4, 6, 8), true, ((mkRat (54891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [58, 96, 34, 28, 50, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [104, 98, 33, 91, 90, 42, 100], ⟨areaIndex (6, 8, 9), true, ((mkRat (136847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [108, 112, 34, 31, 51, 15, 69], ⟨areaIndex (0, 7, 9), false, ((mkRat (265297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [109, 107, 15], ⟨areaIndex (0, 4, 7), true, ((mkRat (371597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [12, 14, 98], ⟨areaIndex (0, 7, 9), true, ((mkRat (38341) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [94, 14, 99], ⟨areaIndex (0, 8, 9), true, ((mkRat (312553) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (200347) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 112], ⟨areaIndex (3, 6, 8), true, ((mkRat (322847) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 110, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (147891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [7, 12, 101, 69, 51], ⟨areaIndex (0, 5, 8), true, ((mkRat (101937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 113], ⟨areaIndex (0, 3, 5), true, ((mkRat (156531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [114, 14, 10, 12, 113], ⟨areaIndex (0, 4, 5), true, ((mkRat (46693) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 95], ⟨areaIndex (2, 3, 4), true, ((mkRat (40239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [117, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (17433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 122, 35, 4, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (33873) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [117, 35, 27, 119, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (115101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 114, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (138453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [28, 116, 34, 10, 95], ⟨areaIndex (4, 8, 9), true, ((mkRat (21751) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 121, 92, 2, 20, 4, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (101559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [86, 15, 35, 6, 27, 12, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (103937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [118, 115, 34, 15, 31, 127, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (145937) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 115, 86, 14, 87, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [120, 28, 116, 86, 14, 117, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (6913) 50000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [114, 34, 115, 117, 10, 32, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (46119) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [129, 3, 122], ⟨areaIndex (0, 2, 4), true, ((mkRat (381331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 125], ⟨areaIndex (0, 3, 6), false, ((mkRat (364493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [87, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (397301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (276007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [130, 121, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (88367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [51, 121, 12], ⟨areaIndex (3, 5, 7), false, ((mkRat (576519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 132], ⟨areaIndex (0, 7, 9), true, ((mkRat (320279) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 130, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (289937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 134], ⟨areaIndex (3, 4, 7), true, ((mkRat (83319) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (40351) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 91, 132], ⟨areaIndex (3, 5, 7), true, ((mkRat (165577) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 131], ⟨areaIndex (3, 6, 8), true, ((mkRat (331937) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 126, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (301101) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [135], ⟨areaIndex (0, 1, 3), true, ((mkRat (381331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [106, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 125, 139, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (804097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [136, 130, 11, 121, 0, 124, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (98927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 145, 12, 121, 7, 127], ⟨areaIndex (0, 5, 8), true, ((mkRat (104369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [51, 145, 12, 121, 52, 32], ⟨areaIndex (3, 5, 8), false, ((mkRat (327149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 141, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (412771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 141, 67, 138, 144, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (46799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 122, 2, 123, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (104963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [111, 40, 16, 125, 127, 41, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (3921) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [113, 132, 14, 12, 50, 143, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (277257) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [158, 35, 130, 27, 58, 153], ⟨areaIndex (3, 6, 8), false, ((mkRat (585411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [158, 35, 130, 27, 144, 147], ⟨areaIndex (4, 6, 8), true, ((mkRat (118173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [140, 132, 33, 149, 146, 42, 157], ⟨areaIndex (6, 8, 9), true, ((mkRat (149567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [159, 161, 34, 31, 51, 15, 127], ⟨areaIndex (0, 7, 9), false, ((mkRat (526823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [152, 14, 133], ⟨areaIndex (0, 8, 9), true, ((mkRat (335629) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (83999) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 149, 133], ⟨areaIndex (3, 5, 8), true, ((mkRat (336297) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 161], ⟨areaIndex (3, 6, 8), true, ((mkRat (335567) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 160, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (304173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 137, 148, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (21793) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 162], ⟨areaIndex (0, 3, 5), true, ((mkRat (39413) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [137, 14, 10, 12, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (192647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 148, 21, 2, 154], ⟨areaIndex (1, 2, 3), true, ((mkRat (106869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 154], ⟨areaIndex (2, 3, 4), true, ((mkRat (209773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [164, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (141637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 170, 35, 4, 158], ⟨areaIndex (0, 4, 6), true, ((mkRat (172863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [164, 35, 27, 167, 158], ⟨areaIndex (4, 6, 8), true, ((mkRat (121453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 137, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (141793) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 169, 151, 2, 20, 4, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (101801) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [171, 12, 156, 168, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (2759) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [142, 15, 35, 6, 27, 12, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (10403) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [166, 141, 34, 15, 31, 176, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (156541) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 141, 142, 14, 143, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (35369) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [152, 28, 163, 142, 14, 164, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (147351) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [148, 167, 173, 152, 0, 165, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (81731) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 164, 141, 138, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (123669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [177, 3, 170], ⟨areaIndex (0, 2, 4), true, ((mkRat (48431) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [27, 50, 174], ⟨areaIndex (0, 3, 6), false, ((mkRat (45343) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [143, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (428603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [164, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (73827) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [179, 169, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (177341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 181], ⟨areaIndex (0, 7, 9), true, ((mkRat (81869) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 179, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (29003) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 184], ⟨areaIndex (3, 4, 7), true, ((mkRat (216669) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 149, 181], ⟨areaIndex (3, 5, 7), true, ((mkRat (339513) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 180], ⟨areaIndex (3, 6, 8), true, ((mkRat (342541) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 175, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (307453) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [185], ⟨areaIndex (0, 1, 3), true, ((mkRat (48431) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [150, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (52633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 174, 189, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (801989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [186, 179, 11, 169, 0, 173, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 193, 12, 169, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (393537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 193, 12, 169, 7, 176], ⟨areaIndex (0, 5, 8), true, ((mkRat (52597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [51, 193, 12, 169, 52, 32], ⟨areaIndex (3, 5, 8), false, ((mkRat (130573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 190, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (202787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 190, 67, 188, 164, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (245409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 170, 2, 172, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (13239) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [162, 181, 14, 12, 50, 192, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (548431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [206, 35, 179, 27, 50, 200], ⟨areaIndex (0, 3, 6), false, ((mkRat (721869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [206, 35, 179, 27, 58, 202], ⟨areaIndex (3, 6, 8), false, ((mkRat (291861) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [206, 35, 179, 27, 164, 195], ⟨areaIndex (4, 6, 8), true, ((mkRat (30839) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 204, 34, 28, 178, 199, 183], ⟨areaIndex (1, 5, 9), true, ((mkRat (111393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [208, 180, 34, 31, 51, 15, 176], ⟨areaIndex (0, 7, 9), false, ((mkRat (262713) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [210, 1, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (297393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [201, 14, 182], ⟨areaIndex (0, 8, 9), true, ((mkRat (69109) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 204], ⟨areaIndex (3, 4, 8), true, ((mkRat (431409) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 197, 182], ⟨areaIndex (3, 5, 8), true, ((mkRat (345617) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 209, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (77339) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 187, 196, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (46523) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [217, 14, 212, 12, 211], ⟨areaIndex (0, 1, 5), true, ((mkRat (93811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 211], ⟨areaIndex (0, 3, 5), true, ((mkRat (158071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [187, 14, 10, 12, 211], ⟨areaIndex (0, 4, 5), true, ((mkRat (198699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 196, 21, 2, 203], ⟨areaIndex (1, 2, 3), true, ((mkRat (13771) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 203], ⟨areaIndex (2, 3, 4), true, ((mkRat (42699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [214, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (71461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 220, 35, 4, 206], ⟨areaIndex (0, 4, 6), true, ((mkRat (175807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [214, 35, 27, 216, 206], ⟨areaIndex (4, 6, 8), true, ((mkRat (62807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 187, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (7293) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 203, 28, 213, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (263289) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 219, 199, 2, 20, 4, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (25467) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [221, 12, 205, 217, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (22541) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [191, 15, 35, 6, 27, 12, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (104039) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [194, 190, 34, 15, 31, 226, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (162687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 190, 191, 14, 192, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (72591) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [201, 28, 213, 191, 14, 214, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (18929) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [196, 216, 223, 201, 0, 215, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (168493) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 214, 190, 188, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (10249) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [210, 218, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (74551) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [228, 3, 220], ⟨areaIndex (0, 2, 4), true, ((mkRat (393567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [192, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (222673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [214, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (153361) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [230, 219, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (35511) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 232], ⟨areaIndex (0, 7, 9), true, ((mkRat (165591) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 230, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (290039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 235], ⟨areaIndex (3, 4, 7), true, ((mkRat (17689) 40000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 197, 232], ⟨areaIndex (3, 5, 7), true, ((mkRat (42931) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 231], ⟨areaIndex (3, 6, 8), true, ((mkRat (348687) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 225, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (155807) 500000))⟩⟩,
    ⟨.relation (.contact 0), [237], ⟨areaIndex (0, 1, 3), true, ((mkRat (393567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [198, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 224, 240, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (400107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [207, 230, 11, 219, 0, 223, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 244, 12, 219, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (194801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 244, 12, 219, 7, 226], ⟨areaIndex (0, 5, 8), true, ((mkRat (26511) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 241, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (100467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 241, 67, 239, 214, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (252737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 220, 2, 222, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (106323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [211, 232, 14, 12, 217, 236], ⟨areaIndex (0, 1, 5), true, ((mkRat (46977) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [211, 232, 14, 12, 50, 243, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (6821) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [211, 232, 14, 12, 52, 32, 227], ⟨areaIndex (3, 5, 8), false, ((mkRat (26083) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [257, 35, 230, 27, 50, 251], ⟨areaIndex (0, 3, 6), false, ((mkRat (4499) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [257, 35, 230, 27, 58, 258], ⟨areaIndex (3, 6, 8), false, ((mkRat (291461) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [257, 35, 230, 27, 214, 246], ⟨areaIndex (4, 6, 8), true, ((mkRat (126633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 254, 34, 28, 229, 250, 234], ⟨areaIndex (1, 5, 9), true, ((mkRat (113091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [260, 231, 34, 31, 51, 15, 226], ⟨areaIndex (0, 7, 9), false, ((mkRat (131091) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [262, 256, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (60009) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [252, 14, 233], ⟨areaIndex (0, 8, 9), true, ((mkRat (87619) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 254], ⟨areaIndex (3, 4, 8), true, ((mkRat (438737) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 248, 233], ⟨areaIndex (3, 5, 8), true, ((mkRat (349731) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 261, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (312633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 238, 247, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (241907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [269, 14, 264, 12, 263], ⟨areaIndex (0, 1, 5), true, ((mkRat (96119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 263], ⟨areaIndex (0, 3, 5), true, ((mkRat (158391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [238, 14, 10, 12, 263], ⟨areaIndex (0, 4, 5), true, ((mkRat (202071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 247, 21, 2, 253], ⟨areaIndex (1, 2, 3), true, ((mkRat (563) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 253], ⟨areaIndex (2, 3, 4), true, ((mkRat (26933) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [266, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (143747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 272, 35, 4, 257], ⟨areaIndex (0, 4, 6), true, ((mkRat (44317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [266, 35, 27, 268, 257], ⟨areaIndex (4, 6, 8), true, ((mkRat (25611) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 238, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (29607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 253, 28, 265, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (1299) 5000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [19, 271, 250, 2, 20, 4, 44], ⟨areaIndex (2, 4, 5), true, ((mkRat (25479) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [273, 12, 255, 269, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (11419) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [242, 15, 35, 6, 27, 12, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (2601) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [245, 241, 34, 15, 31, 278, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (166933) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [243, 3, 238, 255, 6, 280, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (40149) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 241, 242, 14, 243, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (147103) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [252, 28, 265, 242, 14, 266, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (30729) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [247, 268, 275, 252, 0, 267, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (1723) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 266, 241, 239, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (261509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [262, 270, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (30221) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [280, 3, 272], ⟨areaIndex (0, 2, 4), true, ((mkRat (396987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [284, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (86649) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [243, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (454233) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [266, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (6281) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [282, 271, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (355431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 285], ⟨areaIndex (0, 7, 9), true, ((mkRat (333103) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [27, 282, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (7251) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 288], ⟨areaIndex (3, 4, 7), true, ((mkRat (447509) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 248, 285], ⟨areaIndex (3, 5, 7), true, ((mkRat (172701) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 283], ⟨areaIndex (3, 6, 8), true, ((mkRat (352933) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 277, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (62811) 200000))⟩⟩,
    ⟨.relation (.contact 0), [290], ⟨areaIndex (0, 1, 3), true, ((mkRat (396987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [249, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (52663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 276, 294, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (799333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [259, 282, 11, 271, 0, 275, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (24889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 298, 12, 271, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (6057) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 298, 12, 271, 7, 278], ⟨areaIndex (0, 5, 8), true, ((mkRat (53259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 295, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (399947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 295, 67, 293, 266, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (32163) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 272, 2, 274, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (106541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [263, 285, 14, 12, 269, 289], ⟨areaIndex (0, 1, 5), true, ((mkRat (96503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [263, 285, 14, 12, 50, 297, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (543841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [263, 285, 14, 12, 52, 32, 279], ⟨areaIndex (3, 5, 8), false, ((mkRat (650827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [311, 35, 282, 27, 50, 305], ⟨areaIndex (0, 3, 6), false, ((mkRat (179647) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [311, 35, 282, 27, 58, 312], ⟨areaIndex (3, 6, 8), false, ((mkRat (582259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [311, 35, 282, 27, 266, 300], ⟨areaIndex (4, 6, 8), true, ((mkRat (128731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [57, 288, 33, 28, 2, 290, 291], ⟨areaIndex (0, 2, 9), true, ((mkRat (82723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 308, 34, 28, 281, 304, 287], ⟨areaIndex (1, 5, 9), true, ((mkRat (28567) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [314, 283, 34, 31, 51, 15, 278], ⟨areaIndex (0, 7, 9), false, ((mkRat (523673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [317, 310, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (303771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [306, 14, 286], ⟨areaIndex (0, 8, 9), true, ((mkRat (353163) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (55413) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 302, 286], ⟨areaIndex (3, 5, 8), true, ((mkRat (351971) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 315, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (314731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 292, 301, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (123501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [324, 14, 319, 12, 318], ⟨areaIndex (0, 1, 5), true, ((mkRat (24453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 318], ⟨areaIndex (0, 3, 5), true, ((mkRat (793) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [292, 14, 10, 12, 318], ⟨areaIndex (0, 4, 5), true, ((mkRat (50979) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 301, 21, 2, 307], ⟨areaIndex (1, 2, 3), true, ((mkRat (113937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 307], ⟨areaIndex (2, 3, 4), true, ((mkRat (216499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [321, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (144261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 327, 35, 4, 311], ⟨areaIndex (0, 4, 6), true, ((mkRat (178183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [321, 35, 27, 323, 311], ⟨areaIndex (4, 6, 8), true, ((mkRat (32407) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 292, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (14919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 307, 28, 320, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (257973) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [328, 12, 309, 324, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (57503) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [299, 295, 34, 15, 31, 333, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (84793) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 14, 304, 316, 20, 10, 97], ⟨areaIndex (2, 4, 5), true, ((mkRat (51) 500))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [297, 3, 292, 309, 6, 337, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (162203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 295, 296, 14, 297, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (148161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [306, 28, 320, 296, 14, 321, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (19363) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [301, 323, 330, 306, 0, 322, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (174553) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 321, 295, 293, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (8271) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [317, 325, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (7627) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [337, 3, 327], ⟨areaIndex (0, 2, 4), true, ((mkRat (99729) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [338, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (348203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [297, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (459517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [321, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (318617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [282, 326, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (8891) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 339], ⟨areaIndex (0, 7, 9), true, ((mkRat (334161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 342], ⟨areaIndex (3, 4, 7), true, ((mkRat (28167) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 302, 339], ⟨areaIndex (3, 5, 7), true, ((mkRat (346487) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 336], ⟨areaIndex (3, 6, 8), true, ((mkRat (177793) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 332, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (78907) 250000))⟩⟩,
    ⟨.relation (.contact 0), [344], ⟨areaIndex (0, 1, 3), true, ((mkRat (99729) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [303, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 331, 348, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (399391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [313, 282, 11, 326, 0, 330, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 351, 12, 326, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (386563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 351, 12, 326, 7, 333], ⟨areaIndex (0, 5, 8), true, ((mkRat (106777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 349, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (398889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 349, 67, 347, 321, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (260109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 327, 2, 329, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (21331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [318, 339, 14, 12, 324, 343], ⟨areaIndex (0, 1, 5), true, ((mkRat (19609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [318, 339, 14, 12, 50, 350, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (16959) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [318, 339, 14, 12, 52, 32, 334], ⟨areaIndex (3, 5, 8), false, ((mkRat (650091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [364, 35, 282, 27, 50, 358], ⟨areaIndex (0, 3, 6), false, ((mkRat (358911) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [364, 35, 282, 27, 58, 365], ⟨areaIndex (3, 6, 8), false, ((mkRat (581849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [364, 35, 282, 27, 321, 353], ⟨areaIndex (4, 6, 8), true, ((mkRat (130057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [57, 342, 33, 28, 2, 344, 345], ⟨areaIndex (0, 2, 9), true, ((mkRat (82953) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 361, 34, 28, 335, 357, 341], ⟨areaIndex (1, 5, 9), true, ((mkRat (57477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [367, 336, 34, 31, 51, 15, 333], ⟨areaIndex (0, 7, 9), false, ((mkRat (130819) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [370, 363, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (305999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [359, 14, 340], ⟨areaIndex (0, 8, 9), true, ((mkRat (354681) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 361], ⟨areaIndex (3, 4, 8), true, ((mkRat (446109) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 355, 340], ⟨areaIndex (3, 5, 8), true, ((mkRat (353243) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 368, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (316057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 346, 354, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (250013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [377, 14, 372, 12, 371], ⟨areaIndex (0, 1, 5), true, ((mkRat (49409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 371], ⟨areaIndex (0, 3, 5), true, ((mkRat (496) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [346, 14, 10, 12, 371], ⟨areaIndex (0, 4, 5), true, ((mkRat (20501) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 354, 21, 2, 360], ⟨areaIndex (1, 2, 3), true, ((mkRat (114689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 360], ⟨areaIndex (2, 3, 4), true, ((mkRat (217073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [374, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (144577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 380, 35, 4, 364], ⟨areaIndex (0, 4, 6), true, ((mkRat (178749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [374, 35, 27, 376, 364], ⟨areaIndex (4, 6, 8), true, ((mkRat (130611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 346, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (37469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 360, 28, 373, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (128481) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [381, 12, 362, 377, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (115481) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [352, 349, 34, 15, 31, 386, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (42797) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 14, 357, 369, 20, 10, 97], ⟨areaIndex (2, 4, 5), true, ((mkRat (102067) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [350, 3, 346, 362, 6, 390, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (5099) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 349, 296, 14, 350, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (4649) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [359, 28, 373, 296, 14, 374, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (38909) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [354, 376, 383, 359, 0, 375, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (17589) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 374, 349, 347, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (133287) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [370, 378, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (76693) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [390, 3, 380], ⟨areaIndex (0, 2, 4), true, ((mkRat (400077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [391, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (21823) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [350, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (11567) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [374, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (160711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [282, 379, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (4447) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 392], ⟨areaIndex (0, 7, 9), true, ((mkRat (20923) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 395], ⟨areaIndex (3, 4, 7), true, ((mkRat (226287) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 355, 392], ⟨areaIndex (3, 5, 7), true, ((mkRat (347107) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 389], ⟨areaIndex (3, 6, 8), true, ((mkRat (89297) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 385, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (316611) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [397], ⟨areaIndex (0, 1, 3), true, ((mkRat (400077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [356, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (26337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 384, 401, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (798441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [366, 282, 11, 379, 0, 383, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (49841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 404, 12, 379, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (385943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 404, 12, 379, 7, 386], ⟨areaIndex (0, 5, 8), true, ((mkRat (106931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 402, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (199141) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 402, 67, 400, 374, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (261819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 380, 2, 382, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (106719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [371, 392, 14, 12, 377, 396], ⟨areaIndex (0, 1, 5), true, ((mkRat (19791) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [371, 392, 14, 12, 50, 403, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (54201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [371, 392, 14, 12, 52, 32, 387], ⟨areaIndex (3, 5, 8), false, ((mkRat (324837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [417, 35, 282, 27, 50, 411], ⟨areaIndex (0, 3, 6), false, ((mkRat (358687) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [417, 35, 282, 27, 58, 418], ⟨areaIndex (3, 6, 8), false, ((mkRat (58161) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [417, 35, 282, 27, 374, 406], ⟨areaIndex (4, 6, 8), true, ((mkRat (13087) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [57, 395, 33, 28, 2, 397, 398], ⟨areaIndex (0, 2, 9), true, ((mkRat (83091) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 414, 34, 28, 388, 410, 394], ⟨areaIndex (1, 5, 9), true, ((mkRat (57681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [420, 389, 34, 31, 51, 15, 386], ⟨areaIndex (0, 7, 9), false, ((mkRat (523041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [423, 416, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (307317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [412, 14, 393], ⟨areaIndex (0, 8, 9), true, ((mkRat (355567) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 414], ⟨areaIndex (3, 4, 8), true, ((mkRat (447819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 408, 393], ⟨areaIndex (3, 5, 8), true, ((mkRat (5531) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 421, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (31687) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 399, 407, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (251827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [430, 14, 425, 12, 424], ⟨areaIndex (0, 1, 5), true, ((mkRat (99419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 424], ⟨areaIndex (0, 3, 5), true, ((mkRat (19849) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [399, 14, 10, 12, 424], ⟨areaIndex (0, 4, 5), true, ((mkRat (41133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 407, 21, 2, 413], ⟨areaIndex (1, 2, 3), true, ((mkRat (57567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 413], ⟨areaIndex (2, 3, 4), true, ((mkRat (54351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [427, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (14477) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [27, 433, 35, 4, 417], ⟨areaIndex (0, 4, 6), true, ((mkRat (35817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [427, 35, 27, 429, 417], ⟨areaIndex (4, 6, 8), true, ((mkRat (16401) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 399, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (150287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 413, 28, 426, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (12819) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [434, 12, 415, 430, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (57883) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [405, 402, 34, 15, 31, 439, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (34429) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 14, 410, 422, 20, 10, 97], ⟨areaIndex (2, 4, 5), true, ((mkRat (102107) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [403, 3, 399, 415, 6, 443, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (5117) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 402, 296, 14, 403, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (37281) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [412, 28, 426, 296, 14, 427, 50], ⟨areaIndex (5, 8, 9), true, ((mkRat (15607) 100000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [407, 429, 436, 412, 0, 428, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (176701) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 427, 402, 400, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (267721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [423, 431, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (307781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [443, 3, 433], ⟨areaIndex (0, 2, 4), true, ((mkRat (100193) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [444, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (21859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [403, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (232291) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [427, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (80783) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [282, 432, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (44479) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 445], ⟨areaIndex (0, 7, 9), true, ((mkRat (83781) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 448], ⟨areaIndex (3, 4, 7), true, ((mkRat (453721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 408, 445], ⟨areaIndex (3, 5, 7), true, ((mkRat (21717) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 442], ⟨areaIndex (3, 6, 8), true, ((mkRat (71629) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 438, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (39651) 125000))⟩⟩,
    ⟨.relation (.contact 0), [450], ⟨areaIndex (0, 1, 3), true, ((mkRat (100193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [409, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (105353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 27, 437, 454, 46, 47], ⟨areaIndex (0, 2, 6), false, ((mkRat (399119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [419, 282, 11, 432, 0, 436, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 457, 12, 432, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (192789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [51, 457, 12, 432, 7, 439], ⟨areaIndex (0, 5, 8), true, ((mkRat (107023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [51, 33, 455, 67, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (198963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 455, 67, 453, 427, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (262857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 433, 2, 435, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (21351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [424, 445, 14, 12, 430, 449], ⟨areaIndex (0, 1, 5), true, ((mkRat (99501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [424, 445, 14, 12, 50, 456, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (135401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [424, 445, 14, 12, 52, 32, 440], ⟨areaIndex (3, 5, 8), false, ((mkRat (64943) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [470, 35, 282, 27, 50, 464], ⟨areaIndex (0, 3, 6), false, ((mkRat (358553) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [470, 35, 282, 27, 58, 471], ⟨areaIndex (3, 6, 8), false, ((mkRat (145367) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [470, 35, 282, 27, 427, 459], ⟨areaIndex (4, 6, 8), true, ((mkRat (32841) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [57, 448, 33, 28, 2, 450, 451], ⟨areaIndex (0, 2, 9), true, ((mkRat (166347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 467, 34, 28, 441, 463, 447], ⟨areaIndex (1, 5, 9), true, ((mkRat (11561) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [473, 442, 34, 31, 51, 15, 439], ⟨areaIndex (0, 7, 9), false, ((mkRat (261451) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [476, 469, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (308111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [465, 14, 446], ⟨areaIndex (0, 8, 9), true, ((mkRat (356093) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 467], ⟨areaIndex (3, 4, 8), true, ((mkRat (448857) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 461, 446], ⟨areaIndex (3, 5, 8), true, ((mkRat (354423) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 474, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (79341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 452, 460, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (6323) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [483, 14, 478, 12, 477], ⟨areaIndex (0, 1, 5), true, ((mkRat (99781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 477], ⟨areaIndex (0, 3, 5), true, ((mkRat (79417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [452, 14, 10, 12, 477], ⟨areaIndex (0, 4, 5), true, ((mkRat (206057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 9⟩), [24, 460, 21, 2, 466], ⟨areaIndex (1, 2, 3), true, ((mkRat (577) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 4, 28, 2, 466], ⟨areaIndex (2, 3, 4), true, ((mkRat (217599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [480, 0, 23, 4, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (144887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [480, 35, 27, 482, 470], ⟨areaIndex (4, 6, 8), true, ((mkRat (131569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [32, 452, 41, 6, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (75267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [62, 466, 28, 479, 10], ⟨areaIndex (3, 8, 9), false, ((mkRat (128019) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [487, 12, 468, 483, 20, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (3623) 31250))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [458, 455, 34, 15, 31, 491, 51], ⟨areaIndex (6, 8, 9), true, ((mkRat (34543) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 14, 463, 475, 20, 10, 97], ⟨areaIndex (2, 4, 5), true, ((mkRat (25533) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [456, 3, 452, 468, 6, 495, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (164091) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 455, 296, 14, 456, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (18667) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 4), [460, 482, 489, 465, 0, 481, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (17719) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 480, 455, 453, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (268413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [476, 484, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (308391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [495, 3, 486], ⟨areaIndex (0, 2, 4), true, ((mkRat (401189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [496, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (350091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [456, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (465729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [480, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (32417) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 497], ⟨areaIndex (0, 7, 9), true, ((mkRat (41917) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 499], ⟨areaIndex (3, 4, 7), true, ((mkRat (454413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 494], ⟨areaIndex (3, 6, 8), true, ((mkRat (71743) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 490, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (317569) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [501], ⟨areaIndex (0, 1, 3), true, ((mkRat (401189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [462, 25, 11, 3, 67, 24, 31], ⟨areaIndex (3, 5, 9), true, ((mkRat (26339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [472, 282, 11, 485, 0, 489, 22], ⟨areaIndex (1, 4, 5), true, ((mkRat (99729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 505, 67, 504, 480, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (131743) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [111, 38, 14, 486, 2, 488, 24], ⟨areaIndex (2, 3, 5), true, ((mkRat (106777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [477, 497, 14, 12, 483, 500], ⟨areaIndex (0, 1, 5), true, ((mkRat (99831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [477, 497, 14, 12, 50, 506, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (541361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [477, 497, 14, 12, 52, 32, 492], ⟨areaIndex (3, 5, 8), false, ((mkRat (324643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [515, 35, 282, 27, 58, 516], ⟨areaIndex (3, 6, 8), false, ((mkRat (581383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [515, 35, 282, 27, 480, 508], ⟨areaIndex (4, 6, 8), true, ((mkRat (131663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [57, 499, 33, 28, 2, 501, 502], ⟨areaIndex (0, 2, 9), true, ((mkRat (166447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 512, 34, 28, 493, 511, 498], ⟨areaIndex (1, 5, 9), true, ((mkRat (115759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [517, 494, 34, 31, 51, 15, 491], ⟨areaIndex (0, 7, 9), false, ((mkRat (261409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [520, 514, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (30859) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 512], ⟨areaIndex (3, 4, 8), true, ((mkRat (224743) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 518, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (317663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [6, 0, 503, 509, 50], ⟨areaIndex (0, 1, 7), true, ((mkRat (12679) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 9⟩), [525, 14, 522, 12, 521], ⟨areaIndex (0, 1, 5), true, ((mkRat (1) 10))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 14, 67, 12, 521], ⟨areaIndex (0, 3, 5), true, ((mkRat (158859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [503, 14, 10, 12, 521], ⟨areaIndex (0, 4, 5), true, ((mkRat (41259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [523, 35, 27, 524, 515], ⟨areaIndex (4, 6, 8), true, ((mkRat (131787) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [19, 14, 511, 519, 20, 10, 97], ⟨areaIndex (2, 4, 5), true, ((mkRat (51073) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [506, 3, 503, 513, 6, 530, 50], ⟨areaIndex (2, 5, 7), true, ((mkRat (164299) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 28, 505, 296, 14, 506, 50], ⟨areaIndex (5, 7, 9), true, ((mkRat (74731) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 6 7 9), [15, 34, 505, 507, 16, 32, 52], ⟨areaIndex (6, 7, 9), true, ((mkRat (160879) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 523, 505, 504, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (268831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [520, 526, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (308759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [530, 3, 528], ⟨areaIndex (0, 2, 4), true, ((mkRat (401441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [531, 3, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (350299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [506, 4, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (466421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [523, 4, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (324799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [282, 527, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (355899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 14, 532], ⟨areaIndex (0, 7, 9), true, ((mkRat (167731) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 534], ⟨areaIndex (3, 4, 7), true, ((mkRat (454831) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [33, 510, 532], ⟨areaIndex (3, 5, 7), true, ((mkRat (173909) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [33, 31, 533], ⟨areaIndex (3, 6, 7), true, ((mkRat (346879) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 529, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (317787) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [536], ⟨areaIndex (0, 1, 3), true, ((mkRat (401441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [51, 543, 12, 527, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (24077) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 541, 67, 539, 523, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (263867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 1, true⟩, [521, 532, 14, 12, 525, 535], ⟨areaIndex (0, 1, 5), true, ((mkRat (10003) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [521, 532, 14, 12, 538, 10], ⟨areaIndex (0, 4, 5), true, ((mkRat (103209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [521, 532, 14, 12, 50, 542, 28], ⟨areaIndex (3, 4, 5), false, ((mkRat (108243) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [551, 35, 282, 27, 546, 0, 549], ⟨areaIndex (0, 1, 6), true, ((mkRat (147209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [551, 35, 282, 27, 4, 550], ⟨areaIndex (0, 4, 6), true, ((mkRat (89739) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [551, 35, 282, 27, 523, 545], ⟨areaIndex (4, 6, 8), true, ((mkRat (32961) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [58, 548, 34, 28, 52, 539], ⟨areaIndex (0, 8, 9), false, ((mkRat (670361) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 537 (0, 2, 7) true, [((mkRat (-350299) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 536 (0, 2, 4) true, [((mkRat (-401441) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 6 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 546 (0, 1, 3) false, [((mkRat (-401441) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 542 (3, 4, 7) false, [((mkRat (-1454831) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 523 (3, 4, 8) false, [((mkRat (-724743) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 543 (3, 5, 7) false, [((mkRat (-173909) 500000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 545 (4, 5, 8) true, [((mkRat (-317787) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 544 (3, 6, 7) false, [((mkRat (-346879) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 554 (4, 6, 8) true, [((mkRat (-32961) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 552 (0, 1, 6) false, [((mkRat (-147209) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 548 (4, 8, 9) false, [((mkRat (-263867) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 28 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 534 (4, 7, 9) false, [((mkRat (-268831) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 35 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 527 (0, 3, 5) true, [((mkRat (-158859) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 547 (0, 3, 5) true, [((mkRat (24077) 62500), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 12 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 540 (0, 3, 6) true, [((mkRat (-355899) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 16 (0, 6, 9) false, [((mkRat (-279) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 541 (0, 7, 9) false, [((mkRat (-167731) 500000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 553 (0, 4, 6) false, [((mkRat (-89739) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 9, 7, 8, 4), true, ((mkRat (5791) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 541, (mkRat (167731) 500000)⟩, ⟨.record 43, (mkRat (93) 1000)⟩, ⟨.record 41, (mkRat (93) 1000)⟩, ⟨.record 10, (mkRat (347) 500)⟩, ⟨.record 555, (mkRat (670361) 1000000)⟩, ⟨.record 539, (mkRat (324799) 1000000)⟩, ⟨.record 62, (mkRat (529763) 1000000)⟩⟩, true, ⟨.record 111, (mkRat (168213) 200000)⟩⟩, [((mkRat (-168213) 200000), [3, 11]), ((mkRat (143712221) 100000000), [3, 13]), ((mkRat (168213) 200000), [10]), ((mkRat (-143712221) 100000000), [10, 13]), ((mkRat (143712221) 100000000), [11, 12]), ((mkRat (-143712221) 100000000), [12])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 43 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 24 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (99273) 250000))⟩,
    ⟨1, 1, true, ((mkRat (401441) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨3, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 0, true, ((mkRat (401441) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (712307) 1000000))⟩,
    ⟨6, 3, false, ((mkRat (19329) 50000))⟩,
    ⟨6, 10, true, ((mkRat (294287) 500000))⟩,
    ⟨7, 11, true, ((mkRat (12996) 15625))⟩,
    ⟨8, 0, false, ((mkRat (94359) 100000))⟩,
    ⟨9, 4, false, ((mkRat (802881) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (69907) 125000))⟩,
    ⟨11, 5, false, ((mkRat (597307) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (280223) 500000))⟩,
    ⟨13, 7, false, ((mkRat (83293) 100000))⟩,
    ⟨14, 6, true, ((mkRat (156009) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (332817) 500000))⟩,
    ⟨16, 12, true, ((mkRat (529901) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (646841) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (868831) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (129073) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (19559) 125000))⟩,
    ⟨21, 5, true, ((mkRat (85431) 500000))⟩,
    ⟨22, 5, false, ((mkRat (139911) 250000))⟩,
    ⟨23, 4, true, ((mkRat (121693) 500000))⟩,
    ⟨24, 5, true, ((mkRat (194827) 1000000))⟩,
    ⟨25, 7, true, ((mkRat (7409) 20000))⟩,
    ⟨26, 12, true, ((mkRat (90393) 125000))⟩,
    ⟨27, 7, true, ((mkRat (377559) 1000000))⟩,
    ⟨28, 13, false, ((mkRat (605057) 1000000))⟩,
    ⟨29, 6, true, ((mkRat (21459) 100000))⟩,
    ⟨30, 1, false, ((mkRat (94359) 100000))⟩,
    ⟨31, 13, false, ((mkRat (585243) 1000000))⟩,
    ⟨32, 2, true, ((mkRat (98559) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (66039) 250000))⟩,
    ⟨2, 9, true, ((mkRat (191051) 250000))⟩,
    ⟨33, 3, true, ((mkRat (98559) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (440659) 500000))⟩,
    ⟨5, 8, true, ((mkRat (360479) 500000))⟩,
    ⟨6, 3, false, ((mkRat (11959) 31250))⟩,
    ⟨6, 10, true, ((mkRat (597189) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (88119) 100000))⟩,
    ⟨7, 11, true, ((mkRat (852873) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (463203) 500000))⟩,
    ⟨9, 1, true, ((mkRat (108831) 250000))⟩,
    ⟨10, 4, false, ((mkRat (555579) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (556779) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (415783) 500000))⟩,
    ⟨35, 8, true, ((mkRat (75443) 100000))⟩,
    ⟨16, 13, true, ((mkRat (10403) 31250))⟩,
    ⟨36, 1, false, ((mkRat (938127) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (43299) 50000))⟩,
    ⟨20, 6, true, ((mkRat (122179) 500000))⟩,
    ⟨22, 5, false, ((mkRat (66499) 125000))⟩,
    ⟨23, 4, true, ((mkRat (13617) 50000))⟩,
    ⟨23, 5, false, ((mkRat (525657) 1000000))⟩,
    ⟨24, 5, true, ((mkRat (53021) 250000))⟩,
    ⟨25, 7, true, ((mkRat (189991) 500000))⟩,
    ⟨26, 12, true, ((mkRat (726809) 1000000))⟩,
    ⟨27, 7, true, ((mkRat (416113) 1000000))⟩,
    ⟨28, 13, false, ((mkRat (566827) 1000000))⟩,
    ⟨30, 0, true, ((mkRat (108831) 250000))⟩,
    ⟨30, 1, false, ((mkRat (463203) 500000))⟩,
    ⟨32, 2, true, ((mkRat (100387) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (124061) 500000))⟩,
    ⟨2, 9, true, ((mkRat (384867) 500000))⟩,
    ⟨33, 3, true, ((mkRat (100387) 1000000))⟩,
    ⟨34, 10, false, ((mkRat (220223) 250000))⟩,
    ⟨6, 3, false, ((mkRat (381249) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (60003) 100000))⟩,
    ⟨7, 9, false, ((mkRat (880847) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (867403) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (183009) 200000))⟩,
    ⟨9, 0, true, ((mkRat (442579) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (243401) 500000))⟩,
    ⟨10, 4, false, ((mkRat (554343) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (277773) 500000))⟩,
    ⟨13, 7, false, ((mkRat (831079) 1000000))⟩,
    ⟨35, 8, true, ((mkRat (381041) 500000))⟩,
    ⟨16, 13, true, ((mkRat (42223) 125000))⟩,
    ⟨36, 1, false, ((mkRat (460441) 500000))⟩,
    ⟨18, 12, false, ((mkRat (108149) 125000))⟩,
    ⟨20, 6, true, ((mkRat (63821) 250000))⟩,
    ⟨22, 5, false, ((mkRat (522777) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (72267) 250000))⟩,
    ⟨23, 5, false, ((mkRat (5187) 10000))⟩,
    ⟨24, 5, true, ((mkRat (220347) 1000000))⟩,
    ⟨26, 12, true, ((mkRat (727909) 1000000))⟩,
    ⟨27, 7, true, ((mkRat (211069) 500000))⟩,
    ⟨28, 13, false, ((mkRat (111967) 200000))⟩,
    ⟨30, 0, true, ((mkRat (243401) 500000))⟩,
    ⟨30, 1, false, ((mkRat (183009) 200000))⟩],
    [((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]⟩⟩

def bittt_node_rpmpmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-71073703847) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-7694426911) 62500000000)),
    .box (0, 4, 5) false ((mkRat (-913141437) 10000000000)),
    .box (0, 4, 6) false ((mkRat (61564037671) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-102894493217) 200000000000)),
    .box (0, 6, 9) false ((mkRat (934011367) 250000000000)),
    .box (0, 7, 9) false ((mkRat (-230653103) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-138236277507) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-3446242479) 25000000000)),
    .box (1, 3, 9) true ((mkRat (91801745993) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-3118036711) 62500000000)),
    .box (1, 5, 8) true ((mkRat (-20480219213) 250000000000)),
    .box (1, 7, 9) false ((mkRat (-33228937297) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-42979294759) 250000000000)),
    .box (2, 4, 9) false ((mkRat (213382873) 31250000000)),
    .box (2, 5, 7) false ((mkRat (-1163834933) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (10647887471) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-7657694197) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-6956650309) 125000000000)),
    .box (2, 6, 8) false ((mkRat (2618269817) 125000000000)),
    .box (2, 6, 9) false ((mkRat (4261473691) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-1537438617) 62500000000)),
    .box (3, 5, 8) false ((mkRat (-167763829957) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (4207917583) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-10519151571) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-17929657487) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-176176513) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-6966538801) 1000000000000)),
    .box (5, 7, 9) false ((mkRat (27970149787) 500000000000)),
    .box (5, 8, 9) false ((mkRat (-22616481) 15625000000)),
    .box (6, 7, 9) false ((mkRat (128729309) 100000000000)),
    .box (6, 8, 9) false ((mkRat (-4581732927) 250000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 3, 7), [5, 9], 6, ((0, 6, 7), false)⟩ true ((mkRat (402171937133) 500000000000)),
    .capacity ⟨(0, 8, 9), [5], 6, ((0, 6, 8), false)⟩ false ((mkRat (8281393331) 12500000000)),
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (6935674859) 12500000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (243401) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (53632680147) 500000000000))),
    (.floor (0, 2, 8) true, ((mkRat (211126757603) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (452701867811) 500000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (7694426911) 62500000000))),
    (.floor (0, 4, 7) false, ((mkRat (426259962097) 1000000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (5328595453) 40000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (151905399201) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (183009) 200000))),
    (.cap (0, 2, 4) true .box, ((mkRat (183009) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989922450231) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (402171937133) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (93976478839) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (793816015039) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (103910359699) 125000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (63085333917) 125000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (141334574839) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (35105598099) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (140430488913) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (10617807093) 50000000000))),
    (.cap (3, 8, 9) true .box, ((mkRat (216500718907) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (121704612953) 200000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [48, 35, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (54043) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 14, 6, 10, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (153969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [5, 15, 9, 60, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (62047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 14, 61, 18, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (94589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 9, 14, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (37643) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [10, 15, 12, 14, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (41287) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [30, 7, 35, 5, 59], ⟨areaIndex (3, 4, 7), true, ((mkRat (172021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [30, 7, 35, 5, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (211853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 8, 36, 5, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (172021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 64, 37, 5, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (182901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [67, 37, 29, 38, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (25623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 10, 41, 7, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (74193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [30, 20, 36, 12, 59], ⟨areaIndex (4, 8, 9), true, ((mkRat (104649) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 63, 24, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (1928) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [28, 16, 37, 8, 29, 62, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (62537) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 19, 28, 15, 65, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (29923) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [62, 30, 20, 28, 15, 67, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (119841) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [7, 69, 34, 68, 70, 29, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (108473) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [7, 42, 34, 13, 70, 73, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (97631) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 7 9), [35, 16, 19, 32, 66, 43, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (132023) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 67, 19, 11, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (219349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 68], ⟨areaIndex (0, 3, 6), false, ((mkRat (357011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [65, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (445101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [73, 63, 13], ⟨areaIndex (0, 3, 6), true, ((mkRat (184323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [35, 48, 66], ⟨areaIndex (0, 7, 9), false, ((mkRat (499491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [69, 68, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (378393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 74], ⟨areaIndex (0, 7, 9), true, ((mkRat (76423) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [62, 15, 75], ⟨areaIndex (0, 8, 9), true, ((mkRat (30743) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 73, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (155537) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 79], ⟨areaIndex (3, 4, 7), true, ((mkRat (405349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 36, 71], ⟨areaIndex (3, 4, 8), true, ((mkRat (197649) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 31, 74], ⟨areaIndex (3, 5, 7), true, ((mkRat (76423) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [36, 33, 78], ⟨areaIndex (3, 6, 8), true, ((mkRat (318023) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [37, 76, 77], ⟨areaIndex (4, 5, 7), true, ((mkRat (9347) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 69, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (72123) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [17, 83], ⟨areaIndex (0, 6, 7), true, ((mkRat (5711) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 72, 64, 3, 66, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [47, 29, 68, 82, 70, 34, 41], ⟨areaIndex (6, 7, 8), true, ((mkRat (98203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [80, 73, 13, 63, 0, 23, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (1573) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [48, 90, 14, 63, 8, 70], ⟨areaIndex (0, 5, 8), true, ((mkRat (108019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 90, 14, 63, 16, 91, 96], ⟨areaIndex (5, 6, 8), true, ((mkRat (119991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 85, 66, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (101413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 85, 66, 84, 89, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (120443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 85, 66, 16, 91, 96], ⟨areaIndex (6, 8, 9), true, ((mkRat (17989) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 9, true⟩, [51, 39, 15, 64, 85, 79], ⟨areaIndex (5, 7, 9), true, ((mkRat (127137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [51, 39, 15, 64, 86, 101], ⟨areaIndex (5, 8, 9), true, ((mkRat (13013) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 17, 68, 70, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (24799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [83, 103, 15, 14, 7, 66], ⟨areaIndex (0, 3, 5), true, ((mkRat (8433) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [83, 103, 15, 14, 81, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (26511) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [83, 103, 15, 14, 47, 88, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (528509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [83, 103, 15, 14, 49, 34, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (612811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [108, 37, 73, 29, 5, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (196641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [108, 37, 73, 29, 55, 109], ⟨areaIndex (3, 6, 8), false, ((mkRat (140719) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, true⟩, [108, 37, 73, 29, 88, 92], ⟨areaIndex (4, 6, 7), true, ((mkRat (3099) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [108, 37, 73, 29, 89, 93], ⟨areaIndex (4, 6, 8), true, ((mkRat (30081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 101, 36, 30, 1, 2, 4], ⟨areaIndex (0, 2, 9), true, ((mkRat (5899) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, false⟩, [55, 101, 36, 30, 54, 41], ⟨areaIndex (4, 7, 9), false, ((mkRat (100761) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [111, 102, 36, 33, 48, 94, 70], ⟨areaIndex (0, 7, 9), false, ((mkRat (245223) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [112, 110, 94], ⟨areaIndex (0, 4, 7), true, ((mkRat (28961) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [113, 110, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (81993) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [14, 15, 103], ⟨areaIndex (0, 7, 9), true, ((mkRat (313137) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [98, 15, 104], ⟨areaIndex (0, 8, 9), true, ((mkRat (331149) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (213443) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 102], ⟨areaIndex (3, 6, 8), true, ((mkRat (36589) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [37, 113, 99], ⟨areaIndex (4, 5, 8), true, ((mkRat (66663) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 117, 2, 7, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (96203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [124, 15, 114, 14, 116], ⟨areaIndex (0, 2, 5), true, ((mkRat (27191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 14, 106, 70, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (27839) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 66, 14, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (17177) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [117, 15, 12, 14, 116], ⟨areaIndex (0, 4, 5), true, ((mkRat (43893) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 100], ⟨areaIndex (2, 3, 4), true, ((mkRat (114447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [121, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (31217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 128, 37, 5, 108], ⟨areaIndex (0, 4, 6), true, ((mkRat (197939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 6, 8⟩), [121, 37, 29, 123, 108], ⟨areaIndex (4, 6, 8), true, ((mkRat (13377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 117, 41, 7, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (153303) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 127, 97, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (63629) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [87, 16, 37, 8, 29, 126, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (32699) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 119, 87, 15, 88, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (72609) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [126, 30, 120, 87, 15, 121, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (77313) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 121, 119, 118, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (272411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 131], ⟨areaIndex (0, 3, 6), false, ((mkRat (87373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [88, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (63301) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [132, 131, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (424709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 136], ⟨areaIndex (0, 7, 9), true, ((mkRat (165609) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 135, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (79199) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 138], ⟨areaIndex (3, 4, 7), true, ((mkRat (458411) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 95, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (69449) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 132, 99], ⟨areaIndex (4, 5, 8), true, ((mkRat (346761) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [17, 116], ⟨areaIndex (0, 6, 7), true, ((mkRat (72621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 134, 128, 125, 66, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [139, 135, 13, 127, 0, 130, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (101393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [48, 145, 14, 127, 8, 133], ⟨areaIndex (0, 5, 8), true, ((mkRat (5649) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 145, 14, 127, 16, 122, 105], ⟨areaIndex (5, 6, 8), true, ((mkRat (1007) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 142, 66, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (190063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 142, 66, 141, 121, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (134421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 142, 66, 16, 122, 105], ⟨areaIndex (6, 8, 9), true, ((mkRat (51751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 39, 15, 128, 1, 129, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (108203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 17, 131, 133, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (49873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [116, 136, 15, 14, 140, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (1821) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [116, 136, 15, 14, 47, 144, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (254969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [116, 136, 15, 14, 48, 56], ⟨areaIndex (3, 5, 7), false, ((mkRat (539567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [116, 136, 15, 14, 49, 34, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (606781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [158, 37, 135, 29, 5, 157], ⟨areaIndex (0, 4, 6), true, ((mkRat (51659) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [158, 37, 135, 29, 158], ⟨areaIndex (3, 5, 6), false, ((mkRat (161969) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [158, 37, 135, 29, 54, 159], ⟨areaIndex (3, 6, 7), false, ((mkRat (544421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [158, 37, 135, 29, 55, 160], ⟨areaIndex (3, 6, 8), false, ((mkRat (17397) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [158, 37, 135, 29, 121, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (141093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [164, 154, 36, 33, 48, 147, 133], ⟨areaIndex (0, 7, 9), false, ((mkRat (121433) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [165, 161, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (440729) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [150, 15, 137], ⟨areaIndex (0, 8, 9), true, ((mkRat (180303) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (227421) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 154], ⟨areaIndex (3, 6, 8), true, ((mkRat (98251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 140, 2, 7, 47], ⟨areaIndex (0, 2, 7), true, ((mkRat (77771) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [171, 15, 114, 14, 166], ⟨areaIndex (0, 2, 5), true, ((mkRat (110593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 66, 14, 166], ⟨areaIndex (0, 3, 5), true, ((mkRat (173437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [140, 15, 12, 14, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (114917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (48853) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [169, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (498) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 174, 37, 5, 158], ⟨areaIndex (0, 4, 6), true, ((mkRat (207039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 151, 170, 37, 162], ⟨areaIndex (4, 6, 8), true, ((mkRat (29793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 140, 41, 7, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (159003) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 173, 149, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (63787) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [156, 173, 34, 13, 170, 14, 163], ⟨areaIndex (0, 5, 8), true, ((mkRat (114797) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [143, 16, 37, 8, 29, 181, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (131869) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [144, 172, 140, 155, 7, 180, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (196003) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 142, 143, 15, 144, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (157799) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [181, 30, 168, 143, 15, 169, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (168917) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 169, 142, 167, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (146761) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [183, 172, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (99899) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 177], ⟨areaIndex (0, 3, 6), false, ((mkRat (172471) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [144, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (55947) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [178, 177, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (112251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 184], ⟨areaIndex (0, 7, 9), true, ((mkRat (343799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [181, 15, 185], ⟨areaIndex (0, 8, 9), true, ((mkRat (188357) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 182, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (317869) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 186], ⟨areaIndex (3, 4, 7), true, ((mkRat (239761) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 148, 184], ⟨areaIndex (3, 5, 7), true, ((mkRat (45041) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 178, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (2299) 6250))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [17, 166], ⟨areaIndex (0, 6, 7), true, ((mkRat (146527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 180, 174, 172, 66, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (10957) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [188, 182, 13, 173, 0, 176, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (20389) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 195, 14, 173, 16, 170, 156], ⟨areaIndex (5, 6, 8), true, ((mkRat (129141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 191, 66, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (73509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 191, 66, 190, 169, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (288823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 191, 66, 16, 170, 156], ⟨areaIndex (6, 8, 9), true, ((mkRat (111503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 39, 15, 174, 1, 175, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (54961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 17, 177, 179, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (3137) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [166, 184, 15, 14, 187, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (2253) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [166, 184, 15, 14, 189, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (239993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [166, 184, 15, 14, 47, 194, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (250619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [166, 184, 15, 14, 48, 56], ⟨areaIndex (3, 5, 7), false, ((mkRat (268499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [166, 184, 15, 14, 49, 34, 57], ⟨areaIndex (3, 5, 8), false, ((mkRat (12071) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [208, 37, 182, 29, 5, 207], ⟨areaIndex (0, 4, 6), true, ((mkRat (212517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [208, 37, 182, 29, 208], ⟨areaIndex (3, 5, 6), false, ((mkRat (157619) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [208, 37, 182, 29, 54, 209], ⟨areaIndex (3, 6, 7), false, ((mkRat (541207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [208, 37, 182, 29, 55, 210], ⟨areaIndex (3, 6, 8), false, ((mkRat (27679) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [208, 37, 182, 29, 169, 196], ⟨areaIndex (4, 6, 8), true, ((mkRat (477) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [214, 203, 36, 33, 48, 197, 179], ⟨areaIndex (0, 7, 9), false, ((mkRat (482761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [183, 206, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (401653) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [215, 211, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (458157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (474823) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 203], ⟨areaIndex (3, 6, 8), true, ((mkRat (204503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [217, 15, 114, 14, 216], ⟨areaIndex (0, 2, 5), true, ((mkRat (113739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 66, 14, 216], ⟨areaIndex (0, 3, 5), true, ((mkRat (34901) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [189, 15, 12, 14, 216], ⟨areaIndex (0, 4, 5), true, ((mkRat (24147) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 201], ⟨areaIndex (2, 3, 4), true, ((mkRat (126313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 201, 30, 8, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (213751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [219, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (161701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 223, 37, 5, 208], ⟨areaIndex (0, 4, 6), true, ((mkRat (212791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 200, 220, 37, 212], ⟨areaIndex (4, 6, 8), true, ((mkRat (158761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 191, 189, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (166739) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 222, 199, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (63893) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [205, 222, 34, 13, 220, 14, 213], ⟨areaIndex (0, 5, 8), true, ((mkRat (118631) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [193, 16, 37, 8, 29, 231, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (33111) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [194, 221, 189, 204, 7, 230, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (41361) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [219, 221, 218, 204, 8, 230, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (24377) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 191, 193, 15, 194, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (82091) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [231, 30, 192, 193, 15, 219, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (176717) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 219, 191, 218, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (154323) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [233, 221, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (51693) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [234, 221, 231], ⟨areaIndex (0, 2, 8), true, ((mkRat (213693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 227], ⟨areaIndex (0, 3, 6), false, ((mkRat (171033) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [194, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (580581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [228, 227, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (58069) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 235], ⟨areaIndex (0, 7, 9), true, ((mkRat (175091) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [231, 15, 236], ⟨areaIndex (0, 8, 9), true, ((mkRat (97087) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 232, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (79611) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 237], ⟨areaIndex (3, 4, 7), true, ((mkRat (247323) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 198, 235], ⟨areaIndex (3, 5, 7), true, ((mkRat (11461) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 228, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (190451) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 8, 7, 9) false)) ⟨areaIndex (0, 6, 9), areaIndex (0, 7, 9), areaIndex (0, 6, 7), (mkRat (1023) 1000)⟩, [17, 216], ⟨areaIndex (0, 6, 7), true, ((mkRat (147337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 230, 223, 221, 66, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [240, 232, 13, 222, 0, 226, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (102339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 247, 14, 222, 16, 220, 205], ⟨areaIndex (5, 6, 8), true, ((mkRat (131139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 243, 66, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (180581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 243, 66, 242, 219, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (302191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 243, 66, 16, 220, 205], ⟨areaIndex (6, 8, 9), true, ((mkRat (116261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 39, 15, 223, 1, 224, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (55429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 17, 227, 229, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [216, 235, 15, 14, 238, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (11603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [216, 235, 15, 14, 241, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (245537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [216, 235, 15, 14, 47, 246, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (495317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [216, 235, 15, 14, 48, 56], ⟨areaIndex (3, 5, 7), false, ((mkRat (66919) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [216, 235, 15, 14, 49, 34, 225], ⟨areaIndex (3, 5, 8), false, ((mkRat (600951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [260, 37, 232, 29, 5, 259], ⟨areaIndex (0, 4, 6), true, ((mkRat (108049) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [260, 37, 232, 29, 260], ⟨areaIndex (3, 5, 6), false, ((mkRat (309317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [260, 37, 232, 29, 54, 261], ⟨areaIndex (3, 6, 7), false, ((mkRat (269487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [260, 37, 232, 29, 55, 262], ⟨areaIndex (3, 6, 8), false, ((mkRat (137829) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [260, 37, 232, 29, 219, 248], ⟨areaIndex (4, 6, 8), true, ((mkRat (160669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 254, 36, 30, 1, 2, 239], ⟨areaIndex (0, 2, 9), true, ((mkRat (23681) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [266, 255, 36, 33, 48, 249, 229], ⟨areaIndex (0, 7, 9), false, ((mkRat (479999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 252, 267, 37, 5, 222, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (41141) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [58, 252, 267, 37, 58], ⟨areaIndex (4, 6, 8), false, ((mkRat (76877) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [233, 258, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (83167) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [267, 263, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (469767) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 254], ⟨areaIndex (3, 4, 8), true, ((mkRat (488191) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 255], ⟨areaIndex (3, 6, 8), true, ((mkRat (209261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [272, 15, 268, 14, 269], ⟨areaIndex (0, 2, 5), true, ((mkRat (117273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 66, 14, 269], ⟨areaIndex (0, 3, 5), true, ((mkRat (175509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [241, 15, 12, 14, 269], ⟨areaIndex (0, 4, 5), true, ((mkRat (4939) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 253], ⟨areaIndex (2, 3, 4), true, ((mkRat (257091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [54, 253, 30, 7, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (41757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 253, 30, 8, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (208801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [274, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (163267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 278, 37, 5, 260], ⟨areaIndex (0, 4, 6), true, ((mkRat (54091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 252, 275, 37, 271], ⟨areaIndex (3, 5, 6), true, ((mkRat (132987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 252, 275, 37, 264], ⟨areaIndex (4, 6, 8), true, ((mkRat (82631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 243, 241, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (85907) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 277, 251, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (31993) 250000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [257, 277, 34, 13, 275, 14, 265], ⟨areaIndex (0, 5, 8), true, ((mkRat (121233) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [246, 16, 41, 270, 34, 283, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (18583) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [246, 276, 241, 256, 7, 287, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (213333) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [274, 276, 273, 256, 8, 287, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (100079) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 243, 245, 15, 246, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (10491) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [288, 30, 244, 245, 15, 274, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (182179) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 274, 243, 273, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (318001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [287, 276, 278], ⟨areaIndex (0, 2, 4), true, ((mkRat (98439) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [290, 276, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (211803) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [291, 276, 288], ⟨areaIndex (0, 2, 8), true, ((mkRat (54833) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 283], ⟨areaIndex (0, 3, 6), false, ((mkRat (680559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [246, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (119141) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [285, 283, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (237313) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 292], ⟨areaIndex (0, 7, 9), true, ((mkRat (5529) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [288, 15, 293], ⟨areaIndex (0, 8, 9), true, ((mkRat (99103) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 284, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (318987) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 294], ⟨areaIndex (3, 4, 7), true, ((mkRat (504001) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 250, 292], ⟨areaIndex (3, 5, 7), true, ((mkRat (370453) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 285, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (389401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 287, 278, 276, 66, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [298, 284, 13, 277, 0, 282, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (51301) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 305, 14, 277, 16, 275, 257], ⟨areaIndex (5, 6, 8), true, ((mkRat (132437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 301, 66, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (22343) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 301, 66, 300, 274, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (310981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 301, 66, 16, 275, 257], ⟨areaIndex (6, 8, 9), true, ((mkRat (238379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 39, 15, 278, 1, 279, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (111357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 17, 283, 286, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [269, 292, 15, 14, 296, 268], ⟨areaIndex (0, 2, 5), true, ((mkRat (118779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [269, 292, 15, 14, 299, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (6247) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [269, 292, 15, 14, 47, 304, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (245329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [269, 292, 15, 14, 48, 280], ⟨areaIndex (3, 5, 7), false, ((mkRat (533113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [269, 292, 15, 14, 49, 34, 281], ⟨areaIndex (3, 5, 8), false, ((mkRat (299021) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [317, 37, 284, 29, 5, 316], ⟨areaIndex (0, 4, 6), true, ((mkRat (109487) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [317, 37, 284, 29, 317], ⟨areaIndex (3, 5, 6), false, ((mkRat (152329) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [317, 37, 284, 29, 54, 318], ⟨areaIndex (3, 6, 7), false, ((mkRat (537001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [317, 37, 284, 29, 55, 319], ⟨areaIndex (3, 6, 8), false, ((mkRat (549333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [317, 37, 284, 29, 274, 306], ⟨areaIndex (4, 6, 8), true, ((mkRat (8317) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 311, 36, 30, 1, 295, 297], ⟨areaIndex (0, 2, 9), true, ((mkRat (23957) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [323, 312, 36, 33, 48, 289, 286], ⟨areaIndex (0, 7, 9), false, ((mkRat (29859) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 309, 324, 37, 5, 277, 8], ⟨areaIndex (0, 3, 6), true, ((mkRat (413601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [58, 309, 324, 37, 58], ⟨areaIndex (4, 6, 8), false, ((mkRat (383087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [290, 315, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (53139) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 66, 302], ⟨areaIndex (0, 3, 8), true, ((mkRat (140253) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [324, 320, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (239157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 311], ⟨areaIndex (3, 4, 8), true, ((mkRat (496981) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 312], ⟨areaIndex (3, 6, 8), true, ((mkRat (424379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [329, 15, 325, 14, 326], ⟨areaIndex (0, 2, 5), true, ((mkRat (120063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 66, 14, 326], ⟨areaIndex (0, 3, 5), true, ((mkRat (176337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [299, 15, 12, 14, 326], ⟨areaIndex (0, 4, 5), true, ((mkRat (12553) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 310], ⟨areaIndex (2, 3, 4), true, ((mkRat (259733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [54, 310, 30, 7, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (12871) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 330, 36, 5, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (212803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 310, 30, 330, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (102603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [332, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (164297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 336, 37, 5, 317], ⟨areaIndex (0, 4, 6), true, ((mkRat (219197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 309, 333, 37, 328], ⟨areaIndex (3, 5, 6), true, ((mkRat (5407) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 309, 333, 37, 321], ⟨areaIndex (4, 6, 8), true, ((mkRat (169973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 301, 299, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (43821) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 335, 308, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (128119) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [314, 335, 34, 13, 333, 14, 322], ⟨areaIndex (0, 5, 8), true, ((mkRat (24607) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [304, 16, 41, 327, 34, 342, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (18821) 125000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [37, 302, 40, 347, 39, 16, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (46771) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [304, 334, 299, 313, 7, 346, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (108979) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [332, 334, 331, 313, 330, 346, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (102421) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 301, 303, 15, 304, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (17011) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [347, 30, 302, 303, 15, 332, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (92993) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 332, 301, 331, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (64813) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [346, 334, 336], ⟨areaIndex (0, 2, 4), true, ((mkRat (249621) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [350, 334, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (431021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [351, 334, 347], ⟨areaIndex (0, 2, 8), true, ((mkRat (22397) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 342], ⟨areaIndex (0, 3, 6), false, ((mkRat (338863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [304, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (30253) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 339, 302], ⟨areaIndex (0, 3, 8), true, ((mkRat (140443) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [344, 342, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (48217) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 349], ⟨areaIndex (0, 6, 9), true, ((mkRat (139771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 352], ⟨areaIndex (0, 7, 9), true, ((mkRat (35611) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [347, 15, 353], ⟨areaIndex (0, 8, 9), true, ((mkRat (402021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 343, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (12847) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 354], ⟨areaIndex (3, 4, 7), true, ((mkRat (102013) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 307, 352], ⟨areaIndex (3, 5, 7), true, ((mkRat (372731) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 344, 309], ⟨areaIndex (4, 5, 8), true, ((mkRat (39541) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 40, 349], ⟨areaIndex (4, 5, 9), true, ((mkRat (139771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 346, 336, 334, 339, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (54887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [358, 343, 13, 335, 0, 341, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (102783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 367, 14, 335, 16, 333, 314], ⟨areaIndex (5, 6, 8), true, ((mkRat (133247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 363, 339, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (177617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 363, 339, 361, 332, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (79213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 363, 339, 16, 333, 314], ⟨areaIndex (6, 8, 9), true, ((mkRat (48409) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 369, 15, 336, 1, 337, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (111653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 362, 342, 345, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (20441) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [326, 352, 15, 14, 356, 325], ⟨areaIndex (0, 2, 5), true, ((mkRat (121213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [326, 352, 15, 14, 7, 339], ⟨areaIndex (0, 3, 5), true, ((mkRat (88261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [326, 352, 15, 14, 359, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (252881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [326, 352, 15, 14, 47, 366, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (487121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [326, 352, 15, 14, 48, 338], ⟨areaIndex (3, 5, 7), false, ((mkRat (265639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [326, 352, 15, 14, 49, 34, 340], ⟨areaIndex (3, 5, 8), false, ((mkRat (595729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [381, 37, 343, 29, 5, 380], ⟨areaIndex (0, 4, 6), true, ((mkRat (221137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [381, 37, 343, 29, 381], ⟨areaIndex (3, 5, 6), false, ((mkRat (301121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [381, 37, 343, 29, 54, 382], ⟨areaIndex (3, 6, 7), false, ((mkRat (133863) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [381, 37, 343, 29, 55, 383], ⟨areaIndex (3, 6, 8), false, ((mkRat (273891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [381, 37, 343, 29, 332, 368], ⟨areaIndex (4, 6, 8), true, ((mkRat (170373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 374, 36, 30, 1, 355, 357], ⟨areaIndex (0, 2, 9), true, ((mkRat (96909) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 374, 36, 30, 5, 360], ⟨areaIndex (0, 3, 9), true, ((mkRat (3327) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [387, 375, 36, 33, 48, 348, 345], ⟨areaIndex (0, 7, 9), false, ((mkRat (475907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 372, 388, 37, 5, 379, 360], ⟨areaIndex (0, 3, 6), true, ((mkRat (26029) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [58, 372, 388, 37, 58], ⟨areaIndex (4, 6, 8), false, ((mkRat (382277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [350, 378, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (432171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 390, 364], ⟨areaIndex (0, 3, 8), true, ((mkRat (707949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [388, 384, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (48451) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 374], ⟨areaIndex (3, 4, 8), true, ((mkRat (125713) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 375], ⟨areaIndex (3, 6, 8), true, ((mkRat (85609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [394, 15, 389, 14, 391], ⟨areaIndex (0, 2, 5), true, ((mkRat (15291) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 390, 14, 391], ⟨areaIndex (0, 3, 5), true, ((mkRat (44307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [359, 15, 12, 14, 391], ⟨areaIndex (0, 4, 5), true, ((mkRat (253857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 373], ⟨areaIndex (2, 3, 4), true, ((mkRat (261381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [54, 373, 30, 7, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (51047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 395, 36, 5, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (26711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 373, 30, 395, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (202771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [397, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (32997) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 401, 37, 5, 381], ⟨areaIndex (0, 4, 6), true, ((mkRat (221323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 372, 398, 37, 393], ⟨areaIndex (3, 5, 6), true, ((mkRat (2731) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 372, 398, 37, 385], ⟨areaIndex (4, 6, 8), true, ((mkRat (21669) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 363, 359, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (177427) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 400, 371, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (128267) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [377, 400, 34, 13, 398, 14, 386], ⟨areaIndex (0, 5, 8), true, ((mkRat (62163) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [366, 16, 41, 392, 34, 407, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (4751) 31250))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [37, 364, 40, 412, 369, 16, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (47207) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [366, 399, 359, 376, 7, 411, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (110599) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [397, 399, 396, 376, 395, 411, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (208517) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 363, 365, 15, 366, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (172193) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [412, 30, 364, 365, 15, 397, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (94677) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 397, 363, 396, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (65619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [411, 399, 401], ⟨areaIndex (0, 2, 4), true, ((mkRat (126113) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [415, 399, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (218263) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [416, 399, 412], ⟨areaIndex (0, 2, 8), true, ((mkRat (455171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 407], ⟨areaIndex (0, 3, 6), false, ((mkRat (1689) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [366, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (152781) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 404, 364], ⟨areaIndex (0, 3, 8), true, ((mkRat (708709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [409, 407, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (19507) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 414], ⟨areaIndex (0, 6, 9), true, ((mkRat (140207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 417], ⟨areaIndex (0, 7, 9), true, ((mkRat (358193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [412, 15, 418], ⟨areaIndex (0, 8, 9), true, ((mkRat (10167) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 408, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (6451) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 419], ⟨areaIndex (3, 4, 7), true, ((mkRat (102819) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 370, 417], ⟨areaIndex (3, 5, 7), true, ((mkRat (374967) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 40, 414], ⟨areaIndex (4, 5, 9), true, ((mkRat (140207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 411, 401, 399, 404, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [423, 408, 13, 400, 0, 406, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (102909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 432, 14, 400, 16, 398, 377], ⟨areaIndex (5, 6, 8), true, ((mkRat (66883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 428, 404, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (353151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 428, 404, 426, 397, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (321149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 428, 404, 16, 398, 377], ⟨areaIndex (6, 8, 9), true, ((mkRat (30581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 433, 15, 401, 1, 402, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (111837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 427, 407, 410, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (20489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [391, 417, 15, 14, 421, 389], ⟨areaIndex (0, 2, 5), true, ((mkRat (123179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [391, 417, 15, 14, 7, 404], ⟨areaIndex (0, 3, 5), true, ((mkRat (177377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [391, 417, 15, 14, 424, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (127521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [391, 417, 15, 14, 47, 431, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (484393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [391, 417, 15, 14, 48, 403], ⟨areaIndex (3, 5, 7), false, ((mkRat (264941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [391, 417, 15, 14, 49, 34, 405], ⟨areaIndex (3, 5, 8), false, ((mkRat (296963) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [445, 37, 408, 29, 5, 444], ⟨areaIndex (0, 4, 6), true, ((mkRat (222797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [445, 37, 408, 29, 445], ⟨areaIndex (3, 5, 6), false, ((mkRat (298393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [445, 37, 408, 29, 54, 446], ⟨areaIndex (3, 6, 7), false, ((mkRat (106849) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [445, 37, 408, 29, 55, 447], ⟨areaIndex (3, 6, 8), false, ((mkRat (273283) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 438, 36, 30, 1, 420, 422], ⟨areaIndex (0, 2, 9), true, ((mkRat (97733) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 438, 36, 30, 5, 425], ⟨areaIndex (0, 3, 9), true, ((mkRat (213789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [451, 439, 36, 33, 48, 413, 410], ⟨areaIndex (0, 7, 9), false, ((mkRat (237281) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 436, 409, 37, 5, 443, 425], ⟨areaIndex (0, 3, 6), true, ((mkRat (83723) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [58, 436, 409, 37, 58], ⟨areaIndex (4, 6, 8), false, ((mkRat (190879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [415, 442, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (437377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 453, 429], ⟨areaIndex (0, 3, 8), true, ((mkRat (713469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [409, 448, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (489149) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 438], ⟨areaIndex (3, 4, 8), true, ((mkRat (507149) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 439], ⟨areaIndex (3, 6, 8), true, ((mkRat (53831) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [457, 15, 452, 14, 454], ⟨areaIndex (0, 2, 5), true, ((mkRat (62009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 453, 14, 454], ⟨areaIndex (0, 3, 5), true, ((mkRat (177899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [424, 15, 12, 14, 454], ⟨areaIndex (0, 4, 5), true, ((mkRat (51153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 437], ⟨areaIndex (2, 3, 4), true, ((mkRat (262923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [54, 437, 30, 7, 5], ⟨areaIndex (3, 7, 9), false, ((mkRat (202573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 458, 36, 5, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (214419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 437, 30, 458, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (200589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [460, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (10343) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 464, 37, 5, 445], ⟨areaIndex (0, 4, 6), true, ((mkRat (27867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 436, 461, 37, 456], ⟨areaIndex (3, 5, 6), true, ((mkRat (17187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 436, 461, 37, 449], ⟨areaIndex (4, 6, 8), true, ((mkRat (17591) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 428, 424, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (178931) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 463, 435, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (64189) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [441, 463, 34, 13, 461, 14, 450], ⟨areaIndex (0, 5, 8), true, ((mkRat (31317) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [431, 16, 41, 455, 34, 470, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (30613) 200000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [37, 429, 40, 475, 433, 16, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (23793) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [431, 462, 424, 440, 7, 474, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (223449) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [460, 462, 459, 440, 458, 474, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (211323) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 428, 430, 15, 431, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (34749) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [475, 30, 429, 430, 15, 460, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (191923) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 460, 428, 459, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (165653) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [474, 462, 464], ⟨areaIndex (0, 2, 4), true, ((mkRat (508161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [478, 462, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (440467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [479, 462, 475], ⟨areaIndex (0, 2, 8), true, ((mkRat (460609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [29, 47, 470], ⟨areaIndex (0, 3, 6), false, ((mkRat (673987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [431, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (307577) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 467, 429], ⟨areaIndex (0, 3, 8), true, ((mkRat (714099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [472, 470, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (245923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 477], ⟨areaIndex (0, 6, 9), true, ((mkRat (70293) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 480], ⟨areaIndex (0, 7, 9), true, ((mkRat (71949) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [475, 15, 481], ⟨areaIndex (0, 8, 9), true, ((mkRat (410191) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 471, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (40437) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 482], ⟨areaIndex (3, 4, 7), true, ((mkRat (258653) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 434, 480], ⟨areaIndex (3, 5, 7), true, ((mkRat (188331) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 40, 477], ⟨areaIndex (4, 5, 9), true, ((mkRat (70293) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 474, 464, 462, 467, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (55017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [486, 471, 13, 463, 0, 469, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (51501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 495, 14, 463, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (167341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 495, 14, 463, 16, 461, 441], ⟨areaIndex (5, 6, 8), true, ((mkRat (8383) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [48, 35, 491, 467, 48], ⟨areaIndex (0, 3, 9), false, ((mkRat (351599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 491, 467, 489, 460, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (40543) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 491, 467, 16, 461, 441], ⟨areaIndex (6, 8, 9), true, ((mkRat (246531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 496, 15, 464, 1, 465, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (11201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 490, 470, 473, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (102613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [454, 480, 15, 14, 484, 452], ⟨areaIndex (0, 2, 5), true, ((mkRat (124623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [454, 480, 15, 14, 7, 467], ⟨areaIndex (0, 3, 5), true, ((mkRat (178023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [454, 480, 15, 14, 487, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (51311) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [454, 480, 15, 14, 47, 494, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (482331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 7, true⟩, [454, 480, 15, 14, 48, 466], ⟨areaIndex (3, 5, 7), false, ((mkRat (132197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [454, 480, 15, 14, 49, 34, 468], ⟨areaIndex (3, 5, 8), false, ((mkRat (296259) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [509, 37, 471, 29, 47, 499], ⟨areaIndex (0, 3, 6), false, ((mkRat (672713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [509, 37, 471, 29, 5, 508], ⟨areaIndex (0, 4, 6), true, ((mkRat (224041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [509, 37, 471, 29, 509], ⟨areaIndex (3, 5, 6), false, ((mkRat (296331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [509, 37, 471, 29, 54, 510], ⟨areaIndex (3, 6, 7), false, ((mkRat (133329) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [509, 37, 471, 29, 55, 511], ⟨areaIndex (3, 6, 8), false, ((mkRat (545629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 502, 36, 30, 1, 483, 485], ⟨areaIndex (0, 2, 9), true, ((mkRat (196677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 502, 36, 30, 5, 488], ⟨areaIndex (0, 3, 9), true, ((mkRat (107251) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [516, 503, 36, 33, 48, 476, 473], ⟨areaIndex (0, 7, 9), false, ((mkRat (118391) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 500, 472, 37, 5, 507, 488], ⟨areaIndex (0, 3, 6), true, ((mkRat (420277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [58, 500, 472, 37, 58], ⟨areaIndex (4, 6, 8), false, ((mkRat (95349) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [478, 506, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (27567) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 518, 492], ⟨areaIndex (0, 3, 8), true, ((mkRat (717693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [472, 513, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (492951) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 502], ⟨areaIndex (3, 4, 8), true, ((mkRat (63793) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 503], ⟨areaIndex (3, 6, 8), true, ((mkRat (432531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [522, 15, 517, 14, 519], ⟨areaIndex (0, 2, 5), true, ((mkRat (125243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 518, 14, 519], ⟨areaIndex (0, 3, 5), true, ((mkRat (89207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [487, 15, 12, 14, 519], ⟨areaIndex (0, 4, 5), true, ((mkRat (51419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [27, 5, 30, 1, 501], ⟨areaIndex (2, 3, 4), true, ((mkRat (264083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 523, 36, 5, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (107489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [55, 501, 30, 523, 5], ⟨areaIndex (3, 8, 9), false, ((mkRat (198951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [525, 0, 26, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (82931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [29, 529, 37, 5, 509], ⟨areaIndex (0, 4, 6), true, ((mkRat (44829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 500, 526, 37, 521], ⟨areaIndex (3, 5, 6), true, ((mkRat (69087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 500, 526, 37, 514], ⟨areaIndex (4, 6, 8), true, ((mkRat (177839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [41, 491, 487, 44, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (179961) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 528, 498, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (64231) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 6 7 8), [505, 528, 34, 13, 526, 14, 515], ⟨areaIndex (0, 5, 8), true, ((mkRat (12597) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [494, 16, 41, 520, 34, 534, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (15387) 100000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [37, 492, 40, 539, 496, 16, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (19151) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [494, 527, 487, 504, 7, 538, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (225113) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [525, 527, 524, 504, 523, 538, 47], ⟨areaIndex (2, 5, 8), true, ((mkRat (5337) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 491, 493, 15, 494, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (174897) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [539, 30, 492, 493, 15, 525, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (7753) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 525, 491, 524, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (333743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [538, 527, 529], ⟨areaIndex (0, 2, 4), true, ((mkRat (1277) 2500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [542, 527, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (110839) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [543, 527, 539], ⟨areaIndex (0, 2, 8), true, ((mkRat (464693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [494, 5, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (123673) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 531, 492], ⟨areaIndex (0, 3, 8), true, ((mkRat (718169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [536, 534, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (61873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 541], ⟨areaIndex (0, 6, 9), true, ((mkRat (56351) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 544], ⟨areaIndex (0, 7, 9), true, ((mkRat (360897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [539, 15, 545], ⟨areaIndex (0, 8, 9), true, ((mkRat (82559) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [29, 535, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (162087) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 546], ⟨areaIndex (3, 4, 7), true, ((mkRat (519743) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 497, 544], ⟨areaIndex (3, 5, 7), true, ((mkRat (377931) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [37, 40, 541], ⟨areaIndex (4, 5, 9), true, ((mkRat (56351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [46, 538, 529, 527, 531, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (27531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [512, 535, 13, 528, 0, 533, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (3221) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 558, 14, 528, 16, 526, 505], ⟨areaIndex (5, 6, 8), true, ((mkRat (134389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 35, 554, 531, 552, 525, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (163367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [48, 35, 554, 531, 16, 526, 505], ⟨areaIndex (6, 8, 9), true, ((mkRat (247911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [51, 559, 15, 529, 1, 530, 27], ⟨areaIndex (2, 3, 5), true, ((mkRat (112139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [51, 40, 553, 534, 537, 41, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (12841) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 2, false⟩, [519, 544, 15, 14, 548, 517], ⟨areaIndex (0, 2, 5), true, ((mkRat (125691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [519, 544, 15, 14, 7, 531], ⟨areaIndex (0, 3, 5), true, ((mkRat (178507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 4, true⟩, [519, 544, 15, 14, 550, 12], ⟨areaIndex (0, 4, 5), true, ((mkRat (128863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 4, true⟩, [519, 544, 15, 14, 47, 557, 30], ⟨areaIndex (3, 4, 5), false, ((mkRat (240391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 3, 8, true⟩, [519, 544, 15, 14, 49, 34, 532], ⟨areaIndex (3, 5, 8), false, ((mkRat (73933) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [570, 37, 535, 29, 5, 569], ⟨areaIndex (0, 4, 6), true, ((mkRat (224989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 5, false⟩, [570, 37, 535, 29, 570], ⟨areaIndex (3, 5, 6), false, ((mkRat (147391) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [570, 37, 535, 29, 55, 571], ⟨areaIndex (3, 6, 8), false, ((mkRat (544921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [55, 563, 36, 30, 1, 547, 549], ⟨areaIndex (0, 2, 9), true, ((mkRat (3087) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [55, 563, 36, 30, 5, 551], ⟨areaIndex (0, 3, 9), true, ((mkRat (215041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 7, false⟩, [574, 564, 36, 33, 48, 540, 537], ⟨areaIndex (0, 7, 9), false, ((mkRat (472821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 562, 536, 37, 5, 568, 551], ⟨areaIndex (0, 3, 6), true, ((mkRat (210757) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 5), [542, 567, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (110951) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [36, 576, 555], ⟨areaIndex (0, 3, 8), true, ((mkRat (180209) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [536, 572, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (123957) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 36, 563], ⟨areaIndex (3, 4, 8), true, ((mkRat (256367) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [36, 33, 564], ⟨areaIndex (3, 6, 8), true, ((mkRat (433911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 7, 9⟩), [579, 15, 575, 14, 577], ⟨areaIndex (0, 2, 5), true, ((mkRat (15769) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [7, 15, 576, 14, 577], ⟨areaIndex (0, 3, 5), true, ((mkRat (447) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 9⟩), [550, 15, 12, 14, 577], ⟨areaIndex (0, 4, 5), true, ((mkRat (258131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [30, 580, 36, 5, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (43079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [29, 562, 583, 37, 573], ⟨areaIndex (4, 6, 8), true, ((mkRat (179291) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [21, 585, 561, 1, 22, 5, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (5141) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [557, 584, 550, 565, 7, 589, 47], ⟨areaIndex (2, 5, 7), true, ((mkRat (226387) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [14, 30, 554, 556, 15, 557, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (175749) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 44, 582, 554, 581, 35, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (335571) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 6 8), [578, 44, 583, 554, 16, 35, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (217551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [589, 584, 586], ⟨areaIndex (0, 2, 4), true, ((mkRat (64101) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [590, 584, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (445539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [36, 587, 555], ⟨areaIndex (0, 3, 8), true, ((mkRat (72119) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [14, 15, 591], ⟨areaIndex (0, 7, 9), true, ((mkRat (361749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 35, 592], ⟨areaIndex (3, 4, 7), true, ((mkRat (521571) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [35, 560, 591], ⟨areaIndex (3, 5, 7), true, ((mkRat (378873) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [35, 33, 593], ⟨areaIndex (3, 6, 7), true, ((mkRat (403551) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [37, 588, 562], ⟨areaIndex (4, 5, 8), true, ((mkRat (10167) 25000))⟩⟩,
    ⟨.relation (.contact 0), [594], ⟨areaIndex (0, 1, 3), true, ((mkRat (64101) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [48, 599, 14, 585, 48], ⟨areaIndex (0, 3, 5), false, ((mkRat (332471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [48, 599, 14, 585, 16, 583, 566], ⟨areaIndex (5, 6, 8), true, ((mkRat (134579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 5, 0, 3, false⟩, [577, 591, 15, 14, 7, 587], ⟨areaIndex (0, 3, 5), true, ((mkRat (17887) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [58, 604, 588, 37, 5, 605, 596], ⟨areaIndex (0, 3, 6), true, ((mkRat (42243) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 595 (0, 2, 7) true, [((mkRat (-445539) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 594 (0, 2, 4) true, [((mkRat (-64101) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 7 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 602 (0, 1, 3) false, [((mkRat (-64101) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 34 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 598 (3, 4, 7) false, [((mkRat (-1521571) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 582 (3, 4, 8) false, [((mkRat (-756367) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 41 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 599 (3, 5, 7) false, [((mkRat (-378873) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 601 (4, 5, 8) true, [((mkRat (-10167) 25000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 600 (3, 6, 7) false, [((mkRat (-403551) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 588 (4, 6, 8) true, [((mkRat (-179291) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 44 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 592 (4, 7, 9) false, [((mkRat (-335571) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 36 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 37 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 603 (0, 3, 5) true, [((mkRat (332471) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 14 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 15 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 606 (0, 3, 6) true, [((mkRat (-42243) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 597 (0, 7, 9) false, [((mkRat (-361749) 1000000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 583 (3, 6, 8) false, [((mkRat (-433911) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 27 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (50817) 500000))⟩,
    ⟨1, 1, true, ((mkRat (505807) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (64101) 125000))⟩,
    ⟨3, 2, false, ((mkRat (12259) 50000))⟩,
    ⟨3, 9, true, ((mkRat (771453) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (64101) 125000))⟩,
    ⟨5, 3, true, ((mkRat (50817) 500000))⟩,
    ⟨6, 10, false, ((mkRat (880649) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (82661) 250000))⟩,
    ⟨7, 8, true, ((mkRat (200341) 250000))⟩,
    ⟨8, 3, false, ((mkRat (309909) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (336187) 500000))⟩,
    ⟨9, 9, false, ((mkRat (880619) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (175693) 200000))⟩,
    ⟨10, 0, false, ((mkRat (903047) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (51859) 100000))⟩,
    ⟨11, 5, false, ((mkRat (103227) 200000))⟩,
    ⟨12, 4, false, ((mkRat (513633) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (477957) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (481953) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (15397) 20000))⟩,
    ⟨16, 8, true, ((mkRat (822823) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (339963) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (271621) 500000))⟩,
    ⟨19, 12, false, ((mkRat (54051) 62500))⟩,
    ⟨20, 6, true, ((mkRat (276247) 1000000))⟩,
    ⟨21, 5, false, ((mkRat (114601) 250000))⟩,
    ⟨22, 4, true, ((mkRat (77873) 250000))⟩,
    ⟨22, 5, false, ((mkRat (218343) 500000))⟩,
    ⟨23, 5, true, ((mkRat (114993) 500000))⟩,
    ⟨24, 7, true, ((mkRat (225253) 500000))⟩,
    ⟨25, 12, true, ((mkRat (728551) 1000000))⟩,
    ⟨26, 13, false, ((mkRat (242959) 500000))⟩,
    ⟨27, 6, false, ((mkRat (470651) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (51859) 100000))⟩,
    ⟨28, 1, false, ((mkRat (903047) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (12873) 125000))⟩,
    ⟨3, 2, false, ((mkRat (56701) 250000))⟩,
    ⟨3, 9, true, ((mkRat (778737) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (12873) 125000))⟩,
    ⟨6, 10, false, ((mkRat (880407) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (38601) 125000))⟩,
    ⟨8, 10, true, ((mkRat (674583) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (7043) 8000))⟩,
    ⟨9, 11, true, ((mkRat (111279) 125000))⟩,
    ⟨10, 0, false, ((mkRat (448301) 500000))⟩,
    ⟨11, 1, true, ((mkRat (139617) 250000))⟩,
    ⟨12, 4, false, ((mkRat (128159) 250000))⟩,
    ⟨15, 7, false, ((mkRat (384689) 500000))⟩,
    ⟨16, 8, true, ((mkRat (165053) 200000))⟩,
    ⟨17, 13, true, ((mkRat (68369) 200000))⟩,
    ⟨29, 1, false, ((mkRat (439343) 500000))⟩,
    ⟨19, 12, false, ((mkRat (432239) 500000))⟩,
    ⟨20, 6, true, ((mkRat (286209) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (160613) 500000))⟩,
    ⟨22, 5, false, ((mkRat (434179) 1000000))⟩,
    ⟨23, 5, true, ((mkRat (234603) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (7061) 15625))⟩,
    ⟨25, 12, true, ((mkRat (182301) 250000))⟩,
    ⟨26, 12, true, ((mkRat (731349) 1000000))⟩,
    ⟨26, 13, false, ((mkRat (60483) 125000))⟩,
    ⟨27, 6, false, ((mkRat (234877) 500000))⟩,
    ⟨28, 0, true, ((mkRat (139617) 250000))⟩,
    ⟨0, 2, true, ((mkRat (105839) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (225837) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (156269) 200000))⟩,
    ⟨5, 3, true, ((mkRat (25931) 250000))⟩,
    ⟨6, 10, false, ((mkRat (879929) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (61301) 200000))⟩,
    ⟨8, 10, true, ((mkRat (169287) 250000))⟩,
    ⟨9, 9, false, ((mkRat (880187) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (89367) 100000))⟩,
    ⟨10, 0, false, ((mkRat (223663) 250000))⟩,
    ⟨11, 1, true, ((mkRat (288149) 500000))⟩,
    ⟨12, 4, false, ((mkRat (1596) 3125))⟩,
    ⟨15, 7, false, ((mkRat (96127) 125000))⟩,
    ⟨16, 8, true, ((mkRat (828319) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (344803) 1000000))⟩,
    ⟨29, 1, false, ((mkRat (874709) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (863903) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (72717) 250000))⟩,
    ⟨22, 4, true, ((mkRat (326437) 1000000))⟩,
    ⟨22, 5, false, ((mkRat (17217) 40000))⟩,
    ⟨23, 5, true, ((mkRat (237939) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (90643) 200000))⟩,
    ⟨26, 12, true, ((mkRat (29419) 40000))⟩,
    ⟨26, 13, false, ((mkRat (481273) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (234041) 500000))⟩,
    ⟨28, 0, true, ((mkRat (288149) 500000))⟩],
    [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]⟩⟩

def bittt_node_rpmpmmppmStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmppmStage0SignData1 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmppmStage0Facts1 : List SFact := bittt_node_rpmpmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts0
theorem bittt_node_rpmpmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts0 bittt_node_rpmpmmppmStage0SignData1 = some bittt_node_rpmpmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0SignData2 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmppmStage0Facts2 : List SFact := bittt_node_rpmpmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts1
theorem bittt_node_rpmpmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts1 bittt_node_rpmpmmppmStage0SignData2 = some bittt_node_rpmpmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0SignData3 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmppmStage0Facts3 : List SFact := bittt_node_rpmpmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts2
theorem bittt_node_rpmpmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts2 bittt_node_rpmpmmppmStage0SignData3 = some bittt_node_rpmpmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0SignData4 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmppmStage0Facts4 : List SFact := bittt_node_rpmpmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts3
theorem bittt_node_rpmpmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts3 bittt_node_rpmpmmppmStage0SignData4 = some bittt_node_rpmpmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0SignData5 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmppmStage0Facts5 : List SFact := bittt_node_rpmpmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts4
theorem bittt_node_rpmpmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts4 bittt_node_rpmpmmppmStage0SignData5 = some bittt_node_rpmpmmppmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0SignData6 : List SignStep := (bittt_node_rpmpmmppmStage0.signs.drop 40).take 2
def bittt_node_rpmpmmppmStage0Facts6 : List SFact := bittt_node_rpmpmmppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage0Facts5
theorem bittt_node_rpmpmmppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts5 bittt_node_rpmpmmppmStage0SignData6 = some bittt_node_rpmpmmppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts0 bittt_node_rpmpmmppmStage0.signs = some bittt_node_rpmpmmppmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmppmStage0SignData1 ++ (bittt_node_rpmpmmppmStage0SignData2 ++ (bittt_node_rpmpmmppmStage0SignData3 ++ (bittt_node_rpmpmmppmStage0SignData4 ++ (bittt_node_rpmpmmppmStage0SignData5 ++ (bittt_node_rpmpmmppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts0 steps = some bittt_node_rpmpmmppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmppmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmppmStage0Signs5_checked (bittt_node_rpmpmmppmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmppmStage0.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Seeds_checked : bittt_node_rpmpmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage0Seeds0_checked, bittt_node_rpmpmmppmStage0Seeds1_checked, bittt_node_rpmpmmppmStage0Seeds2_checked, bittt_node_rpmpmmppmStage0Seeds3_checked, bittt_node_rpmpmmppmStage0Seeds4_checked, bittt_node_rpmpmmppmStage0Seeds5_checked, bittt_node_rpmpmmppmStage0Seeds6_checked, bittt_node_rpmpmmppmStage0Seeds7_checked]

def bittt_node_rpmpmmppmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (907) 1000))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨79, false, ((mkRat (589124739957) 1000000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (12801) 20000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨479, false, ((mkRat (529769) 1000000))⟩,
    ⟨489, false, ((mkRat (529763) 1000000))⟩,
    ⟨35, true, ((mkRat (31059) 250000))⟩,
    ⟨45, true, ((mkRat (153599) 1000000))⟩,
    ⟨347, true, ((mkRat (1569) 5000))⟩,
    ⟨348, true, ((mkRat (1569) 5000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (129681) 1000000))⟩,
    ⟨78, true, ((mkRat (63211) 500000))⟩,
    ⟨479, true, ((mkRat (199293) 1000000))⟩,
    ⟨379, false, ((mkRat (61843) 200000))⟩,
    ⟨489, true, ((mkRat (199293) 1000000))⟩,
    ⟨389, false, ((mkRat (309211) 1000000))⟩,
    ⟨356, true, ((mkRat (51487) 500000))⟩,
    ⟨689, true, ((mkRat (14867) 125000))⟩,
    ⟨579, true, ((mkRat (58341) 500000))⟩,
    ⟨589, true, ((mkRat (58341) 500000))⟩,
    ⟨46, true, ((mkRat (132403) 1000000))⟩,
    ⟨36, false, ((mkRat (191487) 250000))⟩,
    ⟨79, false, ((mkRat (133497) 250000))⟩,
    ⟨89, false, ((mkRat (335341) 500000))⟩,
    ⟨47, true, ((mkRat (71861) 200000))⟩,
    ⟨48, true, ((mkRat (222611) 1000000))⟩,
    ⟨79, true, ((mkRat (151341) 500000))⟩,
    ⟨89, true, ((mkRat (151341) 500000))⟩,
    ⟨345, true, ((mkRat (144487) 500000))⟩,
    ⟨347, true, ((mkRat (385293) 1000000))⟩,
    ⟨348, true, ((mkRat (385293) 1000000))⟩,
    ⟨357, true, ((mkRat (151341) 500000))⟩,
    ⟨368, true, ((mkRat (38117) 125000))⟩,
    ⟨359, true, ((mkRat (831) 8000))⟩,
    ⟨145, true, ((mkRat (97453) 1000000))⟩,
    ⟨25, false, ((mkRat (504907) 1000000))⟩,
    ⟨58, true, ((mkRat (48573) 500000))⟩,
    ⟨39, false, ((mkRat (13449) 31250))⟩,
    ⟨489, true, ((mkRat (107347) 500000))⟩,
    ⟨19, false, ((mkRat (175807) 200000))⟩,
    ⟨579, true, ((mkRat (15091) 125000))⟩,
    ⟨589, true, ((mkRat (122407) 1000000))⟩,
    ⟨678, true, ((mkRat (96643) 1000000))⟩,
    ⟨35, true, ((mkRat (9721) 62500))⟩,
    ⟨45, true, ((mkRat (45861) 250000))⟩,
    ⟨345, false, ((mkRat (281371) 500000))⟩,
    ⟨357, false, ((mkRat (592171) 1000000))⟩,
    ⟨358, false, ((mkRat (332527) 500000))⟩,
    ⟨26, false, ((mkRat (819423) 1000000))⟩,
    ⟨46, true, ((mkRat (33763) 200000))⟩,
    ⟨368, false, ((mkRat (294547) 500000))⟩,
    ⟨467, true, ((mkRat (54891) 500000))⟩,
    ⟨468, true, ((mkRat (54891) 500000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨689, true, ((mkRat (136847) 1000000))⟩,
    ⟨79, false, ((mkRat (265297) 500000))⟩,
    ⟨47, true, ((mkRat (371597) 1000000))⟩,
    ⟨79, true, ((mkRat (38341) 125000))⟩,
    ⟨89, true, ((mkRat (312553) 1000000))⟩,
    ⟨348, true, ((mkRat (200347) 500000))⟩,
    ⟨368, true, ((mkRat (322847) 1000000))⟩,
    ⟨458, true, ((mkRat (147891) 500000))⟩,
    ⟨58, true, ((mkRat (101937) 1000000))⟩,
    ⟨35, true, ((mkRat (156531) 1000000))⟩,
    ⟨45, true, ((mkRat (46693) 250000))⟩,
    ⟨234, true, ((mkRat (40239) 200000))⟩,
    ⟨134, true, ((mkRat (17433) 125000))⟩,
    ⟨46, true, ((mkRat (33873) 200000))⟩,
    ⟨468, true, ((mkRat (115101) 1000000))⟩,
    ⟨78, true, ((mkRat (138453) 1000000))⟩,
    ⟨489, true, ((mkRat (21751) 100000))⟩,
    ⟨245, true, ((mkRat (101559) 1000000))⟩,
    ⟨356, true, ((mkRat (103937) 1000000))⟩,
    ⟨689, true, ((mkRat (145937) 1000000))⟩,
    ⟨579, true, ((mkRat (134279) 1000000))⟩,
    ⟨589, true, ((mkRat (6913) 50000))⟩,
    ⟨479, true, ((mkRat (46119) 200000))⟩,
    ⟨24, true, ((mkRat (381331) 1000000))⟩,
    ⟨36, false, ((mkRat (364493) 500000))⟩,
    ⟨47, true, ((mkRat (397301) 1000000))⟩,
    ⟨48, true, ((mkRat (276007) 1000000))⟩,
    ⟨36, true, ((mkRat (88367) 250000))⟩,
    ⟨357, false, ((mkRat (576519) 1000000))⟩,
    ⟨79, true, ((mkRat (320279) 1000000))⟩,
    ⟨345, true, ((mkRat (289937) 1000000))⟩,
    ⟨347, true, ((mkRat (83319) 200000))⟩,
    ⟨348, true, ((mkRat (40351) 100000))⟩,
    ⟨357, true, ((mkRat (165577) 500000))⟩,
    ⟨368, true, ((mkRat (331937) 1000000))⟩,
    ⟨458, true, ((mkRat (301101) 1000000))⟩,
    ⟨13, true, ((mkRat (381331) 1000000))⟩,
    ⟨359, true, ((mkRat (105037) 1000000))⟩,
    ⟨26, false, ((mkRat (804097) 1000000))⟩,
    ⟨145, true, ((mkRat (98927) 1000000))⟩,
    ⟨58, true, ((mkRat (104369) 1000000))⟩,
    ⟨358, false, ((mkRat (327149) 500000))⟩,
    ⟨39, false, ((mkRat (412771) 1000000))⟩,
    ⟨489, true, ((mkRat (46799) 200000))⟩,
    ⟨235, true, ((mkRat (104963) 1000000))⟩,
    ⟨678, true, ((mkRat (3921) 40000))⟩,
    ⟨345, false, ((mkRat (277257) 500000))⟩,
    ⟨368, false, ((mkRat (585411) 1000000))⟩,
    ⟨468, true, ((mkRat (118173) 1000000))⟩,
    ⟨689, true, ((mkRat (149567) 1000000))⟩,
    ⟨79, false, ((mkRat (526823) 1000000))⟩,
    ⟨89, true, ((mkRat (335629) 1000000))⟩,
    ⟨348, true, ((mkRat (83999) 200000))⟩,
    ⟨358, true, ((mkRat (336297) 1000000))⟩,
    ⟨368, true, ((mkRat (335567) 1000000))⟩,
    ⟨458, true, ((mkRat (304173) 1000000))⟩,
    ⟨17, true, ((mkRat (21793) 100000))⟩,
    ⟨35, true, ((mkRat (39413) 250000))⟩,
    ⟨45, true, ((mkRat (192647) 1000000))⟩,
    ⟨123, true, ((mkRat (106869) 1000000))⟩,
    ⟨234, true, ((mkRat (209773) 1000000))⟩,
    ⟨134, true, ((mkRat (141637) 1000000))⟩,
    ⟨46, true, ((mkRat (172863) 1000000))⟩,
    ⟨468, true, ((mkRat (121453) 1000000))⟩,
    ⟨78, true, ((mkRat (141793) 1000000))⟩,
    ⟨245, true, ((mkRat (101801) 1000000))⟩,
    ⟨135, true, ((mkRat (2759) 25000))⟩,
    ⟨356, true, ((mkRat (10403) 100000))⟩,
    ⟨689, true, ((mkRat (156541) 1000000))⟩,
    ⟨579, true, ((mkRat (35369) 250000))⟩,
    ⟨589, true, ((mkRat (147351) 1000000))⟩,
    ⟨158, true, ((mkRat (81731) 500000))⟩,
    ⟨479, true, ((mkRat (123669) 500000))⟩,
    ⟨24, true, ((mkRat (48431) 125000))⟩,
    ⟨36, false, ((mkRat (45343) 62500))⟩,
    ⟨47, true, ((mkRat (428603) 1000000))⟩,
    ⟨48, true, ((mkRat (73827) 250000))⟩,
    ⟨36, true, ((mkRat (177341) 500000))⟩,
    ⟨79, true, ((mkRat (81869) 250000))⟩,
    ⟨345, true, ((mkRat (29003) 100000))⟩,
    ⟨347, true, ((mkRat (216669) 500000))⟩,
    ⟨357, true, ((mkRat (339513) 1000000))⟩,
    ⟨368, true, ((mkRat (342541) 1000000))⟩,
    ⟨458, true, ((mkRat (307453) 1000000))⟩,
    ⟨13, true, ((mkRat (48431) 125000))⟩,
    ⟨359, true, ((mkRat (52633) 500000))⟩,
    ⟨26, false, ((mkRat (801989) 1000000))⟩,
    ⟨145, true, ((mkRat (49617) 500000))⟩,
    ⟨35, false, ((mkRat (393537) 1000000))⟩,
    ⟨58, true, ((mkRat (52597) 500000))⟩,
    ⟨358, false, ((mkRat (130573) 200000))⟩,
    ⟨39, false, ((mkRat (202787) 500000))⟩,
    ⟨489, true, ((mkRat (245409) 1000000))⟩,
    ⟨235, true, ((mkRat (13239) 125000))⟩,
    ⟨345, false, ((mkRat (548431) 1000000))⟩,
    ⟨36, false, ((mkRat (721869) 1000000))⟩,
    ⟨368, false, ((mkRat (291861) 500000))⟩,
    ⟨468, true, ((mkRat (30839) 250000))⟩,
    ⟨159, true, ((mkRat (111393) 1000000))⟩,
    ⟨79, false, ((mkRat (262713) 500000))⟩,
    ⟨19, true, ((mkRat (297393) 1000000))⟩,
    ⟨89, true, ((mkRat (69109) 200000))⟩,
    ⟨348, true, ((mkRat (431409) 1000000))⟩,
    ⟨358, true, ((mkRat (345617) 1000000))⟩,
    ⟨458, true, ((mkRat (77339) 250000))⟩,
    ⟨17, true, ((mkRat (46523) 200000))⟩,
    ⟨15, true, ((mkRat (93811) 1000000))⟩,
    ⟨35, true, ((mkRat (158071) 1000000))⟩,
    ⟨45, true, ((mkRat (198699) 1000000))⟩,
    ⟨123, true, ((mkRat (13771) 125000))⟩,
    ⟨234, true, ((mkRat (42699) 200000))⟩,
    ⟨134, true, ((mkRat (71461) 500000))⟩,
    ⟨46, true, ((mkRat (175807) 1000000))⟩,
    ⟨468, true, ((mkRat (62807) 500000))⟩,
    ⟨78, true, ((mkRat (7293) 50000))⟩,
    ⟨389, false, ((mkRat (263289) 1000000))⟩,
    ⟨245, true, ((mkRat (25467) 250000))⟩,
    ⟨135, true, ((mkRat (22541) 200000))⟩,
    ⟨356, true, ((mkRat (104039) 1000000))⟩,
    ⟨689, true, ((mkRat (162687) 1000000))⟩,
    ⟨579, true, ((mkRat (72591) 500000))⟩,
    ⟨589, true, ((mkRat (18929) 125000))⟩,
    ⟨158, true, ((mkRat (168493) 1000000))⟩,
    ⟨479, true, ((mkRat (10249) 40000))⟩,
    ⟨19, true, ((mkRat (74551) 250000))⟩,
    ⟨24, true, ((mkRat (393567) 1000000))⟩,
    ⟨47, true, ((mkRat (222673) 500000))⟩,
    ⟨48, true, ((mkRat (153361) 500000))⟩,
    ⟨36, true, ((mkRat (35511) 100000))⟩,
    ⟨79, true, ((mkRat (165591) 500000))⟩,
    ⟨345, true, ((mkRat (290039) 1000000))⟩,
    ⟨347, true, ((mkRat (17689) 40000))⟩,
    ⟨357, true, ((mkRat (42931) 125000))⟩,
    ⟨368, true, ((mkRat (348687) 1000000))⟩,
    ⟨458, true, ((mkRat (155807) 500000))⟩,
    ⟨13, true, ((mkRat (393567) 1000000))⟩,
    ⟨359, true, ((mkRat (105299) 1000000))⟩,
    ⟨26, false, ((mkRat (400107) 500000))⟩,
    ⟨145, true, ((mkRat (99431) 1000000))⟩,
    ⟨35, false, ((mkRat (194801) 500000))⟩,
    ⟨58, true, ((mkRat (26511) 250000))⟩,
    ⟨39, false, ((mkRat (100467) 250000))⟩,
    ⟨489, true, ((mkRat (252737) 1000000))⟩,
    ⟨235, true, ((mkRat (106323) 1000000))⟩,
    ⟨15, true, ((mkRat (46977) 500000))⟩,
    ⟨345, false, ((mkRat (6821) 12500))⟩,
    ⟨358, false, ((mkRat (26083) 40000))⟩,
    ⟨36, false, ((mkRat (4499) 6250))⟩,
    ⟨368, false, ((mkRat (291461) 500000))⟩,
    ⟨468, true, ((mkRat (126633) 1000000))⟩,
    ⟨159, true, ((mkRat (113091) 1000000))⟩,
    ⟨79, false, ((mkRat (131091) 250000))⟩,
    ⟨19, true, ((mkRat (60009) 200000))⟩,
    ⟨89, true, ((mkRat (87619) 250000))⟩,
    ⟨348, true, ((mkRat (438737) 1000000))⟩,
    ⟨358, true, ((mkRat (349731) 1000000))⟩,
    ⟨458, true, ((mkRat (312633) 1000000))⟩,
    ⟨17, true, ((mkRat (241907) 1000000))⟩,
    ⟨15, true, ((mkRat (96119) 1000000))⟩,
    ⟨35, true, ((mkRat (158391) 1000000))⟩,
    ⟨45, true, ((mkRat (202071) 1000000))⟩,
    ⟨123, true, ((mkRat (563) 5000))⟩,
    ⟨234, true, ((mkRat (26933) 125000))⟩,
    ⟨134, true, ((mkRat (143747) 1000000))⟩,
    ⟨46, true, ((mkRat (44317) 250000))⟩,
    ⟨468, true, ((mkRat (25611) 200000))⟩,
    ⟨78, true, ((mkRat (29607) 200000))⟩,
    ⟨389, false, ((mkRat (1299) 5000))⟩,
    ⟨245, true, ((mkRat (25479) 250000))⟩,
    ⟨135, true, ((mkRat (11419) 100000))⟩,
    ⟨356, true, ((mkRat (2601) 25000))⟩,
    ⟨689, true, ((mkRat (166933) 1000000))⟩,
    ⟨257, true, ((mkRat (40149) 250000))⟩,
    ⟨579, true, ((mkRat (147103) 1000000))⟩,
    ⟨589, true, ((mkRat (30729) 200000))⟩,
    ⟨158, true, ((mkRat (1723) 10000))⟩,
    ⟨479, true, ((mkRat (261509) 1000000))⟩,
    ⟨19, true, ((mkRat (30221) 100000))⟩,
    ⟨24, true, ((mkRat (396987) 1000000))⟩,
    ⟨27, true, ((mkRat (86649) 250000))⟩,
    ⟨47, true, ((mkRat (454233) 1000000))⟩,
    ⟨48, true, ((mkRat (6281) 20000))⟩,
    ⟨36, true, ((mkRat (355431) 1000000))⟩,
    ⟨79, true, ((mkRat (333103) 1000000))⟩,
    ⟨345, true, ((mkRat (7251) 25000))⟩,
    ⟨347, true, ((mkRat (447509) 1000000))⟩,
    ⟨357, true, ((mkRat (172701) 500000))⟩,
    ⟨368, true, ((mkRat (352933) 1000000))⟩,
    ⟨458, true, ((mkRat (62811) 200000))⟩,
    ⟨13, true, ((mkRat (396987) 1000000))⟩,
    ⟨359, true, ((mkRat (52663) 500000))⟩,
    ⟨26, false, ((mkRat (799333) 1000000))⟩,
    ⟨145, true, ((mkRat (24889) 250000))⟩,
    ⟨35, false, ((mkRat (6057) 15625))⟩,
    ⟨58, true, ((mkRat (53259) 500000))⟩,
    ⟨39, false, ((mkRat (399947) 1000000))⟩,
    ⟨489, true, ((mkRat (32163) 125000))⟩,
    ⟨235, true, ((mkRat (106541) 1000000))⟩,
    ⟨15, true, ((mkRat (96503) 1000000))⟩,
    ⟨345, false, ((mkRat (543841) 1000000))⟩,
    ⟨358, false, ((mkRat (650827) 1000000))⟩,
    ⟨36, false, ((mkRat (179647) 250000))⟩,
    ⟨368, false, ((mkRat (582259) 1000000))⟩,
    ⟨468, true, ((mkRat (128731) 1000000))⟩,
    ⟨29, true, ((mkRat (82723) 500000))⟩,
    ⟨159, true, ((mkRat (28567) 250000))⟩,
    ⟨79, false, ((mkRat (523673) 1000000))⟩,
    ⟨19, true, ((mkRat (303771) 1000000))⟩,
    ⟨89, true, ((mkRat (353163) 1000000))⟩,
    ⟨348, true, ((mkRat (55413) 125000))⟩,
    ⟨358, true, ((mkRat (351971) 1000000))⟩,
    ⟨458, true, ((mkRat (314731) 1000000))⟩,
    ⟨17, true, ((mkRat (123501) 500000))⟩,
    ⟨15, true, ((mkRat (24453) 250000))⟩,
    ⟨35, true, ((mkRat (793) 5000))⟩,
    ⟨45, true, ((mkRat (50979) 250000))⟩,
    ⟨123, true, ((mkRat (113937) 1000000))⟩,
    ⟨234, true, ((mkRat (216499) 1000000))⟩,
    ⟨134, true, ((mkRat (144261) 1000000))⟩,
    ⟨46, true, ((mkRat (178183) 1000000))⟩,
    ⟨468, true, ((mkRat (32407) 250000))⟩,
    ⟨78, true, ((mkRat (14919) 100000))⟩,
    ⟨389, false, ((mkRat (257973) 1000000))⟩,
    ⟨135, true, ((mkRat (57503) 500000))⟩,
    ⟨689, true, ((mkRat (84793) 500000))⟩,
    ⟨245, true, ((mkRat (51) 500))⟩,
    ⟨257, true, ((mkRat (162203) 1000000))⟩,
    ⟨579, true, ((mkRat (148161) 1000000))⟩,
    ⟨589, true, ((mkRat (19363) 125000))⟩,
    ⟨158, true, ((mkRat (174553) 1000000))⟩,
    ⟨479, true, ((mkRat (8271) 31250))⟩,
    ⟨19, true, ((mkRat (7627) 25000))⟩,
    ⟨24, true, ((mkRat (99729) 250000))⟩,
    ⟨27, true, ((mkRat (348203) 1000000))⟩,
    ⟨47, true, ((mkRat (459517) 1000000))⟩,
    ⟨48, true, ((mkRat (318617) 1000000))⟩,
    ⟨36, true, ((mkRat (8891) 25000))⟩,
    ⟨79, true, ((mkRat (334161) 1000000))⟩,
    ⟨347, true, ((mkRat (28167) 62500))⟩,
    ⟨357, true, ((mkRat (346487) 1000000))⟩,
    ⟨368, true, ((mkRat (177793) 500000))⟩,
    ⟨458, true, ((mkRat (78907) 250000))⟩,
    ⟨13, true, ((mkRat (99729) 250000))⟩,
    ⟨359, true, ((mkRat (105339) 1000000))⟩,
    ⟨26, false, ((mkRat (399391) 500000))⟩,
    ⟨145, true, ((mkRat (49817) 500000))⟩,
    ⟨35, false, ((mkRat (386563) 1000000))⟩,
    ⟨58, true, ((mkRat (106777) 1000000))⟩,
    ⟨39, false, ((mkRat (398889) 1000000))⟩,
    ⟨489, true, ((mkRat (260109) 1000000))⟩,
    ⟨235, true, ((mkRat (21331) 200000))⟩,
    ⟨15, true, ((mkRat (19609) 200000))⟩,
    ⟨345, false, ((mkRat (16959) 31250))⟩,
    ⟨358, false, ((mkRat (650091) 1000000))⟩,
    ⟨36, false, ((mkRat (358911) 500000))⟩,
    ⟨368, false, ((mkRat (581849) 1000000))⟩,
    ⟨468, true, ((mkRat (130057) 1000000))⟩,
    ⟨29, true, ((mkRat (82953) 500000))⟩,
    ⟨159, true, ((mkRat (57477) 500000))⟩,
    ⟨79, false, ((mkRat (130819) 250000))⟩,
    ⟨19, true, ((mkRat (305999) 1000000))⟩,
    ⟨89, true, ((mkRat (354681) 1000000))⟩,
    ⟨348, true, ((mkRat (446109) 1000000))⟩,
    ⟨358, true, ((mkRat (353243) 1000000))⟩,
    ⟨458, true, ((mkRat (316057) 1000000))⟩,
    ⟨17, true, ((mkRat (250013) 1000000))⟩,
    ⟨15, true, ((mkRat (49409) 500000))⟩,
    ⟨35, true, ((mkRat (496) 3125))⟩,
    ⟨45, true, ((mkRat (20501) 100000))⟩,
    ⟨123, true, ((mkRat (114689) 1000000))⟩,
    ⟨234, true, ((mkRat (217073) 1000000))⟩,
    ⟨134, true, ((mkRat (144577) 1000000))⟩,
    ⟨46, true, ((mkRat (178749) 1000000))⟩,
    ⟨468, true, ((mkRat (130611) 1000000))⟩,
    ⟨78, true, ((mkRat (37469) 250000))⟩,
    ⟨389, false, ((mkRat (128481) 500000))⟩,
    ⟨135, true, ((mkRat (115481) 1000000))⟩,
    ⟨689, true, ((mkRat (42797) 250000))⟩,
    ⟨245, true, ((mkRat (102067) 1000000))⟩,
    ⟨257, true, ((mkRat (5099) 31250))⟩,
    ⟨579, true, ((mkRat (4649) 31250))⟩,
    ⟨589, true, ((mkRat (38909) 250000))⟩,
    ⟨158, true, ((mkRat (17589) 100000))⟩,
    ⟨479, true, ((mkRat (133287) 500000))⟩,
    ⟨19, true, ((mkRat (76693) 250000))⟩,
    ⟨24, true, ((mkRat (400077) 1000000))⟩,
    ⟨27, true, ((mkRat (21823) 62500))⟩,
    ⟨47, true, ((mkRat (11567) 25000))⟩,
    ⟨48, true, ((mkRat (160711) 500000))⟩,
    ⟨36, true, ((mkRat (4447) 12500))⟩,
    ⟨79, true, ((mkRat (20923) 62500))⟩,
    ⟨347, true, ((mkRat (226287) 500000))⟩,
    ⟨357, true, ((mkRat (347107) 1000000))⟩,
    ⟨368, true, ((mkRat (89297) 250000))⟩,
    ⟨458, true, ((mkRat (316611) 1000000))⟩,
    ⟨13, true, ((mkRat (400077) 1000000))⟩,
    ⟨359, true, ((mkRat (26337) 250000))⟩,
    ⟨26, false, ((mkRat (798441) 1000000))⟩,
    ⟨145, true, ((mkRat (49841) 500000))⟩,
    ⟨35, false, ((mkRat (385943) 1000000))⟩,
    ⟨58, true, ((mkRat (106931) 1000000))⟩,
    ⟨39, false, ((mkRat (199141) 500000))⟩,
    ⟨489, true, ((mkRat (261819) 1000000))⟩,
    ⟨235, true, ((mkRat (106719) 1000000))⟩,
    ⟨15, true, ((mkRat (19791) 200000))⟩,
    ⟨345, false, ((mkRat (54201) 100000))⟩,
    ⟨358, false, ((mkRat (324837) 500000))⟩,
    ⟨36, false, ((mkRat (358687) 500000))⟩,
    ⟨368, false, ((mkRat (58161) 100000))⟩,
    ⟨468, true, ((mkRat (13087) 100000))⟩,
    ⟨29, true, ((mkRat (83091) 500000))⟩,
    ⟨159, true, ((mkRat (57681) 500000))⟩,
    ⟨79, false, ((mkRat (523041) 1000000))⟩,
    ⟨19, true, ((mkRat (307317) 1000000))⟩,
    ⟨89, true, ((mkRat (355567) 1000000))⟩,
    ⟨348, true, ((mkRat (447819) 1000000))⟩,
    ⟨358, true, ((mkRat (5531) 15625))⟩,
    ⟨458, true, ((mkRat (31687) 100000))⟩,
    ⟨17, true, ((mkRat (251827) 1000000))⟩,
    ⟨15, true, ((mkRat (99419) 1000000))⟩,
    ⟨35, true, ((mkRat (19849) 125000))⟩,
    ⟨45, true, ((mkRat (41133) 200000))⟩,
    ⟨123, true, ((mkRat (57567) 500000))⟩,
    ⟨234, true, ((mkRat (54351) 250000))⟩,
    ⟨134, true, ((mkRat (14477) 100000))⟩,
    ⟨46, true, ((mkRat (35817) 200000))⟩,
    ⟨468, true, ((mkRat (16401) 125000))⟩,
    ⟨78, true, ((mkRat (150287) 1000000))⟩,
    ⟨389, false, ((mkRat (12819) 50000))⟩,
    ⟨135, true, ((mkRat (57883) 500000))⟩,
    ⟨689, true, ((mkRat (34429) 200000))⟩,
    ⟨245, true, ((mkRat (102107) 1000000))⟩,
    ⟨257, true, ((mkRat (5117) 31250))⟩,
    ⟨579, true, ((mkRat (37281) 250000))⟩,
    ⟨589, true, ((mkRat (15607) 100000))⟩,
    ⟨158, true, ((mkRat (176701) 1000000))⟩,
    ⟨479, true, ((mkRat (267721) 1000000))⟩,
    ⟨19, true, ((mkRat (307781) 1000000))⟩,
    ⟨24, true, ((mkRat (100193) 250000))⟩,
    ⟨27, true, ((mkRat (21859) 62500))⟩,
    ⟨47, true, ((mkRat (232291) 500000))⟩,
    ⟨48, true, ((mkRat (80783) 250000))⟩,
    ⟨36, true, ((mkRat (44479) 125000))⟩,
    ⟨79, true, ((mkRat (83781) 250000))⟩,
    ⟨347, true, ((mkRat (453721) 1000000))⟩,
    ⟨357, true, ((mkRat (21717) 62500))⟩,
    ⟨368, true, ((mkRat (71629) 200000))⟩,
    ⟨458, true, ((mkRat (39651) 125000))⟩,
    ⟨13, true, ((mkRat (100193) 250000))⟩,
    ⟨359, true, ((mkRat (105353) 1000000))⟩,
    ⟨26, false, ((mkRat (399119) 500000))⟩,
    ⟨145, true, ((mkRat (99711) 1000000))⟩,
    ⟨35, false, ((mkRat (192789) 500000))⟩,
    ⟨58, true, ((mkRat (107023) 1000000))⟩,
    ⟨39, false, ((mkRat (198963) 500000))⟩,
    ⟨489, true, ((mkRat (262857) 1000000))⟩,
    ⟨235, true, ((mkRat (21351) 200000))⟩,
    ⟨15, true, ((mkRat (99501) 1000000))⟩,
    ⟨345, false, ((mkRat (135401) 250000))⟩,
    ⟨358, false, ((mkRat (64943) 100000))⟩,
    ⟨36, false, ((mkRat (358553) 500000))⟩,
    ⟨368, false, ((mkRat (145367) 250000))⟩,
    ⟨468, true, ((mkRat (32841) 250000))⟩,
    ⟨29, true, ((mkRat (166347) 1000000))⟩,
    ⟨159, true, ((mkRat (11561) 100000))⟩,
    ⟨79, false, ((mkRat (261451) 500000))⟩,
    ⟨19, true, ((mkRat (308111) 1000000))⟩,
    ⟨89, true, ((mkRat (356093) 1000000))⟩,
    ⟨348, true, ((mkRat (448857) 1000000))⟩,
    ⟨358, true, ((mkRat (354423) 1000000))⟩,
    ⟨458, true, ((mkRat (79341) 250000))⟩,
    ⟨17, true, ((mkRat (6323) 25000))⟩,
    ⟨15, true, ((mkRat (99781) 1000000))⟩,
    ⟨35, true, ((mkRat (79417) 500000))⟩,
    ⟨45, true, ((mkRat (206057) 1000000))⟩,
    ⟨123, true, ((mkRat (577) 5000))⟩,
    ⟨234, true, ((mkRat (217599) 1000000))⟩,
    ⟨134, true, ((mkRat (144887) 1000000))⟩,
    ⟨468, true, ((mkRat (131569) 1000000))⟩,
    ⟨78, true, ((mkRat (75267) 500000))⟩,
    ⟨389, false, ((mkRat (128019) 500000))⟩,
    ⟨135, true, ((mkRat (3623) 31250))⟩,
    ⟨689, true, ((mkRat (34543) 200000))⟩,
    ⟨245, true, ((mkRat (25533) 250000))⟩,
    ⟨257, true, ((mkRat (164091) 1000000))⟩,
    ⟨579, true, ((mkRat (18667) 125000))⟩,
    ⟨158, true, ((mkRat (17719) 100000))⟩,
    ⟨479, true, ((mkRat (268413) 1000000))⟩,
    ⟨19, true, ((mkRat (308391) 1000000))⟩,
    ⟨24, true, ((mkRat (401189) 1000000))⟩,
    ⟨27, true, ((mkRat (350091) 1000000))⟩,
    ⟨47, true, ((mkRat (465729) 1000000))⟩,
    ⟨48, true, ((mkRat (32417) 100000))⟩,
    ⟨79, true, ((mkRat (41917) 125000))⟩,
    ⟨347, true, ((mkRat (454413) 1000000))⟩,
    ⟨368, true, ((mkRat (71743) 200000))⟩,
    ⟨458, true, ((mkRat (317569) 1000000))⟩,
    ⟨13, true, ((mkRat (401189) 1000000))⟩,
    ⟨359, true, ((mkRat (26339) 250000))⟩,
    ⟨145, true, ((mkRat (99729) 1000000))⟩,
    ⟨489, true, ((mkRat (131743) 500000))⟩,
    ⟨235, true, ((mkRat (106777) 1000000))⟩,
    ⟨15, true, ((mkRat (99831) 1000000))⟩,
    ⟨345, false, ((mkRat (541361) 1000000))⟩,
    ⟨358, false, ((mkRat (324643) 500000))⟩,
    ⟨368, false, ((mkRat (581383) 1000000))⟩,
    ⟨468, true, ((mkRat (131663) 1000000))⟩,
    ⟨29, true, ((mkRat (166447) 1000000))⟩,
    ⟨159, true, ((mkRat (115759) 1000000))⟩,
    ⟨79, false, ((mkRat (261409) 500000))⟩,
    ⟨19, true, ((mkRat (30859) 100000))⟩,
    ⟨348, true, ((mkRat (224743) 500000))⟩,
    ⟨458, true, ((mkRat (317663) 1000000))⟩,
    ⟨17, true, ((mkRat (12679) 50000))⟩,
    ⟨15, true, ((mkRat (1) 10))⟩,
    ⟨35, true, ((mkRat (158859) 1000000))⟩,
    ⟨45, true, ((mkRat (41259) 200000))⟩,
    ⟨468, true, ((mkRat (131787) 1000000))⟩,
    ⟨245, true, ((mkRat (51073) 500000))⟩,
    ⟨257, true, ((mkRat (164299) 1000000))⟩,
    ⟨579, true, ((mkRat (74731) 500000))⟩,
    ⟨679, true, ((mkRat (160879) 1000000))⟩,
    ⟨479, true, ((mkRat (268831) 1000000))⟩,
    ⟨19, true, ((mkRat (308759) 1000000))⟩,
    ⟨24, true, ((mkRat (401441) 1000000))⟩,
    ⟨27, true, ((mkRat (350299) 1000000))⟩,
    ⟨47, true, ((mkRat (466421) 1000000))⟩,
    ⟨48, true, ((mkRat (324799) 1000000))⟩,
    ⟨36, true, ((mkRat (355899) 1000000))⟩,
    ⟨79, true, ((mkRat (167731) 500000))⟩,
    ⟨347, true, ((mkRat (454831) 1000000))⟩,
    ⟨357, true, ((mkRat (173909) 500000))⟩,
    ⟨367, true, ((mkRat (346879) 1000000))⟩,
    ⟨458, true, ((mkRat (317787) 1000000))⟩,
    ⟨13, true, ((mkRat (401441) 1000000))⟩,
    ⟨35, false, ((mkRat (24077) 62500))⟩,
    ⟨489, true, ((mkRat (263867) 1000000))⟩,
    ⟨15, true, ((mkRat (10003) 100000))⟩,
    ⟨45, true, ((mkRat (103209) 500000))⟩,
    ⟨345, false, ((mkRat (108243) 200000))⟩,
    ⟨16, true, ((mkRat (147209) 1000000))⟩,
    ⟨46, true, ((mkRat (89739) 500000))⟩,
    ⟨468, true, ((mkRat (32961) 250000))⟩,
    ⟨89, false, ((mkRat (670361) 1000000))⟩]
theorem bittt_node_rpmpmmppmStage0Records_eq : bittt_node_rpmpmmppmStage0Records = bittt_node_rpmpmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmppmStage0Area0_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area1_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area2_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area3_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area4_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area5_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area6_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area7_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area8_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area9_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area10_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area11_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area12_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area13_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area14_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area15_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area16_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area17_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area18_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area19_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area20_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area21_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area22_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area23_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area24_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area25_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area26_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area27_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area28_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area29_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area30_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area31_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area32_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area33_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area34_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area35_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area36_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area37_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area38_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area39_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area40_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area41_checked :
    bittt_node_rpmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records (492,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Area_checked :
    bittt_node_rpmpmmppmStage0.area.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 5)] bittt_node_rpmpmmppmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage0Area0_checked, bittt_node_rpmpmmppmStage0Area1_checked, bittt_node_rpmpmmppmStage0Area2_checked, bittt_node_rpmpmmppmStage0Area3_checked, bittt_node_rpmpmmppmStage0Area4_checked, bittt_node_rpmpmmppmStage0Area5_checked, bittt_node_rpmpmmppmStage0Area6_checked, bittt_node_rpmpmmppmStage0Area7_checked, bittt_node_rpmpmmppmStage0Area8_checked, bittt_node_rpmpmmppmStage0Area9_checked, bittt_node_rpmpmmppmStage0Area10_checked, bittt_node_rpmpmmppmStage0Area11_checked, bittt_node_rpmpmmppmStage0Area12_checked, bittt_node_rpmpmmppmStage0Area13_checked, bittt_node_rpmpmmppmStage0Area14_checked, bittt_node_rpmpmmppmStage0Area15_checked, bittt_node_rpmpmmppmStage0Area16_checked, bittt_node_rpmpmmppmStage0Area17_checked, bittt_node_rpmpmmppmStage0Area18_checked, bittt_node_rpmpmmppmStage0Area19_checked, bittt_node_rpmpmmppmStage0Area20_checked, bittt_node_rpmpmmppmStage0Area21_checked, bittt_node_rpmpmmppmStage0Area22_checked, bittt_node_rpmpmmppmStage0Area23_checked, bittt_node_rpmpmmppmStage0Area24_checked, bittt_node_rpmpmmppmStage0Area25_checked, bittt_node_rpmpmmppmStage0Area26_checked, bittt_node_rpmpmmppmStage0Area27_checked, bittt_node_rpmpmmppmStage0Area28_checked, bittt_node_rpmpmmppmStage0Area29_checked, bittt_node_rpmpmmppmStage0Area30_checked, bittt_node_rpmpmmppmStage0Area31_checked, bittt_node_rpmpmmppmStage0Area32_checked, bittt_node_rpmpmmppmStage0Area33_checked, bittt_node_rpmpmmppmStage0Area34_checked, bittt_node_rpmpmmppmStage0Area35_checked, bittt_node_rpmpmmppmStage0Area36_checked, bittt_node_rpmpmmppmStage0Area37_checked, bittt_node_rpmpmmppmStage0Area38_checked, bittt_node_rpmpmmppmStage0Area39_checked, bittt_node_rpmpmmppmStage0Area40_checked, bittt_node_rpmpmmppmStage0Area41_checked]

theorem bittt_node_rpmpmmppmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmppmStage0.coordinate.factors (32,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Factors_checked : bittt_node_rpmpmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage0Factors0_checked, bittt_node_rpmpmmppmStage0Factors1_checked, bittt_node_rpmpmmppmStage0Factors2_checked, bittt_node_rpmpmmppmStage0Factors3_checked, bittt_node_rpmpmmppmStage0Factors4_checked]

def bittt_node_rpmpmmppmStage0CutData1 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmppmStage0CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0CutData1 = some bittt_node_rpmpmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData2 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmppmStage0CutBox2 : Box := [((mkRat (401441) 1000000), 1), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox1 bittt_node_rpmpmmppmStage0CutData2 = some bittt_node_rpmpmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData3 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmppmStage0CutBox3 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (116171) 1000000), (mkRat (69907) 125000)), ((mkRat (93) 1000), (mkRat (597307) 1000000)), ((mkRat (132989) 1000000), (mkRat (280223) 500000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox2 bittt_node_rpmpmmppmStage0CutData3 = some bittt_node_rpmpmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData4 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmppmStage0CutBox4 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (116171) 1000000), (mkRat (69907) 125000)), ((mkRat (93) 1000), (mkRat (597307) 1000000)), ((mkRat (156009) 1000000), (mkRat (280223) 500000)), ((mkRat (279) 1000), (mkRat (83293) 100000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (529901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (646841) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox3 bittt_node_rpmpmmppmStage0CutData4 = some bittt_node_rpmpmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData5 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmppmStage0CutBox5 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (129073) 1000000), (mkRat (69907) 125000)), ((mkRat (85431) 500000), (mkRat (139911) 250000)), ((mkRat (19559) 125000), (mkRat (280223) 500000)), ((mkRat (279) 1000), (mkRat (83293) 100000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (529901) 1000000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (646841) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox4 bittt_node_rpmpmmppmStage0CutData5 = some bittt_node_rpmpmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData6 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmppmStage0CutBox6 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (121693) 500000), (mkRat (69907) 125000)), ((mkRat (194827) 1000000), (mkRat (139911) 250000)), ((mkRat (19559) 125000), (mkRat (280223) 500000)), ((mkRat (377559) 1000000), (mkRat (83293) 100000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (646841) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox5 bittt_node_rpmpmmppmStage0CutData6 = some bittt_node_rpmpmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData7 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmppmStage0CutBox7 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (98559) 1000000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (19329) 50000)), ((mkRat (121693) 500000), (mkRat (69907) 125000)), ((mkRat (194827) 1000000), (mkRat (139911) 250000)), ((mkRat (21459) 100000), (mkRat (280223) 500000)), ((mkRat (377559) 1000000), (mkRat (83293) 100000)), ((mkRat (712307) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (441077) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox6 bittt_node_rpmpmmppmStage0CutData7 = some bittt_node_rpmpmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData8 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmppmStage0CutBox8 : Box := [((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (98559) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (19329) 50000)), ((mkRat (121693) 500000), (mkRat (69907) 125000)), ((mkRat (194827) 1000000), (mkRat (139911) 250000)), ((mkRat (21459) 100000), (mkRat (280223) 500000)), ((mkRat (377559) 1000000), (mkRat (83293) 100000)), ((mkRat (360479) 500000), 1), ((mkRat (191051) 250000), (mkRat (11027) 12500)), ((mkRat (294287) 500000), (mkRat (440659) 500000)), ((mkRat (12996) 15625), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox7 bittt_node_rpmpmmppmStage0CutData8 = some bittt_node_rpmpmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData9 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmppmStage0CutBox9 : Box := [((mkRat (401441) 1000000), (mkRat (463203) 500000)), ((mkRat (401441) 1000000), (mkRat (94359) 100000)), ((mkRat (98559) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (11959) 31250)), ((mkRat (121693) 500000), (mkRat (69907) 125000)), ((mkRat (194827) 1000000), (mkRat (139911) 250000)), ((mkRat (21459) 100000), (mkRat (280223) 500000)), ((mkRat (377559) 1000000), (mkRat (83293) 100000)), ((mkRat (360479) 500000), 1), ((mkRat (191051) 250000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (440659) 500000)), ((mkRat (852873) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox8 bittt_node_rpmpmmppmStage0CutData9 = some bittt_node_rpmpmmppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData10 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmppmStage0CutBox10 : Box := [((mkRat (401441) 1000000), (mkRat (463203) 500000)), ((mkRat (108831) 250000), (mkRat (94359) 100000)), ((mkRat (98559) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (11959) 31250)), ((mkRat (121693) 500000), (mkRat (555579) 1000000)), ((mkRat (194827) 1000000), (mkRat (139911) 250000)), ((mkRat (21459) 100000), (mkRat (556779) 1000000)), ((mkRat (377559) 1000000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (191051) 250000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (440659) 500000)), ((mkRat (852873) 1000000), 1), ((mkRat (90393) 125000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox9 bittt_node_rpmpmmppmStage0CutData10 = some bittt_node_rpmpmmppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData11 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmppmStage0CutBox11 : Box := [((mkRat (401441) 1000000), (mkRat (463203) 500000)), ((mkRat (108831) 250000), (mkRat (938127) 1000000)), ((mkRat (98559) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (11959) 31250)), ((mkRat (121693) 500000), (mkRat (555579) 1000000)), ((mkRat (194827) 1000000), (mkRat (66499) 125000)), ((mkRat (122179) 500000), (mkRat (556779) 1000000)), ((mkRat (377559) 1000000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (191051) 250000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (440659) 500000)), ((mkRat (852873) 1000000), 1), ((mkRat (90393) 125000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox10 bittt_node_rpmpmmppmStage0CutData11 = some bittt_node_rpmpmmppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData12 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmppmStage0CutBox12 : Box := [((mkRat (401441) 1000000), (mkRat (463203) 500000)), ((mkRat (108831) 250000), (mkRat (938127) 1000000)), ((mkRat (98559) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (11959) 31250)), ((mkRat (13617) 50000), (mkRat (555579) 1000000)), ((mkRat (53021) 250000), (mkRat (525657) 1000000)), ((mkRat (122179) 500000), (mkRat (556779) 1000000)), ((mkRat (189991) 500000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (191051) 250000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (440659) 500000)), ((mkRat (852873) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (585243) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox11 bittt_node_rpmpmmppmStage0CutData12 = some bittt_node_rpmpmmppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData13 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmppmStage0CutBox13 : Box := [((mkRat (108831) 250000), (mkRat (463203) 500000)), ((mkRat (108831) 250000), (mkRat (463203) 500000)), ((mkRat (100387) 1000000), (mkRat (66039) 250000)), ((mkRat (98559) 1000000), (mkRat (11959) 31250)), ((mkRat (13617) 50000), (mkRat (555579) 1000000)), ((mkRat (53021) 250000), (mkRat (525657) 1000000)), ((mkRat (122179) 500000), (mkRat (556779) 1000000)), ((mkRat (416113) 1000000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (191051) 250000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (440659) 500000)), ((mkRat (852873) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox12 bittt_node_rpmpmmppmStage0CutData13 = some bittt_node_rpmpmmppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData14 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmppmStage0CutBox14 : Box := [((mkRat (108831) 250000), (mkRat (463203) 500000)), ((mkRat (108831) 250000), (mkRat (463203) 500000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (13617) 50000), (mkRat (555579) 1000000)), ((mkRat (53021) 250000), (mkRat (525657) 1000000)), ((mkRat (122179) 500000), (mkRat (556779) 1000000)), ((mkRat (416113) 1000000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (384867) 500000), (mkRat (88119) 100000)), ((mkRat (597189) 1000000), (mkRat (220223) 250000)), ((mkRat (852873) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox13 bittt_node_rpmpmmppmStage0CutData14 = some bittt_node_rpmpmmppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData15 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmppmStage0CutBox15 : Box := [((mkRat (442579) 1000000), (mkRat (183009) 200000)), ((mkRat (108831) 250000), (mkRat (463203) 500000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (13617) 50000), (mkRat (555579) 1000000)), ((mkRat (53021) 250000), (mkRat (525657) 1000000)), ((mkRat (122179) 500000), (mkRat (556779) 1000000)), ((mkRat (416113) 1000000), (mkRat (415783) 500000)), ((mkRat (75443) 100000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox14 bittt_node_rpmpmmppmStage0CutData15 = some bittt_node_rpmpmmppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData16 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmppmStage0CutBox16 : Box := [((mkRat (442579) 1000000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (463203) 500000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (13617) 50000), (mkRat (554343) 1000000)), ((mkRat (53021) 250000), (mkRat (525657) 1000000)), ((mkRat (122179) 500000), (mkRat (277773) 500000)), ((mkRat (416113) 1000000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (43299) 50000)), ((mkRat (10403) 31250), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox15 bittt_node_rpmpmmppmStage0CutData16 = some bittt_node_rpmpmmppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData17 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmppmStage0CutBox17 : Box := [((mkRat (442579) 1000000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (460441) 500000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (13617) 50000), (mkRat (554343) 1000000)), ((mkRat (53021) 250000), (mkRat (522777) 1000000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (416113) 1000000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (726809) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox16 bittt_node_rpmpmmppmStage0CutData17 = some bittt_node_rpmpmmppmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData18 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmppmStage0CutBox18 : Box := [((mkRat (442579) 1000000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (460441) 500000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (566827) 1000000))]
theorem bittt_node_rpmpmmppmStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox17 bittt_node_rpmpmmppmStage0CutData18 = some bittt_node_rpmpmmppmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmppmStage0CutData19 : List Cut := (bittt_node_rpmpmmppmStage0.coordinate.updates.drop 90).take 3
def bittt_node_rpmpmmppmStage0CutBox19 : Box := [((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]
theorem bittt_node_rpmpmmppmStage0Cut19_checked : fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0CutBox18 bittt_node_rpmpmmppmStage0CutData19 = some bittt_node_rpmpmmppmStage0CutBox19 := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0.coordinate.updates = some bittt_node_rpmpmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmppmStage0CutData1 ++ (bittt_node_rpmpmmppmStage0CutData2 ++ (bittt_node_rpmpmmppmStage0CutData3 ++ (bittt_node_rpmpmmppmStage0CutData4 ++ (bittt_node_rpmpmmppmStage0CutData5 ++ (bittt_node_rpmpmmppmStage0CutData6 ++ (bittt_node_rpmpmmppmStage0CutData7 ++ (bittt_node_rpmpmmppmStage0CutData8 ++ (bittt_node_rpmpmmppmStage0CutData9 ++ (bittt_node_rpmpmmppmStage0CutData10 ++ (bittt_node_rpmpmmppmStage0CutData11 ++ (bittt_node_rpmpmmppmStage0CutData12 ++ (bittt_node_rpmpmmppmStage0CutData13 ++ (bittt_node_rpmpmmppmStage0CutData14 ++ (bittt_node_rpmpmmppmStage0CutData15 ++ (bittt_node_rpmpmmppmStage0CutData16 ++ (bittt_node_rpmpmmppmStage0CutData17 ++ (bittt_node_rpmpmmppmStage0CutData18 ++ (bittt_node_rpmpmmppmStage0CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmppmStage0CutBox19 = bittt_node_rpmpmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0Input updates = some bittt_node_rpmpmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage0Cut18_checked (bittt_node_rpmpmmppmStage0Cut19_checked))))))))))))))))))))

theorem bittt_node_rpmpmmppmStage0Coordinate_checked :
    bittt_node_rpmpmmppmStage0.coordinate.check .bittt bittt_node_rpmpmmppmStage0Input bittt_node_rpmpmmppmStage0Facts6 bittt_node_rpmpmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmppmStage0Factors_checked bittt_node_rpmpmmppmStage0Cuts_checked

theorem bittt_node_rpmpmmppmStage0_checked : bittt_node_rpmpmmppmStage0.check .bittt bittt_node_rpmpmmppmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmppmStage0Signs_checked bittt_node_rpmpmmppmStage0Area_checked (bittt_node_rpmpmmppmStage0Records_eq ▸ bittt_node_rpmpmmppmStage0Coordinate_checked)

def bittt_node_rpmpmmppmStage1Input : Box := [((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (100387) 1000000), (mkRat (124061) 500000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (384867) 500000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]

def bittt_node_rpmpmmppmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmpmmppmStage1SignData1 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmppmStage1Facts1 : List SFact := bittt_node_rpmpmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts0
theorem bittt_node_rpmpmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts0 bittt_node_rpmpmmppmStage1SignData1 = some bittt_node_rpmpmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1SignData2 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmppmStage1Facts2 : List SFact := bittt_node_rpmpmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts1
theorem bittt_node_rpmpmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts1 bittt_node_rpmpmmppmStage1SignData2 = some bittt_node_rpmpmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1SignData3 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmppmStage1Facts3 : List SFact := bittt_node_rpmpmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts2
theorem bittt_node_rpmpmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts2 bittt_node_rpmpmmppmStage1SignData3 = some bittt_node_rpmpmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1SignData4 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmppmStage1Facts4 : List SFact := bittt_node_rpmpmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts3
theorem bittt_node_rpmpmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts3 bittt_node_rpmpmmppmStage1SignData4 = some bittt_node_rpmpmmppmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1SignData5 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmppmStage1Facts5 : List SFact := bittt_node_rpmpmmppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts4
theorem bittt_node_rpmpmmppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts4 bittt_node_rpmpmmppmStage1SignData5 = some bittt_node_rpmpmmppmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1SignData6 : List SignStep := (bittt_node_rpmpmmppmStage1.signs.drop 40).take 3
def bittt_node_rpmpmmppmStage1Facts6 : List SFact := bittt_node_rpmpmmppmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmppmStage1Facts5
theorem bittt_node_rpmpmmppmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts5 bittt_node_rpmpmmppmStage1SignData6 = some bittt_node_rpmpmmppmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts0 bittt_node_rpmpmmppmStage1.signs = some bittt_node_rpmpmmppmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmppmStage1SignData1 ++ (bittt_node_rpmpmmppmStage1SignData2 ++ (bittt_node_rpmpmmppmStage1SignData3 ++ (bittt_node_rpmpmmppmStage1SignData4 ++ (bittt_node_rpmpmmppmStage1SignData5 ++ (bittt_node_rpmpmmppmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts0 steps = some bittt_node_rpmpmmppmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmppmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmppmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmppmStage1Signs5_checked (bittt_node_rpmpmmppmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmppmStage1.area.seeds (56,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Seeds_checked : bittt_node_rpmpmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage1Seeds0_checked, bittt_node_rpmpmmppmStage1Seeds1_checked, bittt_node_rpmpmmppmStage1Seeds2_checked, bittt_node_rpmpmmppmStage1Seeds3_checked, bittt_node_rpmpmmppmStage1Seeds4_checked, bittt_node_rpmpmmppmStage1Seeds5_checked, bittt_node_rpmpmmppmStage1Seeds6_checked, bittt_node_rpmpmmppmStage1Seeds7_checked]

def bittt_node_rpmpmmppmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (243401) 500000))⟩,
    ⟨25, true, ((mkRat (53632680147) 500000000000))⟩,
    ⟨28, true, ((mkRat (211126757603) 500000000000))⟩,
    ⟨34, true, ((mkRat (452701867811) 500000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (7694426911) 62500000000))⟩,
    ⟨47, true, ((mkRat (426259962097) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (5328595453) 40000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (151905399201) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (183009) 200000))⟩,
    ⟨24, false, ((mkRat (183009) 200000))⟩,
    ⟨34, false, ((mkRat (989922450231) 1000000000000))⟩,
    ⟨37, false, ((mkRat (402171937133) 500000000000))⟩,
    ⟨38, false, ((mkRat (93976478839) 100000000000))⟩,
    ⟨48, false, ((mkRat (793816015039) 1000000000000))⟩,
    ⟨49, false, ((mkRat (103910359699) 125000000000))⟩,
    ⟨79, false, ((mkRat (63085333917) 125000000000))⟩,
    ⟨345, false, ((mkRat (141334574839) 250000000000))⟩,
    ⟨347, false, ((mkRat (35105598099) 50000000000))⟩,
    ⟨348, false, ((mkRat (140430488913) 200000000000))⟩,
    ⟨379, false, ((mkRat (10617807093) 50000000000))⟩,
    ⟨389, false, ((mkRat (216500718907) 1000000000000))⟩,
    ⟨458, false, ((mkRat (121704612953) 200000000000))⟩,
    ⟨39, false, ((mkRat (54043) 125000))⟩,
    ⟨45, true, ((mkRat (153969) 1000000))⟩,
    ⟨35, true, ((mkRat (62047) 500000))⟩,
    ⟨58, true, ((mkRat (94589) 1000000))⟩,
    ⟨35, true, ((mkRat (37643) 250000))⟩,
    ⟨45, true, ((mkRat (41287) 200000))⟩,
    ⟨347, true, ((mkRat (172021) 500000))⟩,
    ⟨39, true, ((mkRat (211853) 1000000))⟩,
    ⟨348, true, ((mkRat (172021) 500000))⟩,
    ⟨46, true, ((mkRat (182901) 1000000))⟩,
    ⟨468, true, ((mkRat (25623) 250000))⟩,
    ⟨78, true, ((mkRat (74193) 500000))⟩,
    ⟨489, true, ((mkRat (104649) 500000))⟩,
    ⟨245, true, ((mkRat (1928) 15625))⟩,
    ⟨356, true, ((mkRat (62537) 500000))⟩,
    ⟨579, true, ((mkRat (29923) 250000))⟩,
    ⟨589, true, ((mkRat (119841) 1000000))⟩,
    ⟨467, true, ((mkRat (108473) 1000000))⟩,
    ⟨567, true, ((mkRat (97631) 1000000))⟩,
    ⟨689, true, ((mkRat (132023) 1000000))⟩,
    ⟨479, true, ((mkRat (219349) 1000000))⟩,
    ⟨36, false, ((mkRat (357011) 500000))⟩,
    ⟨47, true, ((mkRat (445101) 1000000))⟩,
    ⟨36, true, ((mkRat (184323) 500000))⟩,
    ⟨79, false, ((mkRat (499491) 1000000))⟩,
    ⟨48, true, ((mkRat (378393) 1000000))⟩,
    ⟨79, true, ((mkRat (76423) 250000))⟩,
    ⟨89, true, ((mkRat (30743) 100000))⟩,
    ⟨345, true, ((mkRat (155537) 500000))⟩,
    ⟨347, true, ((mkRat (405349) 1000000))⟩,
    ⟨348, true, ((mkRat (197649) 500000))⟩,
    ⟨357, true, ((mkRat (76423) 250000))⟩,
    ⟨368, true, ((mkRat (318023) 1000000))⟩,
    ⟨457, true, ((mkRat (9347) 31250))⟩,
    ⟨458, true, ((mkRat (72123) 250000))⟩,
    ⟨67, true, ((mkRat (5711) 40000))⟩,
    ⟨359, true, ((mkRat (109027) 1000000))⟩,
    ⟨678, true, ((mkRat (98203) 1000000))⟩,
    ⟨145, true, ((mkRat (1573) 15625))⟩,
    ⟨58, true, ((mkRat (108019) 1000000))⟩,
    ⟨568, true, ((mkRat (119991) 1000000))⟩,
    ⟨39, false, ((mkRat (101413) 250000))⟩,
    ⟨489, true, ((mkRat (120443) 500000))⟩,
    ⟨689, true, ((mkRat (17989) 100000))⟩,
    ⟨579, true, ((mkRat (127137) 1000000))⟩,
    ⟨589, true, ((mkRat (13013) 100000))⟩,
    ⟨678, true, ((mkRat (24799) 250000))⟩,
    ⟨35, true, ((mkRat (8433) 50000))⟩,
    ⟨45, true, ((mkRat (26511) 125000))⟩,
    ⟨345, false, ((mkRat (528509) 1000000))⟩,
    ⟨358, false, ((mkRat (612811) 1000000))⟩,
    ⟨46, true, ((mkRat (196641) 1000000))⟩,
    ⟨368, false, ((mkRat (140719) 250000))⟩,
    ⟨467, true, ((mkRat (3099) 25000))⟩,
    ⟨468, true, ((mkRat (30081) 250000))⟩,
    ⟨29, true, ((mkRat (5899) 31250))⟩,
    ⟨479, false, ((mkRat (100761) 200000))⟩,
    ⟨79, false, ((mkRat (245223) 500000))⟩,
    ⟨47, true, ((mkRat (28961) 62500))⟩,
    ⟨48, true, ((mkRat (81993) 200000))⟩,
    ⟨79, true, ((mkRat (313137) 1000000))⟩,
    ⟨89, true, ((mkRat (331149) 1000000))⟩,
    ⟨348, true, ((mkRat (213443) 500000))⟩,
    ⟨368, true, ((mkRat (36589) 100000))⟩,
    ⟨458, true, ((mkRat (66663) 200000))⟩,
    ⟨27, true, ((mkRat (96203) 250000))⟩,
    ⟨25, true, ((mkRat (27191) 250000))⟩,
    ⟨58, true, ((mkRat (27839) 250000))⟩,
    ⟨35, true, ((mkRat (17177) 100000))⟩,
    ⟨45, true, ((mkRat (43893) 200000))⟩,
    ⟨234, true, ((mkRat (114447) 500000))⟩,
    ⟨134, true, ((mkRat (31217) 200000))⟩,
    ⟨46, true, ((mkRat (197939) 1000000))⟩,
    ⟨468, true, ((mkRat (13377) 100000))⟩,
    ⟨78, true, ((mkRat (153303) 1000000))⟩,
    ⟨245, true, ((mkRat (63629) 500000))⟩,
    ⟨356, true, ((mkRat (32699) 250000))⟩,
    ⟨579, true, ((mkRat (72609) 500000))⟩,
    ⟨589, true, ((mkRat (77313) 500000))⟩,
    ⟨479, true, ((mkRat (272411) 1000000))⟩,
    ⟨36, false, ((mkRat (87373) 125000))⟩,
    ⟨47, true, ((mkRat (63301) 125000))⟩,
    ⟨48, true, ((mkRat (424709) 1000000))⟩,
    ⟨79, true, ((mkRat (165609) 500000))⟩,
    ⟨345, true, ((mkRat (79199) 250000))⟩,
    ⟨347, true, ((mkRat (458411) 1000000))⟩,
    ⟨357, true, ((mkRat (69449) 200000))⟩,
    ⟨458, true, ((mkRat (346761) 1000000))⟩,
    ⟨67, true, ((mkRat (72621) 500000))⟩,
    ⟨359, true, ((mkRat (109529) 1000000))⟩,
    ⟨145, true, ((mkRat (101393) 1000000))⟩,
    ⟨58, true, ((mkRat (5649) 50000))⟩,
    ⟨568, true, ((mkRat (1007) 8000))⟩,
    ⟨39, false, ((mkRat (190063) 500000))⟩,
    ⟨489, true, ((mkRat (134421) 500000))⟩,
    ⟨689, true, ((mkRat (51751) 250000))⟩,
    ⟨235, true, ((mkRat (108203) 1000000))⟩,
    ⟨678, true, ((mkRat (49873) 500000))⟩,
    ⟨45, true, ((mkRat (1821) 8000))⟩,
    ⟨345, false, ((mkRat (254969) 500000))⟩,
    ⟨357, false, ((mkRat (539567) 1000000))⟩,
    ⟨358, false, ((mkRat (606781) 1000000))⟩,
    ⟨46, true, ((mkRat (51659) 250000))⟩,
    ⟨356, false, ((mkRat (161969) 500000))⟩,
    ⟨367, false, ((mkRat (544421) 1000000))⟩,
    ⟨368, false, ((mkRat (17397) 31250))⟩,
    ⟨468, true, ((mkRat (141093) 1000000))⟩,
    ⟨79, false, ((mkRat (121433) 250000))⟩,
    ⟨48, true, ((mkRat (440729) 1000000))⟩,
    ⟨89, true, ((mkRat (180303) 500000))⟩,
    ⟨348, true, ((mkRat (227421) 500000))⟩,
    ⟨368, true, ((mkRat (98251) 250000))⟩,
    ⟨27, true, ((mkRat (77771) 200000))⟩,
    ⟨25, true, ((mkRat (110593) 1000000))⟩,
    ⟨35, true, ((mkRat (173437) 1000000))⟩,
    ⟨45, true, ((mkRat (114917) 500000))⟩,
    ⟨234, true, ((mkRat (48853) 200000))⟩,
    ⟨134, true, ((mkRat (498) 3125))⟩,
    ⟨46, true, ((mkRat (207039) 1000000))⟩,
    ⟨468, true, ((mkRat (29793) 200000))⟩,
    ⟨78, true, ((mkRat (159003) 1000000))⟩,
    ⟨245, true, ((mkRat (63787) 500000))⟩,
    ⟨58, true, ((mkRat (114797) 1000000))⟩,
    ⟨356, true, ((mkRat (131869) 1000000))⟩,
    ⟨257, true, ((mkRat (196003) 1000000))⟩,
    ⟨579, true, ((mkRat (157799) 1000000))⟩,
    ⟨589, true, ((mkRat (168917) 1000000))⟩,
    ⟨479, true, ((mkRat (146761) 500000))⟩,
    ⟨27, true, ((mkRat (99899) 250000))⟩,
    ⟨36, false, ((mkRat (172471) 250000))⟩,
    ⟨47, true, ((mkRat (55947) 100000))⟩,
    ⟨48, true, ((mkRat (112251) 250000))⟩,
    ⟨79, true, ((mkRat (343799) 1000000))⟩,
    ⟨89, true, ((mkRat (188357) 500000))⟩,
    ⟨345, true, ((mkRat (317869) 1000000))⟩,
    ⟨347, true, ((mkRat (239761) 500000))⟩,
    ⟨357, true, ((mkRat (45041) 125000))⟩,
    ⟨458, true, ((mkRat (2299) 6250))⟩,
    ⟨67, true, ((mkRat (146527) 1000000))⟩,
    ⟨359, true, ((mkRat (10957) 100000))⟩,
    ⟨145, true, ((mkRat (20389) 200000))⟩,
    ⟨568, true, ((mkRat (129141) 1000000))⟩,
    ⟨39, false, ((mkRat (73509) 200000))⟩,
    ⟨489, true, ((mkRat (288823) 1000000))⟩,
    ⟨689, true, ((mkRat (111503) 500000))⟩,
    ⟨235, true, ((mkRat (54961) 500000))⟩,
    ⟨678, true, ((mkRat (3137) 31250))⟩,
    ⟨25, true, ((mkRat (2253) 20000))⟩,
    ⟨45, true, ((mkRat (239993) 1000000))⟩,
    ⟨345, false, ((mkRat (250619) 500000))⟩,
    ⟨357, false, ((mkRat (268499) 500000))⟩,
    ⟨358, false, ((mkRat (12071) 20000))⟩,
    ⟨46, true, ((mkRat (212517) 1000000))⟩,
    ⟨356, false, ((mkRat (157619) 500000))⟩,
    ⟨367, false, ((mkRat (541207) 1000000))⟩,
    ⟨368, false, ((mkRat (27679) 50000))⟩,
    ⟨468, true, ((mkRat (477) 3125))⟩,
    ⟨79, false, ((mkRat (482761) 1000000))⟩,
    ⟨27, true, ((mkRat (401653) 1000000))⟩,
    ⟨48, true, ((mkRat (458157) 1000000))⟩,
    ⟨348, true, ((mkRat (474823) 1000000))⟩,
    ⟨368, true, ((mkRat (204503) 500000))⟩,
    ⟨25, true, ((mkRat (113739) 1000000))⟩,
    ⟨35, true, ((mkRat (34901) 200000))⟩,
    ⟨45, true, ((mkRat (24147) 100000))⟩,
    ⟨234, true, ((mkRat (126313) 500000))⟩,
    ⟨389, false, ((mkRat (213751) 1000000))⟩,
    ⟨134, true, ((mkRat (161701) 1000000))⟩,
    ⟨46, true, ((mkRat (212791) 1000000))⟩,
    ⟨468, true, ((mkRat (158761) 1000000))⟩,
    ⟨78, true, ((mkRat (166739) 1000000))⟩,
    ⟨245, true, ((mkRat (63893) 500000))⟩,
    ⟨58, true, ((mkRat (118631) 1000000))⟩,
    ⟨356, true, ((mkRat (33111) 250000))⟩,
    ⟨257, true, ((mkRat (41361) 200000))⟩,
    ⟨258, true, ((mkRat (24377) 125000))⟩,
    ⟨579, true, ((mkRat (82091) 500000))⟩,
    ⟨589, true, ((mkRat (176717) 1000000))⟩,
    ⟨479, true, ((mkRat (154323) 500000))⟩,
    ⟨27, true, ((mkRat (51693) 125000))⟩,
    ⟨28, true, ((mkRat (213693) 500000))⟩,
    ⟨36, false, ((mkRat (171033) 250000))⟩,
    ⟨47, true, ((mkRat (580581) 1000000))⟩,
    ⟨48, true, ((mkRat (58069) 125000))⟩,
    ⟨79, true, ((mkRat (175091) 500000))⟩,
    ⟨89, true, ((mkRat (97087) 250000))⟩,
    ⟨345, true, ((mkRat (79611) 250000))⟩,
    ⟨347, true, ((mkRat (247323) 500000))⟩,
    ⟨357, true, ((mkRat (11461) 31250))⟩,
    ⟨458, true, ((mkRat (190451) 500000))⟩,
    ⟨67, true, ((mkRat (147337) 1000000))⟩,
    ⟨359, true, ((mkRat (109597) 1000000))⟩,
    ⟨145, true, ((mkRat (102339) 1000000))⟩,
    ⟨568, true, ((mkRat (131139) 1000000))⟩,
    ⟨39, false, ((mkRat (180581) 500000))⟩,
    ⟨489, true, ((mkRat (302191) 1000000))⟩,
    ⟨689, true, ((mkRat (116261) 500000))⟩,
    ⟨235, true, ((mkRat (55429) 500000))⟩,
    ⟨678, true, ((mkRat (101249) 1000000))⟩,
    ⟨25, true, ((mkRat (11603) 100000))⟩,
    ⟨45, true, ((mkRat (245537) 1000000))⟩,
    ⟨345, false, ((mkRat (495317) 1000000))⟩,
    ⟨357, false, ((mkRat (66919) 125000))⟩,
    ⟨358, false, ((mkRat (600951) 1000000))⟩,
    ⟨46, true, ((mkRat (108049) 500000))⟩,
    ⟨356, false, ((mkRat (309317) 1000000))⟩,
    ⟨367, false, ((mkRat (269487) 500000))⟩,
    ⟨368, false, ((mkRat (137829) 250000))⟩,
    ⟨468, true, ((mkRat (160669) 1000000))⟩,
    ⟨29, true, ((mkRat (23681) 125000))⟩,
    ⟨79, false, ((mkRat (479999) 1000000))⟩,
    ⟨36, true, ((mkRat (41141) 100000))⟩,
    ⟨468, false, ((mkRat (76877) 200000))⟩,
    ⟨27, true, ((mkRat (83167) 200000))⟩,
    ⟨48, true, ((mkRat (469767) 1000000))⟩,
    ⟨348, true, ((mkRat (488191) 1000000))⟩,
    ⟨368, true, ((mkRat (209261) 500000))⟩,
    ⟨25, true, ((mkRat (117273) 1000000))⟩,
    ⟨35, true, ((mkRat (175509) 1000000))⟩,
    ⟨45, true, ((mkRat (4939) 20000))⟩,
    ⟨234, true, ((mkRat (257091) 1000000))⟩,
    ⟨379, false, ((mkRat (41757) 200000))⟩,
    ⟨389, false, ((mkRat (208801) 1000000))⟩,
    ⟨134, true, ((mkRat (163267) 1000000))⟩,
    ⟨46, true, ((mkRat (54091) 250000))⟩,
    ⟨356, true, ((mkRat (132987) 1000000))⟩,
    ⟨468, true, ((mkRat (82631) 500000))⟩,
    ⟨78, true, ((mkRat (85907) 500000))⟩,
    ⟨245, true, ((mkRat (31993) 250000))⟩,
    ⟨58, true, ((mkRat (121233) 1000000))⟩,
    ⟨67, true, ((mkRat (18583) 125000))⟩,
    ⟨257, true, ((mkRat (213333) 1000000))⟩,
    ⟨258, true, ((mkRat (100079) 500000))⟩,
    ⟨579, true, ((mkRat (10491) 62500))⟩,
    ⟨589, true, ((mkRat (182179) 1000000))⟩,
    ⟨479, true, ((mkRat (318001) 1000000))⟩,
    ⟨24, true, ((mkRat (98439) 200000))⟩,
    ⟨27, true, ((mkRat (211803) 500000))⟩,
    ⟨28, true, ((mkRat (54833) 125000))⟩,
    ⟨36, false, ((mkRat (680559) 1000000))⟩,
    ⟨47, true, ((mkRat (119141) 200000))⟩,
    ⟨48, true, ((mkRat (237313) 500000))⟩,
    ⟨79, true, ((mkRat (5529) 15625))⟩,
    ⟨89, true, ((mkRat (99103) 250000))⟩,
    ⟨345, true, ((mkRat (318987) 1000000))⟩,
    ⟨347, true, ((mkRat (504001) 1000000))⟩,
    ⟨357, true, ((mkRat (370453) 1000000))⟩,
    ⟨458, true, ((mkRat (389401) 1000000))⟩,
    ⟨359, true, ((mkRat (109621) 1000000))⟩,
    ⟨145, true, ((mkRat (51301) 500000))⟩,
    ⟨568, true, ((mkRat (132437) 1000000))⟩,
    ⟨39, false, ((mkRat (22343) 62500))⟩,
    ⟨489, true, ((mkRat (310981) 1000000))⟩,
    ⟨689, true, ((mkRat (238379) 1000000))⟩,
    ⟨235, true, ((mkRat (111357) 1000000))⟩,
    ⟨678, true, ((mkRat (101817) 1000000))⟩,
    ⟨25, true, ((mkRat (118779) 1000000))⟩,
    ⟨45, true, ((mkRat (6247) 25000))⟩,
    ⟨345, false, ((mkRat (245329) 500000))⟩,
    ⟨357, false, ((mkRat (533113) 1000000))⟩,
    ⟨358, false, ((mkRat (299021) 500000))⟩,
    ⟨46, true, ((mkRat (109487) 500000))⟩,
    ⟨356, false, ((mkRat (152329) 500000))⟩,
    ⟨367, false, ((mkRat (537001) 1000000))⟩,
    ⟨368, false, ((mkRat (549333) 1000000))⟩,
    ⟨468, true, ((mkRat (8317) 50000))⟩,
    ⟨29, true, ((mkRat (23957) 125000))⟩,
    ⟨79, false, ((mkRat (29859) 62500))⟩,
    ⟨36, true, ((mkRat (413601) 1000000))⟩,
    ⟨468, false, ((mkRat (383087) 1000000))⟩,
    ⟨27, true, ((mkRat (53139) 125000))⟩,
    ⟨38, true, ((mkRat (140253) 200000))⟩,
    ⟨48, true, ((mkRat (239157) 500000))⟩,
    ⟨348, true, ((mkRat (496981) 1000000))⟩,
    ⟨368, true, ((mkRat (424379) 1000000))⟩,
    ⟨25, true, ((mkRat (120063) 1000000))⟩,
    ⟨35, true, ((mkRat (176337) 1000000))⟩,
    ⟨45, true, ((mkRat (12553) 50000))⟩,
    ⟨234, true, ((mkRat (259733) 1000000))⟩,
    ⟨379, false, ((mkRat (12871) 62500))⟩,
    ⟨39, true, ((mkRat (212803) 1000000))⟩,
    ⟨389, false, ((mkRat (102603) 500000))⟩,
    ⟨134, true, ((mkRat (164297) 1000000))⟩,
    ⟨46, true, ((mkRat (219197) 1000000))⟩,
    ⟨356, true, ((mkRat (5407) 40000))⟩,
    ⟨468, true, ((mkRat (169973) 1000000))⟩,
    ⟨78, true, ((mkRat (43821) 250000))⟩,
    ⟨245, true, ((mkRat (128119) 1000000))⟩,
    ⟨58, true, ((mkRat (24607) 200000))⟩,
    ⟨67, true, ((mkRat (18821) 125000))⟩,
    ⟨569, true, ((mkRat (46771) 500000))⟩,
    ⟨257, true, ((mkRat (108979) 500000))⟩,
    ⟨258, true, ((mkRat (102421) 500000))⟩,
    ⟨579, true, ((mkRat (17011) 100000))⟩,
    ⟨589, true, ((mkRat (92993) 500000))⟩,
    ⟨479, true, ((mkRat (64813) 200000))⟩,
    ⟨24, true, ((mkRat (249621) 500000))⟩,
    ⟨27, true, ((mkRat (431021) 1000000))⟩,
    ⟨28, true, ((mkRat (22397) 50000))⟩,
    ⟨36, false, ((mkRat (338863) 500000))⟩,
    ⟨47, true, ((mkRat (30253) 50000))⟩,
    ⟨38, true, ((mkRat (140443) 200000))⟩,
    ⟨48, true, ((mkRat (48217) 100000))⟩,
    ⟨69, true, ((mkRat (139771) 500000))⟩,
    ⟨79, true, ((mkRat (35611) 100000))⟩,
    ⟨89, true, ((mkRat (402021) 1000000))⟩,
    ⟨345, true, ((mkRat (12847) 40000))⟩,
    ⟨347, true, ((mkRat (102013) 200000))⟩,
    ⟨357, true, ((mkRat (372731) 1000000))⟩,
    ⟨458, true, ((mkRat (39541) 100000))⟩,
    ⟨459, true, ((mkRat (139771) 500000))⟩,
    ⟨359, true, ((mkRat (54887) 500000))⟩,
    ⟨145, true, ((mkRat (102783) 1000000))⟩,
    ⟨568, true, ((mkRat (133247) 1000000))⟩,
    ⟨39, false, ((mkRat (177617) 500000))⟩,
    ⟨489, true, ((mkRat (79213) 250000))⟩,
    ⟨689, true, ((mkRat (48409) 200000))⟩,
    ⟨235, true, ((mkRat (111653) 1000000))⟩,
    ⟨678, true, ((mkRat (20441) 200000))⟩,
    ⟨25, true, ((mkRat (121213) 1000000))⟩,
    ⟨35, true, ((mkRat (88261) 500000))⟩,
    ⟨45, true, ((mkRat (252881) 1000000))⟩,
    ⟨345, false, ((mkRat (487121) 1000000))⟩,
    ⟨357, false, ((mkRat (265639) 500000))⟩,
    ⟨358, false, ((mkRat (595729) 1000000))⟩,
    ⟨46, true, ((mkRat (221137) 1000000))⟩,
    ⟨356, false, ((mkRat (301121) 1000000))⟩,
    ⟨367, false, ((mkRat (133863) 250000))⟩,
    ⟨368, false, ((mkRat (273891) 500000))⟩,
    ⟨468, true, ((mkRat (170373) 1000000))⟩,
    ⟨29, true, ((mkRat (96909) 500000))⟩,
    ⟨39, true, ((mkRat (3327) 15625))⟩,
    ⟨79, false, ((mkRat (475907) 1000000))⟩,
    ⟨36, true, ((mkRat (26029) 62500))⟩,
    ⟨468, false, ((mkRat (382277) 1000000))⟩,
    ⟨27, true, ((mkRat (432171) 1000000))⟩,
    ⟨38, true, ((mkRat (707949) 1000000))⟩,
    ⟨48, true, ((mkRat (48451) 100000))⟩,
    ⟨348, true, ((mkRat (125713) 250000))⟩,
    ⟨368, true, ((mkRat (85609) 200000))⟩,
    ⟨25, true, ((mkRat (15291) 125000))⟩,
    ⟨35, true, ((mkRat (44307) 250000))⟩,
    ⟨45, true, ((mkRat (253857) 1000000))⟩,
    ⟨234, true, ((mkRat (261381) 1000000))⟩,
    ⟨379, false, ((mkRat (51047) 250000))⟩,
    ⟨39, true, ((mkRat (26711) 125000))⟩,
    ⟨389, false, ((mkRat (202771) 1000000))⟩,
    ⟨134, true, ((mkRat (32997) 200000))⟩,
    ⟨46, true, ((mkRat (221323) 1000000))⟩,
    ⟨356, true, ((mkRat (2731) 20000))⟩,
    ⟨468, true, ((mkRat (21669) 125000))⟩,
    ⟨78, true, ((mkRat (177427) 1000000))⟩,
    ⟨245, true, ((mkRat (128267) 1000000))⟩,
    ⟨58, true, ((mkRat (62163) 500000))⟩,
    ⟨67, true, ((mkRat (4751) 31250))⟩,
    ⟨569, true, ((mkRat (47207) 500000))⟩,
    ⟨257, true, ((mkRat (110599) 500000))⟩,
    ⟨258, true, ((mkRat (208517) 1000000))⟩,
    ⟨579, true, ((mkRat (172193) 1000000))⟩,
    ⟨589, true, ((mkRat (94677) 500000))⟩,
    ⟨479, true, ((mkRat (65619) 200000))⟩,
    ⟨24, true, ((mkRat (126113) 250000))⟩,
    ⟨27, true, ((mkRat (218263) 500000))⟩,
    ⟨28, true, ((mkRat (455171) 1000000))⟩,
    ⟨36, false, ((mkRat (1689) 2500))⟩,
    ⟨47, true, ((mkRat (152781) 250000))⟩,
    ⟨38, true, ((mkRat (708709) 1000000))⟩,
    ⟨48, true, ((mkRat (19507) 40000))⟩,
    ⟨69, true, ((mkRat (140207) 500000))⟩,
    ⟨79, true, ((mkRat (358193) 1000000))⟩,
    ⟨89, true, ((mkRat (10167) 25000))⟩,
    ⟨345, true, ((mkRat (6451) 20000))⟩,
    ⟨347, true, ((mkRat (102819) 200000))⟩,
    ⟨357, true, ((mkRat (374967) 1000000))⟩,
    ⟨459, true, ((mkRat (140207) 500000))⟩,
    ⟨359, true, ((mkRat (109917) 1000000))⟩,
    ⟨145, true, ((mkRat (102909) 1000000))⟩,
    ⟨568, true, ((mkRat (66883) 500000))⟩,
    ⟨39, false, ((mkRat (353151) 1000000))⟩,
    ⟨489, true, ((mkRat (321149) 1000000))⟩,
    ⟨689, true, ((mkRat (30581) 125000))⟩,
    ⟨235, true, ((mkRat (111837) 1000000))⟩,
    ⟨678, true, ((mkRat (20489) 200000))⟩,
    ⟨25, true, ((mkRat (123179) 1000000))⟩,
    ⟨35, true, ((mkRat (177377) 1000000))⟩,
    ⟨45, true, ((mkRat (127521) 500000))⟩,
    ⟨345, false, ((mkRat (484393) 1000000))⟩,
    ⟨357, false, ((mkRat (264941) 500000))⟩,
    ⟨358, false, ((mkRat (296963) 500000))⟩,
    ⟨46, true, ((mkRat (222797) 1000000))⟩,
    ⟨356, false, ((mkRat (298393) 1000000))⟩,
    ⟨367, false, ((mkRat (106849) 200000))⟩,
    ⟨368, false, ((mkRat (273283) 500000))⟩,
    ⟨29, true, ((mkRat (97733) 500000))⟩,
    ⟨39, true, ((mkRat (213789) 1000000))⟩,
    ⟨79, false, ((mkRat (237281) 500000))⟩,
    ⟨36, true, ((mkRat (83723) 200000))⟩,
    ⟨468, false, ((mkRat (190879) 500000))⟩,
    ⟨27, true, ((mkRat (437377) 1000000))⟩,
    ⟨38, true, ((mkRat (713469) 1000000))⟩,
    ⟨48, true, ((mkRat (489149) 1000000))⟩,
    ⟨348, true, ((mkRat (507149) 1000000))⟩,
    ⟨368, true, ((mkRat (53831) 125000))⟩,
    ⟨25, true, ((mkRat (62009) 500000))⟩,
    ⟨35, true, ((mkRat (177899) 1000000))⟩,
    ⟨45, true, ((mkRat (51153) 200000))⟩,
    ⟨234, true, ((mkRat (262923) 1000000))⟩,
    ⟨379, false, ((mkRat (202573) 1000000))⟩,
    ⟨39, true, ((mkRat (214419) 1000000))⟩,
    ⟨389, false, ((mkRat (200589) 1000000))⟩,
    ⟨134, true, ((mkRat (10343) 62500))⟩,
    ⟨46, true, ((mkRat (27867) 125000))⟩,
    ⟨356, true, ((mkRat (17187) 125000))⟩,
    ⟨468, true, ((mkRat (17591) 100000))⟩,
    ⟨78, true, ((mkRat (178931) 1000000))⟩,
    ⟨245, true, ((mkRat (64189) 500000))⟩,
    ⟨58, true, ((mkRat (31317) 250000))⟩,
    ⟨67, true, ((mkRat (30613) 200000))⟩,
    ⟨569, true, ((mkRat (23793) 250000))⟩,
    ⟨257, true, ((mkRat (223449) 1000000))⟩,
    ⟨258, true, ((mkRat (211323) 1000000))⟩,
    ⟨579, true, ((mkRat (34749) 200000))⟩,
    ⟨589, true, ((mkRat (191923) 1000000))⟩,
    ⟨479, true, ((mkRat (165653) 500000))⟩,
    ⟨24, true, ((mkRat (508161) 1000000))⟩,
    ⟨27, true, ((mkRat (440467) 1000000))⟩,
    ⟨28, true, ((mkRat (460609) 1000000))⟩,
    ⟨36, false, ((mkRat (673987) 1000000))⟩,
    ⟨47, true, ((mkRat (307577) 500000))⟩,
    ⟨38, true, ((mkRat (714099) 1000000))⟩,
    ⟨48, true, ((mkRat (245923) 500000))⟩,
    ⟨69, true, ((mkRat (70293) 250000))⟩,
    ⟨79, true, ((mkRat (71949) 200000))⟩,
    ⟨89, true, ((mkRat (410191) 1000000))⟩,
    ⟨345, true, ((mkRat (40437) 125000))⟩,
    ⟨347, true, ((mkRat (258653) 500000))⟩,
    ⟨357, true, ((mkRat (188331) 500000))⟩,
    ⟨459, true, ((mkRat (70293) 250000))⟩,
    ⟨359, true, ((mkRat (55017) 500000))⟩,
    ⟨145, true, ((mkRat (51501) 500000))⟩,
    ⟨35, false, ((mkRat (167341) 500000))⟩,
    ⟨568, true, ((mkRat (8383) 62500))⟩,
    ⟨39, false, ((mkRat (351599) 1000000))⟩,
    ⟨489, true, ((mkRat (40543) 125000))⟩,
    ⟨689, true, ((mkRat (246531) 1000000))⟩,
    ⟨235, true, ((mkRat (11201) 100000))⟩,
    ⟨678, true, ((mkRat (102613) 1000000))⟩,
    ⟨25, true, ((mkRat (124623) 1000000))⟩,
    ⟨35, true, ((mkRat (178023) 1000000))⟩,
    ⟨45, true, ((mkRat (51311) 200000))⟩,
    ⟨345, false, ((mkRat (482331) 1000000))⟩,
    ⟨357, false, ((mkRat (132197) 250000))⟩,
    ⟨358, false, ((mkRat (296259) 500000))⟩,
    ⟨36, false, ((mkRat (672713) 1000000))⟩,
    ⟨46, true, ((mkRat (224041) 1000000))⟩,
    ⟨356, false, ((mkRat (296331) 1000000))⟩,
    ⟨367, false, ((mkRat (133329) 250000))⟩,
    ⟨368, false, ((mkRat (545629) 1000000))⟩,
    ⟨29, true, ((mkRat (196677) 1000000))⟩,
    ⟨39, true, ((mkRat (107251) 500000))⟩,
    ⟨79, false, ((mkRat (118391) 250000))⟩,
    ⟨36, true, ((mkRat (420277) 1000000))⟩,
    ⟨468, false, ((mkRat (95349) 250000))⟩,
    ⟨27, true, ((mkRat (27567) 62500))⟩,
    ⟨38, true, ((mkRat (717693) 1000000))⟩,
    ⟨48, true, ((mkRat (492951) 1000000))⟩,
    ⟨348, true, ((mkRat (63793) 125000))⟩,
    ⟨368, true, ((mkRat (432531) 1000000))⟩,
    ⟨25, true, ((mkRat (125243) 1000000))⟩,
    ⟨35, true, ((mkRat (89207) 500000))⟩,
    ⟨45, true, ((mkRat (51419) 200000))⟩,
    ⟨234, true, ((mkRat (264083) 1000000))⟩,
    ⟨39, true, ((mkRat (107489) 500000))⟩,
    ⟨389, false, ((mkRat (198951) 1000000))⟩,
    ⟨134, true, ((mkRat (82931) 500000))⟩,
    ⟨46, true, ((mkRat (44829) 200000))⟩,
    ⟨356, true, ((mkRat (69087) 500000))⟩,
    ⟨468, true, ((mkRat (177839) 1000000))⟩,
    ⟨78, true, ((mkRat (179961) 1000000))⟩,
    ⟨245, true, ((mkRat (64231) 500000))⟩,
    ⟨58, true, ((mkRat (12597) 100000))⟩,
    ⟨67, true, ((mkRat (15387) 100000))⟩,
    ⟨569, true, ((mkRat (19151) 200000))⟩,
    ⟨257, true, ((mkRat (225113) 1000000))⟩,
    ⟨258, true, ((mkRat (5337) 25000))⟩,
    ⟨579, true, ((mkRat (174897) 1000000))⟩,
    ⟨589, true, ((mkRat (7753) 40000))⟩,
    ⟨479, true, ((mkRat (333743) 1000000))⟩,
    ⟨24, true, ((mkRat (1277) 2500))⟩,
    ⟨27, true, ((mkRat (110839) 250000))⟩,
    ⟨28, true, ((mkRat (464693) 1000000))⟩,
    ⟨47, true, ((mkRat (123673) 200000))⟩,
    ⟨38, true, ((mkRat (718169) 1000000))⟩,
    ⟨48, true, ((mkRat (61873) 125000))⟩,
    ⟨69, true, ((mkRat (56351) 200000))⟩,
    ⟨79, true, ((mkRat (360897) 1000000))⟩,
    ⟨89, true, ((mkRat (82559) 200000))⟩,
    ⟨345, true, ((mkRat (162087) 500000))⟩,
    ⟨347, true, ((mkRat (519743) 1000000))⟩,
    ⟨357, true, ((mkRat (377931) 1000000))⟩,
    ⟨459, true, ((mkRat (56351) 200000))⟩,
    ⟨359, true, ((mkRat (27531) 250000))⟩,
    ⟨145, true, ((mkRat (3221) 31250))⟩,
    ⟨568, true, ((mkRat (134389) 1000000))⟩,
    ⟨489, true, ((mkRat (163367) 500000))⟩,
    ⟨689, true, ((mkRat (247911) 1000000))⟩,
    ⟨235, true, ((mkRat (112139) 1000000))⟩,
    ⟨678, true, ((mkRat (12841) 125000))⟩,
    ⟨25, true, ((mkRat (125691) 1000000))⟩,
    ⟨35, true, ((mkRat (178507) 1000000))⟩,
    ⟨45, true, ((mkRat (128863) 500000))⟩,
    ⟨345, false, ((mkRat (240391) 500000))⟩,
    ⟨358, false, ((mkRat (73933) 125000))⟩,
    ⟨46, true, ((mkRat (224989) 1000000))⟩,
    ⟨356, false, ((mkRat (147391) 500000))⟩,
    ⟨368, false, ((mkRat (544921) 1000000))⟩,
    ⟨29, true, ((mkRat (3087) 15625))⟩,
    ⟨39, true, ((mkRat (215041) 1000000))⟩,
    ⟨79, false, ((mkRat (472821) 1000000))⟩,
    ⟨36, true, ((mkRat (210757) 500000))⟩,
    ⟨27, true, ((mkRat (110951) 250000))⟩,
    ⟨38, true, ((mkRat (180209) 250000))⟩,
    ⟨48, true, ((mkRat (123957) 250000))⟩,
    ⟨348, true, ((mkRat (256367) 500000))⟩,
    ⟨368, true, ((mkRat (433911) 1000000))⟩,
    ⟨25, true, ((mkRat (15769) 125000))⟩,
    ⟨35, true, ((mkRat (447) 2500))⟩,
    ⟨45, true, ((mkRat (258131) 1000000))⟩,
    ⟨39, true, ((mkRat (43079) 200000))⟩,
    ⟨468, true, ((mkRat (179291) 1000000))⟩,
    ⟨245, true, ((mkRat (5141) 40000))⟩,
    ⟨257, true, ((mkRat (226387) 1000000))⟩,
    ⟨579, true, ((mkRat (175749) 1000000))⟩,
    ⟨479, true, ((mkRat (335571) 1000000))⟩,
    ⟨679, true, ((mkRat (217551) 1000000))⟩,
    ⟨24, true, ((mkRat (64101) 125000))⟩,
    ⟨27, true, ((mkRat (445539) 1000000))⟩,
    ⟨38, true, ((mkRat (72119) 100000))⟩,
    ⟨79, true, ((mkRat (361749) 1000000))⟩,
    ⟨347, true, ((mkRat (521571) 1000000))⟩,
    ⟨357, true, ((mkRat (378873) 1000000))⟩,
    ⟨367, true, ((mkRat (403551) 1000000))⟩,
    ⟨458, true, ((mkRat (10167) 25000))⟩,
    ⟨13, true, ((mkRat (64101) 125000))⟩,
    ⟨35, false, ((mkRat (332471) 1000000))⟩,
    ⟨568, true, ((mkRat (134579) 1000000))⟩,
    ⟨35, true, ((mkRat (17887) 100000))⟩,
    ⟨36, true, ((mkRat (42243) 100000))⟩]
theorem bittt_node_rpmpmmppmStage1Records_eq : bittt_node_rpmpmmppmStage1Records = bittt_node_rpmpmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmppmStage1Area0_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area1_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area2_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area3_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area4_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area5_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area6_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area7_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area8_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area9_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area10_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area11_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area12_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area13_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area14_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area15_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area16_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area17_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area18_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area19_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area20_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area21_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area22_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area23_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area24_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area25_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area26_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area27_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area28_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area29_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area30_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area31_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area32_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area33_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area34_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area35_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area36_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area37_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area38_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area39_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area40_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area41_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area42_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area43_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area44_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area45_checked :
    bittt_node_rpmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records (540,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Area_checked :
    bittt_node_rpmpmmppmStage1.area.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 8)] bittt_node_rpmpmmppmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage1Area0_checked, bittt_node_rpmpmmppmStage1Area1_checked, bittt_node_rpmpmmppmStage1Area2_checked, bittt_node_rpmpmmppmStage1Area3_checked, bittt_node_rpmpmmppmStage1Area4_checked, bittt_node_rpmpmmppmStage1Area5_checked, bittt_node_rpmpmmppmStage1Area6_checked, bittt_node_rpmpmmppmStage1Area7_checked, bittt_node_rpmpmmppmStage1Area8_checked, bittt_node_rpmpmmppmStage1Area9_checked, bittt_node_rpmpmmppmStage1Area10_checked, bittt_node_rpmpmmppmStage1Area11_checked, bittt_node_rpmpmmppmStage1Area12_checked, bittt_node_rpmpmmppmStage1Area13_checked, bittt_node_rpmpmmppmStage1Area14_checked, bittt_node_rpmpmmppmStage1Area15_checked, bittt_node_rpmpmmppmStage1Area16_checked, bittt_node_rpmpmmppmStage1Area17_checked, bittt_node_rpmpmmppmStage1Area18_checked, bittt_node_rpmpmmppmStage1Area19_checked, bittt_node_rpmpmmppmStage1Area20_checked, bittt_node_rpmpmmppmStage1Area21_checked, bittt_node_rpmpmmppmStage1Area22_checked, bittt_node_rpmpmmppmStage1Area23_checked, bittt_node_rpmpmmppmStage1Area24_checked, bittt_node_rpmpmmppmStage1Area25_checked, bittt_node_rpmpmmppmStage1Area26_checked, bittt_node_rpmpmmppmStage1Area27_checked, bittt_node_rpmpmmppmStage1Area28_checked, bittt_node_rpmpmmppmStage1Area29_checked, bittt_node_rpmpmmppmStage1Area30_checked, bittt_node_rpmpmmppmStage1Area31_checked, bittt_node_rpmpmmppmStage1Area32_checked, bittt_node_rpmpmmppmStage1Area33_checked, bittt_node_rpmpmmppmStage1Area34_checked, bittt_node_rpmpmmppmStage1Area35_checked, bittt_node_rpmpmmppmStage1Area36_checked, bittt_node_rpmpmmppmStage1Area37_checked, bittt_node_rpmpmmppmStage1Area38_checked, bittt_node_rpmpmmppmStage1Area39_checked, bittt_node_rpmpmmppmStage1Area40_checked, bittt_node_rpmpmmppmStage1Area41_checked, bittt_node_rpmpmmppmStage1Area42_checked, bittt_node_rpmpmmppmStage1Area43_checked, bittt_node_rpmpmmppmStage1Area44_checked, bittt_node_rpmpmmppmStage1Area45_checked]

theorem bittt_node_rpmpmmppmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmppmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmppmStage1.coordinate.factors (24,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Factors_checked : bittt_node_rpmpmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmppmStage1Factors0_checked, bittt_node_rpmpmmppmStage1Factors1_checked, bittt_node_rpmpmmppmStage1Factors2_checked, bittt_node_rpmpmmppmStage1Factors3_checked]

def bittt_node_rpmpmmppmStage1CutData1 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmppmStage1CutBox1 : Box := [((mkRat (243401) 500000), (mkRat (183009) 200000)), ((mkRat (64101) 125000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (100387) 1000000), (mkRat (381249) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (381041) 500000), 1), ((mkRat (771453) 1000000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (220223) 250000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]
theorem bittt_node_rpmpmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1CutData1 = some bittt_node_rpmpmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData2 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmppmStage1CutBox2 : Box := [((mkRat (64101) 125000), (mkRat (183009) 200000)), ((mkRat (64101) 125000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (82661) 250000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (200341) 250000), 1), ((mkRat (771453) 1000000), (mkRat (880847) 1000000)), ((mkRat (60003) 100000), (mkRat (880649) 1000000)), ((mkRat (867403) 1000000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]
theorem bittt_node_rpmpmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox1 bittt_node_rpmpmmppmStage1CutData2 = some bittt_node_rpmpmmppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData3 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmppmStage1CutBox3 : Box := [((mkRat (64101) 125000), (mkRat (903047) 1000000)), ((mkRat (64101) 125000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (309909) 1000000)), ((mkRat (72267) 250000), (mkRat (554343) 1000000)), ((mkRat (220347) 1000000), (mkRat (5187) 10000)), ((mkRat (63821) 250000), (mkRat (277773) 500000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (200341) 250000), 1), ((mkRat (771453) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]
theorem bittt_node_rpmpmmppmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox2 bittt_node_rpmpmmppmStage1CutData3 = some bittt_node_rpmpmmppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData4 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmppmStage1CutBox4 : Box := [((mkRat (64101) 125000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (309909) 1000000)), ((mkRat (72267) 250000), (mkRat (513633) 1000000)), ((mkRat (220347) 1000000), (mkRat (477957) 1000000)), ((mkRat (63821) 250000), (mkRat (481953) 1000000)), ((mkRat (211069) 500000), (mkRat (831079) 1000000)), ((mkRat (200341) 250000), 1), ((mkRat (771453) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (727909) 1000000), (mkRat (108149) 125000)), ((mkRat (42223) 125000), (mkRat (111967) 200000))]
theorem bittt_node_rpmpmmppmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox3 bittt_node_rpmpmmppmStage1CutData4 = some bittt_node_rpmpmmppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData5 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmppmStage1CutBox5 : Box := [((mkRat (64101) 125000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (309909) 1000000)), ((mkRat (72267) 250000), (mkRat (513633) 1000000)), ((mkRat (220347) 1000000), (mkRat (477957) 1000000)), ((mkRat (63821) 250000), (mkRat (481953) 1000000)), ((mkRat (211069) 500000), (mkRat (15397) 20000)), ((mkRat (822823) 1000000), 1), ((mkRat (771453) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (727909) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (271621) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox4 bittt_node_rpmpmmppmStage1CutData5 = some bittt_node_rpmpmmppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData6 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmppmStage1CutBox6 : Box := [((mkRat (64101) 125000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (309909) 1000000)), ((mkRat (77873) 250000), (mkRat (513633) 1000000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (276247) 1000000), (mkRat (481953) 1000000)), ((mkRat (211069) 500000), (mkRat (15397) 20000)), ((mkRat (822823) 1000000), 1), ((mkRat (771453) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (727909) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (271621) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox5 bittt_node_rpmpmmppmStage1CutData6 = some bittt_node_rpmpmmppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData7 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmppmStage1CutBox7 : Box := [((mkRat (51859) 100000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (183009) 200000)), ((mkRat (50817) 500000), (mkRat (12259) 50000)), ((mkRat (50817) 500000), (mkRat (309909) 1000000)), ((mkRat (77873) 250000), (mkRat (513633) 1000000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (276247) 1000000), (mkRat (470651) 1000000)), ((mkRat (225253) 500000), (mkRat (15397) 20000)), ((mkRat (822823) 1000000), 1), ((mkRat (771453) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (728551) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox6 bittt_node_rpmpmmppmStage1CutData7 = some bittt_node_rpmpmmppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData8 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmppmStage1CutBox8 : Box := [((mkRat (51859) 100000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (903047) 1000000)), ((mkRat (12873) 125000), (mkRat (56701) 250000)), ((mkRat (12873) 125000), (mkRat (309909) 1000000)), ((mkRat (77873) 250000), (mkRat (513633) 1000000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (276247) 1000000), (mkRat (470651) 1000000)), ((mkRat (225253) 500000), (mkRat (15397) 20000)), ((mkRat (822823) 1000000), 1), ((mkRat (778737) 1000000), (mkRat (880619) 1000000)), ((mkRat (336187) 500000), (mkRat (880649) 1000000)), ((mkRat (175693) 200000), 1), ((mkRat (728551) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox7 bittt_node_rpmpmmppmStage1CutData8 = some bittt_node_rpmpmmppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData9 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmppmStage1CutBox9 : Box := [((mkRat (51859) 100000), (mkRat (903047) 1000000)), ((mkRat (51859) 100000), (mkRat (903047) 1000000)), ((mkRat (12873) 125000), (mkRat (56701) 250000)), ((mkRat (12873) 125000), (mkRat (38601) 125000)), ((mkRat (77873) 250000), (mkRat (513633) 1000000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (276247) 1000000), (mkRat (470651) 1000000)), ((mkRat (225253) 500000), (mkRat (15397) 20000)), ((mkRat (822823) 1000000), 1), ((mkRat (778737) 1000000), (mkRat (7043) 8000)), ((mkRat (674583) 1000000), (mkRat (880407) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (728551) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox8 bittt_node_rpmpmmppmStage1CutData9 = some bittt_node_rpmpmmppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData10 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmppmStage1CutBox10 : Box := [((mkRat (51859) 100000), (mkRat (448301) 500000)), ((mkRat (139617) 250000), (mkRat (903047) 1000000)), ((mkRat (12873) 125000), (mkRat (56701) 250000)), ((mkRat (12873) 125000), (mkRat (38601) 125000)), ((mkRat (77873) 250000), (mkRat (128159) 250000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (276247) 1000000), (mkRat (470651) 1000000)), ((mkRat (225253) 500000), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (778737) 1000000), (mkRat (7043) 8000)), ((mkRat (674583) 1000000), (mkRat (880407) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (728551) 1000000), (mkRat (54051) 62500)), ((mkRat (339963) 1000000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox9 bittt_node_rpmpmmppmStage1CutData10 = some bittt_node_rpmpmmppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData11 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmppmStage1CutBox11 : Box := [((mkRat (51859) 100000), (mkRat (448301) 500000)), ((mkRat (139617) 250000), (mkRat (439343) 500000)), ((mkRat (12873) 125000), (mkRat (56701) 250000)), ((mkRat (12873) 125000), (mkRat (38601) 125000)), ((mkRat (160613) 500000), (mkRat (128159) 250000)), ((mkRat (114993) 500000), (mkRat (218343) 500000)), ((mkRat (286209) 1000000), (mkRat (470651) 1000000)), ((mkRat (225253) 500000), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (778737) 1000000), (mkRat (7043) 8000)), ((mkRat (674583) 1000000), (mkRat (880407) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (728551) 1000000), (mkRat (432239) 500000)), ((mkRat (68369) 200000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox10 bittt_node_rpmpmmppmStage1CutData11 = some bittt_node_rpmpmmppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData12 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmppmStage1CutBox12 : Box := [((mkRat (51859) 100000), (mkRat (448301) 500000)), ((mkRat (139617) 250000), (mkRat (439343) 500000)), ((mkRat (12873) 125000), (mkRat (56701) 250000)), ((mkRat (12873) 125000), (mkRat (38601) 125000)), ((mkRat (160613) 500000), (mkRat (128159) 250000)), ((mkRat (234603) 1000000), (mkRat (434179) 1000000)), ((mkRat (286209) 1000000), (mkRat (470651) 1000000)), ((mkRat (7061) 15625), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (778737) 1000000), (mkRat (7043) 8000)), ((mkRat (674583) 1000000), (mkRat (880407) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (731349) 1000000), (mkRat (432239) 500000)), ((mkRat (68369) 200000), (mkRat (242959) 500000))]
theorem bittt_node_rpmpmmppmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox11 bittt_node_rpmpmmppmStage1CutData12 = some bittt_node_rpmpmmppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData13 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmppmStage1CutBox13 : Box := [((mkRat (139617) 250000), (mkRat (448301) 500000)), ((mkRat (139617) 250000), (mkRat (439343) 500000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (12873) 125000), (mkRat (38601) 125000)), ((mkRat (160613) 500000), (mkRat (128159) 250000)), ((mkRat (234603) 1000000), (mkRat (434179) 1000000)), ((mkRat (286209) 1000000), (mkRat (234877) 500000)), ((mkRat (7061) 15625), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (778737) 1000000), (mkRat (7043) 8000)), ((mkRat (674583) 1000000), (mkRat (880407) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (731349) 1000000), (mkRat (432239) 500000)), ((mkRat (68369) 200000), (mkRat (60483) 125000))]
theorem bittt_node_rpmpmmppmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox12 bittt_node_rpmpmmppmStage1CutData13 = some bittt_node_rpmpmmppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData14 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmppmStage1CutBox14 : Box := [((mkRat (139617) 250000), (mkRat (448301) 500000)), ((mkRat (139617) 250000), (mkRat (439343) 500000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (160613) 500000), (mkRat (128159) 250000)), ((mkRat (234603) 1000000), (mkRat (434179) 1000000)), ((mkRat (286209) 1000000), (mkRat (234877) 500000)), ((mkRat (7061) 15625), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (156269) 200000), (mkRat (7043) 8000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (111279) 125000), 1), ((mkRat (731349) 1000000), (mkRat (432239) 500000)), ((mkRat (68369) 200000), (mkRat (60483) 125000))]
theorem bittt_node_rpmpmmppmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox13 bittt_node_rpmpmmppmStage1CutData14 = some bittt_node_rpmpmmppmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData15 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmppmStage1CutBox15 : Box := [((mkRat (139617) 250000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (439343) 500000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (160613) 500000), (mkRat (1596) 3125)), ((mkRat (234603) 1000000), (mkRat (434179) 1000000)), ((mkRat (286209) 1000000), (mkRat (234877) 500000)), ((mkRat (7061) 15625), (mkRat (384689) 500000)), ((mkRat (165053) 200000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (731349) 1000000), (mkRat (432239) 500000)), ((mkRat (68369) 200000), (mkRat (60483) 125000))]
theorem bittt_node_rpmpmmppmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox14 bittt_node_rpmpmmppmStage1CutData15 = some bittt_node_rpmpmmppmStage1CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData16 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmppmStage1CutBox16 : Box := [((mkRat (139617) 250000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (160613) 500000), (mkRat (1596) 3125)), ((mkRat (234603) 1000000), (mkRat (434179) 1000000)), ((mkRat (286209) 1000000), (mkRat (234877) 500000)), ((mkRat (7061) 15625), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (731349) 1000000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (60483) 125000))]
theorem bittt_node_rpmpmmppmStage1Cut16_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox15 bittt_node_rpmpmmppmStage1CutData16 = some bittt_node_rpmpmmppmStage1CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData17 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmppmStage1CutBox17 : Box := [((mkRat (139617) 250000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234877) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (731349) 1000000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (60483) 125000))]
theorem bittt_node_rpmpmmppmStage1Cut17_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox16 bittt_node_rpmpmmppmStage1CutData17 = some bittt_node_rpmpmmppmStage1CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmppmStage1CutData18 : List Cut := (bittt_node_rpmpmmppmStage1.coordinate.updates.drop 85).take 4
def bittt_node_rpmpmmppmStage1CutBox18 : Box := [((mkRat (288149) 500000), (mkRat (223663) 250000)), ((mkRat (288149) 500000), (mkRat (874709) 1000000)), ((mkRat (105839) 1000000), (mkRat (225837) 1000000)), ((mkRat (25931) 250000), (mkRat (61301) 200000)), ((mkRat (326437) 1000000), (mkRat (1596) 3125)), ((mkRat (237939) 1000000), (mkRat (17217) 40000)), ((mkRat (72717) 250000), (mkRat (234041) 500000)), ((mkRat (90643) 200000), (mkRat (96127) 125000)), ((mkRat (828319) 1000000), 1), ((mkRat (156269) 200000), (mkRat (880187) 1000000)), ((mkRat (169287) 250000), (mkRat (879929) 1000000)), ((mkRat (89367) 100000), 1), ((mkRat (29419) 40000), (mkRat (863903) 1000000)), ((mkRat (344803) 1000000), (mkRat (481273) 1000000))]
theorem bittt_node_rpmpmmppmStage1Cut18_checked : fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1CutBox17 bittt_node_rpmpmmppmStage1CutData18 = some bittt_node_rpmpmmppmStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rpmpmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1.coordinate.updates = some bittt_node_rpmpmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmppmStage1CutData1 ++ (bittt_node_rpmpmmppmStage1CutData2 ++ (bittt_node_rpmpmmppmStage1CutData3 ++ (bittt_node_rpmpmmppmStage1CutData4 ++ (bittt_node_rpmpmmppmStage1CutData5 ++ (bittt_node_rpmpmmppmStage1CutData6 ++ (bittt_node_rpmpmmppmStage1CutData7 ++ (bittt_node_rpmpmmppmStage1CutData8 ++ (bittt_node_rpmpmmppmStage1CutData9 ++ (bittt_node_rpmpmmppmStage1CutData10 ++ (bittt_node_rpmpmmppmStage1CutData11 ++ (bittt_node_rpmpmmppmStage1CutData12 ++ (bittt_node_rpmpmmppmStage1CutData13 ++ (bittt_node_rpmpmmppmStage1CutData14 ++ (bittt_node_rpmpmmppmStage1CutData15 ++ (bittt_node_rpmpmmppmStage1CutData16 ++ (bittt_node_rpmpmmppmStage1CutData17 ++ (bittt_node_rpmpmmppmStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmppmStage1CutBox18 = bittt_node_rpmpmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1Input updates = some bittt_node_rpmpmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmppmStage1Cut17_checked (bittt_node_rpmpmmppmStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rpmpmmppmStage1Coordinate_checked :
    bittt_node_rpmpmmppmStage1.coordinate.check .bittt bittt_node_rpmpmmppmStage1Input bittt_node_rpmpmmppmStage1Facts6 bittt_node_rpmpmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmppmStage1Factors_checked bittt_node_rpmpmmppmStage1Cuts_checked

theorem bittt_node_rpmpmmppmStage1_checked : bittt_node_rpmpmmppmStage1.check .bittt bittt_node_rpmpmmppmStage1Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmppmStage1Signs_checked bittt_node_rpmpmmppmStage1Area_checked (bittt_node_rpmpmmppmStage1Records_eq ▸ bittt_node_rpmpmmppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
