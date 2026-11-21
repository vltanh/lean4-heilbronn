module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmpmmppm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (737869649) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2225541903) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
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
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38535009) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 19, 1, 26], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [29, 7, 17, 4, 24], ⟨areaIndex (3, 4, 5), true, ((mkRat (56513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [17, 8, 21, 2, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (47483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 8, 21, 4, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (57383) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [10, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [7, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 24, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (406017) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 34], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [24, 33, 36, 3, 6, 16, 20], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [35, 18, 34, 3, 4, 29, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (199439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 38, 36, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 38, 36, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (21841) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [40, 21, 34, 8, 2, 33], ⟨areaIndex (2, 4, 6), true, ((mkRat (54811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [40, 21, 34, 8, 4, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (138053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [40, 21, 34, 8, 6, 20, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (120963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 41, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (398689) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [37, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [41, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (147811) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [46, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131379) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [36, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [44, 18, 48, 39, 4, 29, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (210307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [44, 18, 48, 39, 45, 16, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (120851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 50, 49, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 50, 49, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (172011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [53, 21, 48, 8, 2, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (55781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [53, 21, 48, 8, 4, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [53, 21, 48, 8, 45, 20, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (125169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 54, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (397719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [51, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (306851) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [54, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (148781) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [59, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131559) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [49, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 61], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [57, 18, 61, 52, 4, 29, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (210963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 18, 61, 52, 58, 16, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (121881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 63, 62, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 63, 62, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (171847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [66, 21, 61, 8, 2, 60], ⟨areaIndex (2, 4, 6), true, ((mkRat (111693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [66, 21, 61, 8, 4, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (70963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [66, 21, 61, 8, 58, 20, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (1573) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 67, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [64, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (307881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [67, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (297693) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [72, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [62, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [70, 18, 74, 65, 4, 29, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (105503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [70, 18, 74, 65, 71, 16, 69], ⟨areaIndex (3, 5, 9), true, ((mkRat (122091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 76, 75, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 76, 75, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (137469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [79, 21, 74, 8, 2, 73], ⟨areaIndex (2, 4, 6), true, ((mkRat (55851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [79, 21, 74, 8, 4, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (141941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [79, 21, 74, 8, 71, 20, 77], ⟨areaIndex (3, 6, 9), true, ((mkRat (12601) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 80, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (397649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [77, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [80, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (148851) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [85, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (32893) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [75, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [83, 18, 87, 78, 4, 29, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (211009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [83, 18, 87, 78, 84, 16, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (61069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 89, 88, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 89, 88, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (343671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [92, 21, 87, 8, 2, 86], ⟨areaIndex (2, 4, 6), true, ((mkRat (111703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 87, 8, 84, 20, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (25209) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 93, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (154069) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [88, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 97, 91, 96, 16, 94], ⟨areaIndex (3, 5, 9), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 89, 98, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 97, 8, 96, 20, 99], ⟨areaIndex (3, 6, 9), true, ((mkRat (31513) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [99, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308147) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [98, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 103, 100, 102, 16, 101], ⟨areaIndex (3, 5, 9), true, ((mkRat (122149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 103, 8, 102, 20, 104], ⟨areaIndex (3, 6, 9), true, ((mkRat (63027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [104, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 103, 100, 106, 16, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (2443) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (6163) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 22 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 108 (0, 3, 9) true, [((mkRat (-6163) 20000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩],
    [⟨0, 4, false, ((mkRat (39113) 50000))⟩,
    ⟨1, 13, false, ((mkRat (55131) 62500))⟩,
    ⟨2, 13, true, ((mkRat (342077) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (182433) 500000))⟩,
    ⟨1, 13, false, ((mkRat (441021) 500000))⟩,
    ⟨3, 12, true, ((mkRat (91227) 250000))⟩,
    ⟨1, 13, false, ((mkRat (441) 500))⟩,
    ⟨3, 12, true, ((mkRat (364941) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (364941) 1000000), (mkRat (441077) 500000)), ((mkRat (342077) 1000000), (mkRat (441) 500))]⟩⟩

def bittt_node_rpmmpmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (732427649) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-1815003) 181400000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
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
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38532959) 50000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000)))], #[⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 19, 1, 26], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [29, 7, 17, 4, 24], ⟨areaIndex (3, 4, 5), true, ((mkRat (56513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [17, 8, 21, 2, 27], ⟨areaIndex (2, 4, 6), true, ((mkRat (94971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [30, 8, 21, 4, 27], ⟨areaIndex (3, 4, 6), true, ((mkRat (28693) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [10, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [7, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (135641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [31, 24, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (812029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 34], ⟨areaIndex (0, 4, 5), true, ((mkRat (321641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [24, 33, 36, 3, 6, 16, 20], ⟨areaIndex (3, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [35, 18, 34, 3, 4, 29, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (49861) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 38, 36, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (47639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 38, 36, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (698907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [40, 21, 34, 8, 2, 33], ⟨areaIndex (2, 4, 6), true, ((mkRat (109623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [40, 21, 34, 8, 4, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (27611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [40, 21, 34, 8, 6, 20, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (120963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 41, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (797377) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [37, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [41, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (295623) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [46, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131379) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [36, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (10263) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [44, 18, 48, 39, 4, 29, 42], ⟨areaIndex (3, 4, 5), true, ((mkRat (210307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [44, 18, 48, 39, 45, 16, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (120851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 50, 49, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (47957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 50, 49, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (172011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [53, 21, 48, 8, 2, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (55781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [53, 21, 48, 8, 4, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [53, 21, 48, 8, 45, 20, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (125169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 54, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (397719) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [51, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (306851) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [54, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (148781) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [59, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131559) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [49, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (143493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 61], ⟨areaIndex (0, 4, 5), true, ((mkRat (329493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [57, 18, 61, 52, 4, 29, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (210963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [57, 18, 61, 52, 58, 16, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (121881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 63, 62, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (19203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 63, 62, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (171847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [66, 21, 61, 8, 2, 60], ⟨areaIndex (2, 4, 6), true, ((mkRat (111693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [66, 21, 61, 8, 4, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (70963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [66, 21, 61, 8, 58, 20, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (1573) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 67, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [64, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (307881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [67, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (297693) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [72, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [62, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8979) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 74], ⟨areaIndex (0, 4, 5), true, ((mkRat (5151) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [70, 18, 74, 65, 4, 29, 68], ⟨areaIndex (3, 4, 5), true, ((mkRat (105503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [70, 18, 74, 65, 71, 16, 69], ⟨areaIndex (3, 5, 9), true, ((mkRat (122091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 76, 75, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (96031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 76, 75, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (137469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [79, 21, 74, 8, 2, 73], ⟨areaIndex (2, 4, 6), true, ((mkRat (55851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [79, 21, 74, 8, 4, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (141941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [79, 21, 74, 8, 71, 20, 77], ⟨areaIndex (3, 6, 9), true, ((mkRat (12601) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 80, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (397649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [77, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [80, 12, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (148851) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [85, 5, 13, 1, 11, 4, 23], ⟨areaIndex (2, 4, 5), true, ((mkRat (32893) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [75, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (143691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 87], ⟨areaIndex (0, 4, 5), true, ((mkRat (329691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [83, 18, 87, 78, 4, 29, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (211009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [83, 18, 87, 78, 84, 16, 82], ⟨areaIndex (3, 5, 9), true, ((mkRat (61069) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 89, 88, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (96033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [25, 89, 88, 5, 25], ⟨areaIndex (0, 4, 5), false, ((mkRat (343671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [92, 21, 87, 8, 2, 86], ⟨areaIndex (2, 4, 6), true, ((mkRat (111703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 87, 8, 84, 20, 90], ⟨areaIndex (3, 6, 9), true, ((mkRat (25209) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [24, 93, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (795297) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [90, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (154069) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [88, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (28739) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [21, 8, 97], ⟨areaIndex (0, 4, 5), true, ((mkRat (65939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 97, 91, 96, 16, 94], ⟨areaIndex (3, 5, 9), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [25, 89, 98, 5, 1, 2], ⟨areaIndex (0, 2, 5), true, ((mkRat (48017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 97, 8, 96, 20, 99], ⟨areaIndex (3, 6, 9), true, ((mkRat (31513) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [99, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308147) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [98, 12, 21, 0, 8, 11, 28], ⟨areaIndex (0, 5, 6), true, ((mkRat (8981) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 103, 100, 102, 16, 101], ⟨areaIndex (3, 5, 9), true, ((mkRat (122149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 9, false⟩, [92, 21, 103, 8, 102, 20, 104], ⟨areaIndex (3, 6, 9), true, ((mkRat (63027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [104, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (308149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [95, 18, 103, 100, 106, 16, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (2443) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 5, 9], ⟨areaIndex (0, 3, 9), true, ((mkRat (6163) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 22 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 108 (0, 3, 9) true, [((mkRat (-6163) 20000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩],
    [⟨0, 13, false, ((mkRat (440983) 500000))⟩,
    ⟨1, 13, true, ((mkRat (342089) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (45621) 125000))⟩,
    ⟨0, 13, false, ((mkRat (881939) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (36499) 100000))⟩,
    ⟨0, 13, false, ((mkRat (881917) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (365007) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]⟩⟩

def bittt_node_rpmmpmmppmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (91203) 250000), (mkRat (441077) 500000)), ((mkRat (341981) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmppmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmmppmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmppmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmppmStage0Facts1 : List SFact := bittt_node_rpmmpmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage0Facts0
theorem bittt_node_rpmmpmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts0 bittt_node_rpmmpmmppmStage0SignData1 = some bittt_node_rpmmpmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmppmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmppmStage0Facts2 : List SFact := bittt_node_rpmmpmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage0Facts1
theorem bittt_node_rpmmpmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts1 bittt_node_rpmmpmmppmStage0SignData2 = some bittt_node_rpmmpmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmppmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmppmStage0Facts3 : List SFact := bittt_node_rpmmpmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage0Facts2
theorem bittt_node_rpmmpmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts2 bittt_node_rpmmpmmppmStage0SignData3 = some bittt_node_rpmmpmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmppmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmppmStage0Facts4 : List SFact := bittt_node_rpmmpmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage0Facts3
theorem bittt_node_rpmmpmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts3 bittt_node_rpmmpmmppmStage0SignData4 = some bittt_node_rpmmpmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmppmStage0.signs.drop 32).take 1
def bittt_node_rpmmpmmppmStage0Facts5 : List SFact := bittt_node_rpmmpmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage0Facts4
theorem bittt_node_rpmmpmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts4 bittt_node_rpmmpmmppmStage0SignData5 = some bittt_node_rpmmpmmppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts0 bittt_node_rpmmpmmppmStage0.signs = some bittt_node_rpmmpmmppmStage0Facts5 := by
  let chunks := bittt_node_rpmmpmmppmStage0SignData1 ++ (bittt_node_rpmmpmmppmStage0SignData2 ++ (bittt_node_rpmmpmmppmStage0SignData3 ++ (bittt_node_rpmmpmmppmStage0SignData4 ++ (bittt_node_rpmmpmmppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts0 steps = some bittt_node_rpmmpmmppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmStage0Signs4_checked (bittt_node_rpmmpmmppmStage0Signs5_checked)))))

theorem bittt_node_rpmmpmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmStage0.area.seeds (24,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Seeds_checked : bittt_node_rpmmpmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage0Seeds0_checked, bittt_node_rpmmpmmppmStage0Seeds1_checked, bittt_node_rpmmpmmppmStage0Seeds2_checked, bittt_node_rpmmpmmppmStage0Seeds3_checked]

def bittt_node_rpmmpmmppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (38535009) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (56513) 500000))⟩,
    ⟨246, true, ((mkRat (47483) 500000))⟩,
    ⟨346, true, ((mkRat (57383) 500000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨26, false, ((mkRat (406017) 500000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (199439) 1000000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (21841) 31250))⟩,
    ⟨246, true, ((mkRat (54811) 500000))⟩,
    ⟨346, true, ((mkRat (138053) 1000000))⟩,
    ⟨369, true, ((mkRat (120963) 1000000))⟩,
    ⟨26, false, ((mkRat (398689) 500000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (147811) 500000))⟩,
    ⟨245, true, ((mkRat (131379) 1000000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨345, true, ((mkRat (210307) 1000000))⟩,
    ⟨359, true, ((mkRat (120851) 1000000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (172011) 250000))⟩,
    ⟨246, true, ((mkRat (55781) 500000))⟩,
    ⟨346, true, ((mkRat (70851) 500000))⟩,
    ⟨369, true, ((mkRat (125169) 1000000))⟩,
    ⟨26, false, ((mkRat (397719) 500000))⟩,
    ⟨39, true, ((mkRat (306851) 1000000))⟩,
    ⟨124, true, ((mkRat (148781) 500000))⟩,
    ⟨245, true, ((mkRat (131559) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨345, true, ((mkRat (210963) 1000000))⟩,
    ⟨359, true, ((mkRat (121881) 1000000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (171847) 250000))⟩,
    ⟨246, true, ((mkRat (111693) 1000000))⟩,
    ⟨346, true, ((mkRat (70963) 500000))⟩,
    ⟨369, true, ((mkRat (1573) 12500))⟩,
    ⟨26, false, ((mkRat (795307) 1000000))⟩,
    ⟨39, true, ((mkRat (307881) 1000000))⟩,
    ⟨124, true, ((mkRat (297693) 1000000))⟩,
    ⟨245, true, ((mkRat (131571) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨345, true, ((mkRat (105503) 500000))⟩,
    ⟨359, true, ((mkRat (122091) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (137469) 200000))⟩,
    ⟨246, true, ((mkRat (55851) 500000))⟩,
    ⟨346, true, ((mkRat (141941) 1000000))⟩,
    ⟨369, true, ((mkRat (12601) 100000))⟩,
    ⟨26, false, ((mkRat (397649) 500000))⟩,
    ⟨39, true, ((mkRat (308091) 1000000))⟩,
    ⟨124, true, ((mkRat (148851) 500000))⟩,
    ⟨245, true, ((mkRat (32893) 250000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨345, true, ((mkRat (211009) 1000000))⟩,
    ⟨359, true, ((mkRat (61069) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (343671) 500000))⟩,
    ⟨246, true, ((mkRat (111703) 1000000))⟩,
    ⟨369, true, ((mkRat (25209) 200000))⟩,
    ⟨26, false, ((mkRat (795297) 1000000))⟩,
    ⟨39, true, ((mkRat (154069) 500000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨359, true, ((mkRat (122147) 1000000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨369, true, ((mkRat (31513) 250000))⟩,
    ⟨39, true, ((mkRat (308147) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨359, true, ((mkRat (122149) 1000000))⟩,
    ⟨369, true, ((mkRat (63027) 500000))⟩,
    ⟨39, true, ((mkRat (308149) 1000000))⟩,
    ⟨359, true, ((mkRat (2443) 20000))⟩,
    ⟨39, true, ((mkRat (6163) 20000))⟩]
theorem bittt_node_rpmmpmmppmStage0Records_eq : bittt_node_rpmmpmmppmStage0Records = bittt_node_rpmmpmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmStage0Area0_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area1_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area2_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area3_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area4_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area5_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area6_checked :
    bittt_node_rpmmpmmppmStage0.area.checkSlice .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records (72,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Area_checked :
    bittt_node_rpmmpmmppmStage0.area.check .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 8)] bittt_node_rpmmpmmppmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage0Area0_checked, bittt_node_rpmmpmmppmStage0Area1_checked, bittt_node_rpmmpmmppmStage0Area2_checked, bittt_node_rpmmpmmppmStage0Area3_checked, bittt_node_rpmmpmmppmStage0Area4_checked, bittt_node_rpmmpmmppmStage0Area5_checked, bittt_node_rpmmpmmppmStage0Area6_checked]

theorem bittt_node_rpmmpmmppmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmStage0.coordinate.factors (0,4)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Factors_checked : bittt_node_rpmmpmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage0Factors0_checked]

def bittt_node_rpmmpmmppmStage0CutData1 : List Cut := (bittt_node_rpmmpmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (182433) 500000), (mkRat (441077) 500000)), ((mkRat (342077) 1000000), (mkRat (441021) 500000))]
theorem bittt_node_rpmmpmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0CutData1 = some bittt_node_rpmmpmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage0CutData2 : List Cut := (bittt_node_rpmmpmmppmStage0.coordinate.updates.drop 5).take 3
def bittt_node_rpmmpmmppmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (364941) 1000000), (mkRat (441077) 500000)), ((mkRat (342077) 1000000), (mkRat (441) 500))]
theorem bittt_node_rpmmpmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage0CutBox1 bittt_node_rpmmpmmppmStage0CutData2 = some bittt_node_rpmmpmmppmStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0.coordinate.updates = some bittt_node_rpmmpmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmStage0CutData1 ++ (bittt_node_rpmmpmmppmStage0CutData2)
  have hUpdates : chunks = bittt_node_rpmmpmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmStage0CutBox2 = bittt_node_rpmmpmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage0Input updates = some bittt_node_rpmmpmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmStage0Cut1_checked (bittt_node_rpmmpmmppmStage0Cut2_checked)))

theorem bittt_node_rpmmpmmppmStage0Coordinate_checked :
    bittt_node_rpmmpmmppmStage0.coordinate.check .bittt bittt_node_rpmmpmmppmStage0Input bittt_node_rpmmpmmppmStage0Facts5 bittt_node_rpmmpmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmStage0Factors_checked bittt_node_rpmmpmmppmStage0Cuts_checked

theorem bittt_node_rpmmpmmppmStage0_checked : bittt_node_rpmmpmmppmStage0.check .bittt bittt_node_rpmmpmmppmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmStage0Signs_checked bittt_node_rpmmpmmppmStage0Area_checked (bittt_node_rpmmpmmppmStage0Records_eq ▸ bittt_node_rpmmpmmppmStage0Coordinate_checked)

def bittt_node_rpmmpmmppmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (364941) 1000000), (mkRat (441077) 500000)), ((mkRat (342077) 1000000), (mkRat (441) 500))]

def bittt_node_rpmmpmmppmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmmppmStage1SignData1 : List SignStep := (bittt_node_rpmmpmmppmStage1.signs.drop 0).take 8
def bittt_node_rpmmpmmppmStage1Facts1 : List SFact := bittt_node_rpmmpmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage1Facts0
theorem bittt_node_rpmmpmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts0 bittt_node_rpmmpmmppmStage1SignData1 = some bittt_node_rpmmpmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage1SignData2 : List SignStep := (bittt_node_rpmmpmmppmStage1.signs.drop 8).take 8
def bittt_node_rpmmpmmppmStage1Facts2 : List SFact := bittt_node_rpmmpmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage1Facts1
theorem bittt_node_rpmmpmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts1 bittt_node_rpmmpmmppmStage1SignData2 = some bittt_node_rpmmpmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage1SignData3 : List SignStep := (bittt_node_rpmmpmmppmStage1.signs.drop 16).take 8
def bittt_node_rpmmpmmppmStage1Facts3 : List SFact := bittt_node_rpmmpmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage1Facts2
theorem bittt_node_rpmmpmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts2 bittt_node_rpmmpmmppmStage1SignData3 = some bittt_node_rpmmpmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage1SignData4 : List SignStep := (bittt_node_rpmmpmmppmStage1.signs.drop 24).take 8
def bittt_node_rpmmpmmppmStage1Facts4 : List SFact := bittt_node_rpmmpmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage1Facts3
theorem bittt_node_rpmmpmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts3 bittt_node_rpmmpmmppmStage1SignData4 = some bittt_node_rpmmpmmppmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage1SignData5 : List SignStep := (bittt_node_rpmmpmmppmStage1.signs.drop 32).take 1
def bittt_node_rpmmpmmppmStage1Facts5 : List SFact := bittt_node_rpmmpmmppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmppmStage1Facts4
theorem bittt_node_rpmmpmmppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts4 bittt_node_rpmmpmmppmStage1SignData5 = some bittt_node_rpmmpmmppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts0 bittt_node_rpmmpmmppmStage1.signs = some bittt_node_rpmmpmmppmStage1Facts5 := by
  let chunks := bittt_node_rpmmpmmppmStage1SignData1 ++ (bittt_node_rpmmpmmppmStage1SignData2 ++ (bittt_node_rpmmpmmppmStage1SignData3 ++ (bittt_node_rpmmpmmppmStage1SignData4 ++ (bittt_node_rpmmpmmppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts0 steps = some bittt_node_rpmmpmmppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rpmmpmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rpmmpmmppmStage1Signs3_checked (replaySigns_compose bittt_node_rpmmpmmppmStage1Signs4_checked (bittt_node_rpmmpmmppmStage1Signs5_checked)))))

theorem bittt_node_rpmmpmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rpmmpmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rpmmpmmppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Seeds2_checked :
    (listSlice bittt_node_rpmmpmmppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Seeds3_checked :
    (listSlice bittt_node_rpmmpmmppmStage1.area.seeds (24,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Seeds_checked : bittt_node_rpmmpmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage1Seeds0_checked, bittt_node_rpmmpmmppmStage1Seeds1_checked, bittt_node_rpmmpmmppmStage1Seeds2_checked, bittt_node_rpmmpmmppmStage1Seeds3_checked]

def bittt_node_rpmmpmmppmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨245, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (38532959) 50000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨345, true, ((mkRat (56513) 500000))⟩,
    ⟨246, true, ((mkRat (94971) 1000000))⟩,
    ⟨346, true, ((mkRat (28693) 250000))⟩,
    ⟨245, true, ((mkRat (129833) 1000000))⟩,
    ⟨56, true, ((mkRat (135641) 1000000))⟩,
    ⟨26, false, ((mkRat (812029) 1000000))⟩,
    ⟨45, true, ((mkRat (321641) 1000000))⟩,
    ⟨359, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (49861) 250000))⟩,
    ⟨25, true, ((mkRat (47639) 500000))⟩,
    ⟨45, false, ((mkRat (698907) 1000000))⟩,
    ⟨246, true, ((mkRat (109623) 1000000))⟩,
    ⟨346, true, ((mkRat (27611) 200000))⟩,
    ⟨369, true, ((mkRat (120963) 1000000))⟩,
    ⟨26, false, ((mkRat (797377) 1000000))⟩,
    ⟨39, true, ((mkRat (75787) 250000))⟩,
    ⟨124, true, ((mkRat (295623) 1000000))⟩,
    ⟨245, true, ((mkRat (131379) 1000000))⟩,
    ⟨56, true, ((mkRat (8901) 62500))⟩,
    ⟨45, true, ((mkRat (10263) 31250))⟩,
    ⟨345, true, ((mkRat (210307) 1000000))⟩,
    ⟨359, true, ((mkRat (120851) 1000000))⟩,
    ⟨25, true, ((mkRat (47957) 500000))⟩,
    ⟨45, false, ((mkRat (172011) 250000))⟩,
    ⟨246, true, ((mkRat (55781) 500000))⟩,
    ⟨346, true, ((mkRat (70851) 500000))⟩,
    ⟨369, true, ((mkRat (125169) 1000000))⟩,
    ⟨26, false, ((mkRat (397719) 500000))⟩,
    ⟨39, true, ((mkRat (306851) 1000000))⟩,
    ⟨124, true, ((mkRat (148781) 500000))⟩,
    ⟨245, true, ((mkRat (131559) 1000000))⟩,
    ⟨56, true, ((mkRat (143493) 1000000))⟩,
    ⟨45, true, ((mkRat (329493) 1000000))⟩,
    ⟨345, true, ((mkRat (210963) 1000000))⟩,
    ⟨359, true, ((mkRat (121881) 1000000))⟩,
    ⟨25, true, ((mkRat (19203) 200000))⟩,
    ⟨45, false, ((mkRat (171847) 250000))⟩,
    ⟨246, true, ((mkRat (111693) 1000000))⟩,
    ⟨346, true, ((mkRat (70963) 500000))⟩,
    ⟨369, true, ((mkRat (1573) 12500))⟩,
    ⟨26, false, ((mkRat (795307) 1000000))⟩,
    ⟨39, true, ((mkRat (307881) 1000000))⟩,
    ⟨124, true, ((mkRat (297693) 1000000))⟩,
    ⟨245, true, ((mkRat (131571) 1000000))⟩,
    ⟨56, true, ((mkRat (8979) 62500))⟩,
    ⟨45, true, ((mkRat (5151) 15625))⟩,
    ⟨345, true, ((mkRat (105503) 500000))⟩,
    ⟨359, true, ((mkRat (122091) 1000000))⟩,
    ⟨25, true, ((mkRat (96031) 1000000))⟩,
    ⟨45, false, ((mkRat (137469) 200000))⟩,
    ⟨246, true, ((mkRat (55851) 500000))⟩,
    ⟨346, true, ((mkRat (141941) 1000000))⟩,
    ⟨369, true, ((mkRat (12601) 100000))⟩,
    ⟨26, false, ((mkRat (397649) 500000))⟩,
    ⟨39, true, ((mkRat (308091) 1000000))⟩,
    ⟨124, true, ((mkRat (148851) 500000))⟩,
    ⟨245, true, ((mkRat (32893) 250000))⟩,
    ⟨56, true, ((mkRat (143691) 1000000))⟩,
    ⟨45, true, ((mkRat (329691) 1000000))⟩,
    ⟨345, true, ((mkRat (211009) 1000000))⟩,
    ⟨359, true, ((mkRat (61069) 500000))⟩,
    ⟨25, true, ((mkRat (96033) 1000000))⟩,
    ⟨45, false, ((mkRat (343671) 500000))⟩,
    ⟨246, true, ((mkRat (111703) 1000000))⟩,
    ⟨369, true, ((mkRat (25209) 200000))⟩,
    ⟨26, false, ((mkRat (795297) 1000000))⟩,
    ⟨39, true, ((mkRat (154069) 500000))⟩,
    ⟨56, true, ((mkRat (28739) 200000))⟩,
    ⟨45, true, ((mkRat (65939) 200000))⟩,
    ⟨359, true, ((mkRat (122147) 1000000))⟩,
    ⟨25, true, ((mkRat (48017) 500000))⟩,
    ⟨369, true, ((mkRat (31513) 250000))⟩,
    ⟨39, true, ((mkRat (308147) 1000000))⟩,
    ⟨56, true, ((mkRat (8981) 62500))⟩,
    ⟨359, true, ((mkRat (122149) 1000000))⟩,
    ⟨369, true, ((mkRat (63027) 500000))⟩,
    ⟨39, true, ((mkRat (308149) 1000000))⟩,
    ⟨359, true, ((mkRat (2443) 20000))⟩,
    ⟨39, true, ((mkRat (6163) 20000))⟩]
theorem bittt_node_rpmmpmmppmStage1Records_eq : bittt_node_rpmmpmmppmStage1Records = bittt_node_rpmmpmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmppmStage1Area0_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area1_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area2_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area3_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area4_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area5_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area6_checked :
    bittt_node_rpmmpmmppmStage1.area.checkSlice .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records (72,8) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Area_checked :
    bittt_node_rpmmpmmppmStage1.area.check .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 8)] bittt_node_rpmmpmmppmStage1Records_eq (by decide +kernel) bittt_node_rpmmpmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage1Area0_checked, bittt_node_rpmmpmmppmStage1Area1_checked, bittt_node_rpmmpmmppmStage1Area2_checked, bittt_node_rpmmpmmppmStage1Area3_checked, bittt_node_rpmmpmmppmStage1Area4_checked, bittt_node_rpmmpmmppmStage1Area5_checked, bittt_node_rpmmpmmppmStage1Area6_checked]

theorem bittt_node_rpmmpmmppmStage1Factors0_checked :
    (listSlice bittt_node_rpmmpmmppmStage1.coordinate.factors (0,3)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Factors_checked : bittt_node_rpmmpmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmppmStage1Factors0_checked]

def bittt_node_rpmmpmmppmStage1CutData1 : List Cut := (bittt_node_rpmmpmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmppmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (36499) 100000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881939) 1000000))]
theorem bittt_node_rpmmpmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rpmmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1CutData1 = some bittt_node_rpmmpmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmppmStage1CutData2 : List Cut := (bittt_node_rpmmpmmppmStage1.coordinate.updates.drop 5).take 2
def bittt_node_rpmmpmmppmStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (39113) 50000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (365007) 1000000), (mkRat (441077) 500000)), ((mkRat (342089) 1000000), (mkRat (881917) 1000000))]
theorem bittt_node_rpmmpmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rpmmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage1CutBox1 bittt_node_rpmmpmmppmStage1CutData2 = some bittt_node_rpmmpmmppmStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rpmmpmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1.coordinate.updates = some bittt_node_rpmmpmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rpmmpmmppmStage1CutData1 ++ (bittt_node_rpmmpmmppmStage1CutData2)
  have hUpdates : chunks = bittt_node_rpmmpmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmppmStage1CutBox2 = bittt_node_rpmmpmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage1Input updates = some bittt_node_rpmmpmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmppmStage1Cut1_checked (bittt_node_rpmmpmmppmStage1Cut2_checked)))

theorem bittt_node_rpmmpmmppmStage1Coordinate_checked :
    bittt_node_rpmmpmmppmStage1.coordinate.check .bittt bittt_node_rpmmpmmppmStage1Input bittt_node_rpmmpmmppmStage1Facts5 bittt_node_rpmmpmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmppmStage1Factors_checked bittt_node_rpmmpmmppmStage1Cuts_checked

theorem bittt_node_rpmmpmmppmStage1_checked : bittt_node_rpmmpmmppmStage1.check .bittt bittt_node_rpmmpmmppmStage1Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmppmStage1Signs_checked bittt_node_rpmmpmmppmStage1Area_checked (bittt_node_rpmmpmmppmStage1Records_eq ▸ bittt_node_rpmmpmmppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
