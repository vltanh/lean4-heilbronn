module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmpppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-12042409837) 113375000000)),
    .box (0, 3, 9) true ((mkRat (737869649) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-2225541903) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨5, 0, 4, 6, 9⟩ ((5, 6, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (209360021) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (139010629) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (38535009) 50000000))),
    (.cap (0, 5, 7) true .box, ((mkRat (30742682217) 50000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (66356153) 113375000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (212449503551) 453500000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [43, 31, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (4351) 6250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [46, 36, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 5) 6), [54, 38, 23], ⟨areaIndex (1, 4, 6), false, ((mkRat (282467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 5, 7⟩), [5, 15, 8, 10, 46], ⟨areaIndex (0, 2, 5), true, ((mkRat (13693) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 15, 10, 14, 46], ⟨areaIndex (0, 4, 5), true, ((mkRat (62203) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 16, 11, 14, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (17823) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 5, 6⟩), [29, 58, 30, 6, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (21469) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [34, 1, 19, 13, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (13021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 9, 33, 5, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [34, 12, 37, 9, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 2, 22, 9, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (189623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [61, 60, 38, 6, 48], ⟨areaIndex (2, 4, 6), true, ((mkRat (13571) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [37, 3, 24, 12, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (13113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [27, 14, 64, 8, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (132471) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 5 6), [38, 1, 23, 9, 21, 10, 54], ⟨areaIndex (0, 3, 6), true, ((mkRat (161303) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [38, 5, 30, 9, 66, 10, 56], ⟨areaIndex (2, 4, 5), true, ((mkRat (75529) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 5 6), [20, 16, 38, 3, 23, 14, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (143097) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 5 6), [20, 16, 38, 3, 23, 14, 57], ⟨areaIndex (0, 5, 7), true, ((mkRat (311483) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 5), [63, 72, 70, 12, 25, 14, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (11839) 62500))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [70, 16, 38, 8, 30, 14, 49], ⟨areaIndex (2, 4, 6), true, ((mkRat (82691) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [73, 16, 38, 12, 35, 14, 49], ⟨areaIndex (3, 4, 6), true, ((mkRat (85593) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [59, 18, 38, 0, 60, 17, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (154271) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 24, 64, 4, 12, 22, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (264183) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [69, 68, 16, 63, 12, 74, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (105971) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [64, 58, 77, 25, 12, 70, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (161701) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [64, 7, 77, 26, 12, 74, 45], ⟨areaIndex (2, 6, 7), true, ((mkRat (43989) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 32, 34, 8, 65, 27, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (300391) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [5, 38, 63, 76, 9, 30, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (105989) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [64, 76, 77, 82, 12, 38, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (27449) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [34, 76, 65, 82, 13, 38, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (25759) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 40, 62, 16, 4, 78, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (767) 5000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [9, 40, 34, 16, 65, 78, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (2993) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [30, 58, 76], ⟨areaIndex (0, 2, 6), true, ((mkRat (71363) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [80, 43, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (113843) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [64, 9, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (147041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [82, 10, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (17663) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [46, 90, 16], ⟨areaIndex (3, 6, 7), false, ((mkRat (37979) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [38, 60, 76], ⟨areaIndex (0, 4, 5), true, ((mkRat (425501) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [76, 16, 83], ⟨areaIndex (0, 5, 7), true, ((mkRat (96129) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 6)), [38, 71, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (329097) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [23, 85, 83], ⟨areaIndex (1, 5, 7), true, ((mkRat (76729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [42, 74, 60, 87, 12, 27, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (259859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [88, 30, 76, 58, 9, 63, 75], ⟨areaIndex (3, 4, 5), true, ((mkRat (784) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 7, false⟩, [88, 30, 76, 58, 12, 27, 96], ⟨areaIndex (3, 5, 7), true, ((mkRat (27913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [45, 97, 92, 10, 45], ⟨areaIndex (0, 4, 5), false, ((mkRat (647471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, false⟩, [45, 97, 92, 10, 47, 65], ⟨areaIndex (0, 5, 8), false, ((mkRat (610999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [45, 97, 92, 10, 41, 51], ⟨areaIndex (1, 4, 5), false, ((mkRat (57457) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [45, 97, 92, 10, 67, 37, 39], ⟨areaIndex (5, 7, 8), true, ((mkRat (102649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [46, 98, 93, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (370189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, false⟩, [46, 98, 93, 10, 5, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (121423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 7, false⟩, [46, 98, 93, 10, 46], ⟨areaIndex (0, 5, 7), false, ((mkRat (254873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 2, 7, true⟩, [46, 98, 93, 10, 43, 27], ⟨areaIndex (2, 5, 7), false, ((mkRat (164459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [46, 98, 93, 10, 45, 64], ⟨areaIndex (3, 4, 5), false, ((mkRat (193261) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 7, true⟩, [46, 98, 93, 10, 46], ⟨areaIndex (3, 5, 7), false, ((mkRat (174267) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 7, false⟩, [46, 98, 93, 10, 16, 91], ⟨areaIndex (5, 6, 7), false, ((mkRat (26153) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [46, 96, 16, 90, 46], ⟨areaIndex (0, 3, 6), false, ((mkRat (473191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [46, 96, 16, 90, 9, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (55029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [46, 96, 16, 90, 13, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (134211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 8, true⟩, [46, 96, 16, 90, 44, 28, 32], ⟨areaIndex (2, 6, 8), false, ((mkRat (102381) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 4, true⟩, [46, 96, 16, 90, 45, 64], ⟨areaIndex (3, 4, 6), false, ((mkRat (335161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 8, true⟩, [46, 96, 16, 90, 47, 37], ⟨areaIndex (3, 6, 8), false, ((mkRat (201433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [46, 96, 16, 90, 65, 34, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (9021) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 7, false⟩, [99, 38, 76, 111, 8, 81, 79], ⟨areaIndex (2, 6, 7), true, ((mkRat (271203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [99, 38, 76, 111, 9, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (6427) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [99, 38, 76, 111, 12, 64, 98], ⟨areaIndex (3, 6, 7), true, ((mkRat (60983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 7, 8, false⟩, [99, 38, 76, 111, 67, 39, 102], ⟨areaIndex (6, 7, 8), true, ((mkRat (101757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 7), 6, 1, 7, true⟩, [105, 83, 16, 76, 3, 95], ⟨areaIndex (1, 6, 7), true, ((mkRat (18273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 8), 6, 1, 4, true⟩, [100, 84, 112, 76, 2, 94, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (7243) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [101, 38, 23, 122, 1, 9, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (365341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [101, 38, 23, 122, 103, 92], ⟨areaIndex (0, 5, 6), true, ((mkRat (40247) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 104, 103], ⟨areaIndex (0, 1, 2), true, ((mkRat (146153) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [30, 104, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (375411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [117, 126, 16], ⟨areaIndex (0, 2, 7), true, ((mkRat (369807) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [110, 82, 10], ⟨areaIndex (0, 5, 6), false, ((mkRat (137101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [119, 123, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (95407) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [46, 123, 16], ⟨areaIndex (3, 6, 7), false, ((mkRat (367709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [46, 119, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (85627) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [38, 111, 124], ⟨areaIndex (0, 4, 5), true, ((mkRat (59263) 125000))⟩⟩,
    ⟨.relation (.fan (0, 5, 7) 6), [124, 16, 83], ⟨areaIndex (0, 5, 7), true, ((mkRat (391233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [117, 18, 121], ⟨areaIndex (1, 2, 7), true, ((mkRat (546933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 16, 123, 89, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (224417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 5, 7⟩), [27, 17, 25, 134, 106], ⟨areaIndex (1, 2, 3), true, ((mkRat (90469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [118, 10, 82, 9, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (252143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [130, 45, 118, 129, 123], ⟨areaIndex (3, 4, 7), false, ((mkRat (35507) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [34, 129, 37, 9, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (4721) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [82, 129, 119, 10, 131], ⟨areaIndex (3, 5, 7), true, ((mkRat (51037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [27, 137, 25, 139, 108], ⟨areaIndex (2, 3, 4), true, ((mkRat (147901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 6, 7⟩), [27, 82, 25, 119, 108], ⟨areaIndex (2, 3, 6), true, ((mkRat (54821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 6, 7⟩), [25, 83, 30, 140, 106], ⟨areaIndex (3, 5, 6), true, ((mkRat (110957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 5⟩), [30, 135, 38, 126, 128], ⟨areaIndex (2, 4, 6), true, ((mkRat (203441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [143, 86, 119, 38, 109], ⟨areaIndex (3, 4, 6), true, ((mkRat (214897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 7, 8⟩), [145, 120, 119, 116, 115], ⟨areaIndex (4, 6, 7), true, ((mkRat (81761) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [37, 89, 39, 129, 138], ⟨areaIndex (0, 7, 8), true, ((mkRat (86543) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 6), [38, 5, 30, 9, 144, 10, 131], ⟨areaIndex (2, 4, 5), true, ((mkRat (246437) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 5), [141, 133, 148, 129, 25, 89, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (38727) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 5 6), [148, 16, 38, 127, 30, 89, 105], ⟨areaIndex (2, 4, 6), true, ((mkRat (14597) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 16, 38, 129, 143, 89, 105], ⟨areaIndex (3, 4, 6), true, ((mkRat (64947) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [149, 16, 38, 129, 143, 89, 114], ⟨areaIndex (0, 5, 7), true, ((mkRat (49389) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [132, 18, 38, 125, 135, 17, 50], ⟨areaIndex (0, 5, 6), true, ((mkRat (203887) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 5 6), [149, 18, 38, 136, 151, 17, 50], ⟨areaIndex (3, 5, 6), true, ((mkRat (119259) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 5), [9, 30, 132, 142, 10, 150, 107], ⟨areaIndex (0, 2, 6), true, ((mkRat (196161) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [139, 155, 89, 142, 129, 150, 45], ⟨areaIndex (2, 6, 7), true, ((mkRat (41489) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 5 7), [10, 156, 152, 142, 129, 30, 108], ⟨areaIndex (0, 2, 6), true, ((mkRat (10413) 25000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 8), [39, 157, 147, 150, 65, 156, 113], ⟨areaIndex (0, 4, 7), true, ((mkRat (69397) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [146, 10, 16, 149, 158, 154, 108], ⟨areaIndex (0, 4, 6), true, ((mkRat (24503) 100000))⟩⟩,
    ⟨.relation (.six 3 7 0 2 4 6), [150, 129, 159, 27, 157, 139, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (20431) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [154, 10, 153], ⟨areaIndex (0, 3, 6), true, ((mkRat (208073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [160, 46, 16], ⟨areaIndex (0, 3, 6), false, ((mkRat (203077) 500000))⟩⟩]⟩, .interval 161 162⟩

def bittt_node_rpmmpmmpppEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (91203) 250000), (mkRat (441077) 500000)), ((mkRat (341981) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmpppEndFacts0 : List SFact := (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))

def bittt_node_rpmmpmmpppEndSignData1 : List SignStep := (bittt_node_rpmmpmmpppEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmpppEndFacts1 : List SFact := bittt_node_rpmmpmmpppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpppEndFacts0
theorem bittt_node_rpmmpmmpppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts0 bittt_node_rpmmpmmpppEndSignData1 = some bittt_node_rpmmpmmpppEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmpppEndSignData2 : List SignStep := (bittt_node_rpmmpmmpppEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmpppEndFacts2 : List SFact := bittt_node_rpmmpmmpppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpppEndFacts1
theorem bittt_node_rpmmpmmpppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts1 bittt_node_rpmmpmmpppEndSignData2 = some bittt_node_rpmmpmmpppEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmpppEndSignData3 : List SignStep := (bittt_node_rpmmpmmpppEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmpppEndFacts3 : List SFact := bittt_node_rpmmpmmpppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpppEndFacts2
theorem bittt_node_rpmmpmmpppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts2 bittt_node_rpmmpmmpppEndSignData3 = some bittt_node_rpmmpmmpppEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmpppEndSignData4 : List SignStep := (bittt_node_rpmmpmmpppEnd.signs.drop 24).take 8
def bittt_node_rpmmpmmpppEndFacts4 : List SFact := bittt_node_rpmmpmmpppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpppEndFacts3
theorem bittt_node_rpmmpmmpppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts3 bittt_node_rpmmpmmpppEndSignData4 = some bittt_node_rpmmpmmpppEndFacts4 := by
  decide +kernel

def bittt_node_rpmmpmmpppEndSignData5 : List SignStep := (bittt_node_rpmmpmmpppEnd.signs.drop 32).take 4
def bittt_node_rpmmpmmpppEndFacts5 : List SFact := bittt_node_rpmmpmmpppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpppEndFacts4
theorem bittt_node_rpmmpmmpppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts4 bittt_node_rpmmpmmpppEndSignData5 = some bittt_node_rpmmpmmpppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts0 bittt_node_rpmmpmmpppEnd.signs = some bittt_node_rpmmpmmpppEndFacts5 := by
  let chunks := bittt_node_rpmmpmmpppEndSignData1 ++ (bittt_node_rpmmpmmpppEndSignData2 ++ (bittt_node_rpmmpmmpppEndSignData3 ++ (bittt_node_rpmmpmmpppEndSignData4 ++ (bittt_node_rpmmpmmpppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmmpmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts0 steps = some bittt_node_rpmmpmmpppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmmpmmpppEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmpppEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmpppEndSigns3_checked (replaySigns_compose bittt_node_rpmmpmmpppEndSigns4_checked (bittt_node_rpmmpmmpppEndSigns5_checked)))))

theorem bittt_node_rpmmpmmpppEndSeeds0_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds1_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds2_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds3_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds4_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds5_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds6_checked :
    (listSlice bittt_node_rpmmpmmpppEnd.area.seeds (48,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndSeeds_checked : bittt_node_rpmmpmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmpppEndSeeds0_checked, bittt_node_rpmmpmmpppEndSeeds1_checked, bittt_node_rpmmpmmpppEndSeeds2_checked, bittt_node_rpmmpmmpppEndSeeds3_checked, bittt_node_rpmmpmmpppEndSeeds4_checked, bittt_node_rpmmpmmpppEndSeeds5_checked, bittt_node_rpmmpmmpppEndSeeds6_checked]

def bittt_node_rpmmpmmpppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (209360021) 500000000))⟩,
    ⟨18, true, ((mkRat (139010629) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨45, false, ((mkRat (38535009) 50000000))⟩,
    ⟨57, false, ((mkRat (30742682217) 50000000000))⟩,
    ⟨124, false, ((mkRat (66356153) 113375000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨145, false, ((mkRat (212449503551) 453500000000))⟩,
    ⟨26, false, ((mkRat (4351) 6250))⟩,
    ⟨36, false, ((mkRat (12801) 20000))⟩,
    ⟨146, false, ((mkRat (282467) 1000000))⟩,
    ⟨25, true, ((mkRat (13693) 125000))⟩,
    ⟨45, true, ((mkRat (62203) 200000))⟩,
    ⟨46, true, ((mkRat (17823) 100000))⟩,
    ⟨245, true, ((mkRat (21469) 200000))⟩,
    ⟨138, true, ((mkRat (13021) 50000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨347, true, ((mkRat (141037) 500000))⟩,
    ⟨48, true, ((mkRat (189623) 1000000))⟩,
    ⟨246, true, ((mkRat (13571) 125000))⟩,
    ⟨78, true, ((mkRat (13113) 100000))⟩,
    ⟨247, true, ((mkRat (132471) 500000))⟩,
    ⟨36, true, ((mkRat (161303) 500000))⟩,
    ⟨245, true, ((mkRat (75529) 500000))⟩,
    ⟨146, true, ((mkRat (143097) 1000000))⟩,
    ⟨57, true, ((mkRat (311483) 1000000))⟩,
    ⟨345, true, ((mkRat (11839) 62500))⟩,
    ⟨246, true, ((mkRat (82691) 500000))⟩,
    ⟨346, true, ((mkRat (85593) 500000))⟩,
    ⟨56, true, ((mkRat (154271) 1000000))⟩,
    ⟨47, true, ((mkRat (264183) 1000000))⟩,
    ⟨367, true, ((mkRat (105971) 500000))⟩,
    ⟨257, true, ((mkRat (161701) 1000000))⟩,
    ⟨267, true, ((mkRat (43989) 200000))⟩,
    ⟨247, true, ((mkRat (300391) 1000000))⟩,
    ⟨356, true, ((mkRat (105989) 1000000))⟩,
    ⟨567, true, ((mkRat (27449) 200000))⟩,
    ⟨568, true, ((mkRat (25759) 200000))⟩,
    ⟨167, true, ((mkRat (767) 5000))⟩,
    ⟨467, true, ((mkRat (2993) 20000))⟩,
    ⟨26, true, ((mkRat (71363) 200000))⟩,
    ⟨26, false, ((mkRat (113843) 200000))⟩,
    ⟨47, true, ((mkRat (147041) 500000))⟩,
    ⟨36, true, ((mkRat (17663) 50000))⟩,
    ⟨367, false, ((mkRat (37979) 100000))⟩,
    ⟨45, true, ((mkRat (425501) 1000000))⟩,
    ⟨57, true, ((mkRat (96129) 250000))⟩,
    ⟨145, true, ((mkRat (329097) 1000000))⟩,
    ⟨157, true, ((mkRat (76729) 200000))⟩,
    ⟨367, true, ((mkRat (259859) 1000000))⟩,
    ⟨345, true, ((mkRat (784) 3125))⟩,
    ⟨357, true, ((mkRat (27913) 125000))⟩,
    ⟨45, false, ((mkRat (647471) 1000000))⟩,
    ⟨58, false, ((mkRat (610999) 1000000))⟩,
    ⟨145, false, ((mkRat (57457) 125000))⟩,
    ⟨578, true, ((mkRat (102649) 1000000))⟩,
    ⟨15, true, ((mkRat (370189) 1000000))⟩,
    ⟨25, true, ((mkRat (121423) 1000000))⟩,
    ⟨57, false, ((mkRat (254873) 500000))⟩,
    ⟨257, false, ((mkRat (164459) 500000))⟩,
    ⟨345, false, ((mkRat (193261) 500000))⟩,
    ⟨357, false, ((mkRat (174267) 500000))⟩,
    ⟨567, false, ((mkRat (26153) 125000))⟩,
    ⟨36, false, ((mkRat (473191) 1000000))⟩,
    ⟨46, true, ((mkRat (55029) 250000))⟩,
    ⟨68, true, ((mkRat (134211) 1000000))⟩,
    ⟨268, false, ((mkRat (102381) 250000))⟩,
    ⟨346, false, ((mkRat (335161) 1000000))⟩,
    ⟨368, false, ((mkRat (201433) 500000))⟩,
    ⟨468, true, ((mkRat (9021) 62500))⟩,
    ⟨267, true, ((mkRat (271203) 1000000))⟩,
    ⟨346, true, ((mkRat (6427) 31250))⟩,
    ⟨367, true, ((mkRat (60983) 200000))⟩,
    ⟨678, true, ((mkRat (101757) 1000000))⟩,
    ⟨167, true, ((mkRat (18273) 100000))⟩,
    ⟨146, true, ((mkRat (7243) 50000))⟩,
    ⟨36, true, ((mkRat (365341) 1000000))⟩,
    ⟨56, true, ((mkRat (40247) 250000))⟩,
    ⟨12, true, ((mkRat (146153) 250000))⟩,
    ⟨26, true, ((mkRat (375411) 1000000))⟩,
    ⟨27, true, ((mkRat (369807) 500000))⟩,
    ⟨56, false, ((mkRat (137101) 500000))⟩,
    ⟨37, true, ((mkRat (95407) 125000))⟩,
    ⟨367, false, ((mkRat (367709) 1000000))⟩,
    ⟨36, false, ((mkRat (85627) 200000))⟩,
    ⟨45, true, ((mkRat (59263) 125000))⟩,
    ⟨57, true, ((mkRat (391233) 1000000))⟩,
    ⟨127, true, ((mkRat (546933) 1000000))⟩,
    ⟨46, true, ((mkRat (224417) 1000000))⟩,
    ⟨123, true, ((mkRat (90469) 500000))⟩,
    ⟨345, true, ((mkRat (252143) 1000000))⟩,
    ⟨347, false, ((mkRat (35507) 62500))⟩,
    ⟨347, true, ((mkRat (4721) 15625))⟩,
    ⟨357, true, ((mkRat (51037) 200000))⟩,
    ⟨234, true, ((mkRat (147901) 1000000))⟩,
    ⟨236, true, ((mkRat (54821) 500000))⟩,
    ⟨356, true, ((mkRat (110957) 1000000))⟩,
    ⟨246, true, ((mkRat (203441) 1000000))⟩,
    ⟨346, true, ((mkRat (214897) 1000000))⟩,
    ⟨467, true, ((mkRat (81761) 500000))⟩,
    ⟨78, true, ((mkRat (86543) 500000))⟩,
    ⟨245, true, ((mkRat (246437) 1000000))⟩,
    ⟨345, true, ((mkRat (38727) 125000))⟩,
    ⟨246, true, ((mkRat (14597) 62500))⟩,
    ⟨346, true, ((mkRat (64947) 250000))⟩,
    ⟨57, true, ((mkRat (49389) 125000))⟩,
    ⟨56, true, ((mkRat (203887) 1000000))⟩,
    ⟨356, true, ((mkRat (119259) 1000000))⟩,
    ⟨26, true, ((mkRat (196161) 500000))⟩,
    ⟨267, true, ((mkRat (41489) 125000))⟩,
    ⟨26, true, ((mkRat (10413) 25000))⟩,
    ⟨47, true, ((mkRat (69397) 200000))⟩,
    ⟨46, true, ((mkRat (24503) 100000))⟩,
    ⟨367, true, ((mkRat (20431) 62500))⟩,
    ⟨36, true, ((mkRat (208073) 500000))⟩,
    ⟨36, false, ((mkRat (203077) 500000))⟩]
theorem bittt_node_rpmmpmmpppEndRecords_eq : bittt_node_rpmmpmmpppEndRecords = bittt_node_rpmmpmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmpppEndArea0_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea1_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea2_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea3_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea4_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea5_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea6_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea7_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea8_checked :
    bittt_node_rpmmpmmpppEnd.area.checkSlice .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 bittt_node_rpmmpmmpppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpppEndArea_checked :
    bittt_node_rpmmpmmpppEnd.area.check .bittt bittt_node_rpmmpmmpppEndInput bittt_node_rpmmpmmpppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12)] bittt_node_rpmmpmmpppEndRecords_eq (by decide +kernel) bittt_node_rpmmpmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmpppEndArea0_checked, bittt_node_rpmmpmmpppEndArea1_checked, bittt_node_rpmmpmmpppEndArea2_checked, bittt_node_rpmmpmmpppEndArea3_checked, bittt_node_rpmmpmmpppEndArea4_checked, bittt_node_rpmmpmmpppEndArea5_checked, bittt_node_rpmmpmmpppEndArea6_checked, bittt_node_rpmmpmmpppEndArea7_checked, bittt_node_rpmmpmmpppEndArea8_checked]

theorem bittt_node_rpmmpmmpppEnd_checked : bittt_node_rpmmpmmpppEnd.check .bittt bittt_node_rpmmpmmpppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmmpmmpppEndSigns_checked bittt_node_rpmmpmmpppEndArea_checked
  rw [← bittt_node_rpmmpmmpppEndRecords_eq]
  decide +kernel

def bittt_node_rpmmpmmppp : Branch :=
  .area bittt_node_rpmmpmmpppEnd

theorem bittt_node_rpmmpmmppp_checked : bittt_node_rpmmpmmppp.check .bittt [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (341293) 1000000), (mkRat (782301) 1000000)), ((mkRat (6237) 50000), (mkRat (565707) 1000000)), ((mkRat (127763) 1000000), (mkRat (166231) 250000)), ((mkRat (373797) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (91203) 250000), (mkRat (441077) 500000)), ((mkRat (341981) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true := by
  change bittt_node_rpmmpmmpppEnd.check .bittt bittt_node_rpmmpmmpppEndInput (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
