module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (1282439221) 45350000000)),
    .box (0, 3, 6) true ((mkRat (-20411628357) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-28595508309) 226750000000)),
    .box (3, 5, 8) false ((mkRat (3944581517983) 181400000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (319054567623) 500000000000)),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 7, 8⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (125069237) 200000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (173202226849) 226750000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (319054567623) 500000000000)))], #[⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [5, 7, 2, 8, 25], ⟨areaIndex (0, 5, 8), true, ((mkRat (1463) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [10, 3, 9, 4, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [11, 3, 9, 5, 24], ⟨areaIndex (4, 6, 8), true, ((mkRat (1149) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [10, 5, 18, 0, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [18, 6, 19, 5, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (134079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [15, 5, 18, 1, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (3061) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 34, 20, 0, 31, 9, 28], ⟨areaIndex (0, 6, 8), true, ((mkRat (37657) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 4 6), [0, 20, 9, 31, 3, 13, 30], ⟨areaIndex (0, 3, 6), true, ((mkRat (52237) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 4 6 7), [3, 21, 32, 31, 4, 20, 30], ⟨areaIndex (0, 6, 7), true, ((mkRat (168151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [34, 0, 27], ⟨areaIndex (0, 3, 8), true, ((mkRat (36761) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [33, 27, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (531791) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [12, 16, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (320079) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [17, 33, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (2637) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [24, 9, 3, 38, 5, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (77593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [41, 17, 7, 2, 0, 38], ⟨areaIndex (0, 3, 5), true, ((mkRat (48059) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [41, 17, 7, 2, 4, 39], ⟨areaIndex (0, 5, 7), true, ((mkRat (150773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [41, 17, 7, 2, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (147709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 43, 47, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (166609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [27, 43, 47, 2, 27], ⟨areaIndex (4, 5, 8), false, ((mkRat (117067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [27, 44, 37, 3, 27], ⟨areaIndex (0, 4, 6), false, ((mkRat (52023) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [27, 44, 37, 3, 27], ⟨areaIndex (0, 6, 8), false, ((mkRat (195929) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [49, 20, 44, 17, 0, 45, 40], ⟨areaIndex (0, 3, 6), true, ((mkRat (77757) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 7, false⟩, [49, 20, 44, 17, 4, 46, 36], ⟨areaIndex (0, 6, 7), true, ((mkRat (220763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [5, 7, 2, 37, 50], ⟨areaIndex (0, 5, 8), true, ((mkRat (150991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [44, 7, 3, 20, 51], ⟨areaIndex (4, 5, 6), true, ((mkRat (20609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [15, 5, 18, 40, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (128383) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 54, 9, 48], ⟨areaIndex (0, 6, 8), true, ((mkRat (91343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [42, 0, 27], ⟨areaIndex (0, 3, 8), true, ((mkRat (332093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [55, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (57809) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [44, 27, 57], ⟨areaIndex (0, 4, 6), false, ((mkRat (122043) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [55, 44, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (351231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 59, 52, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (304653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [24, 9, 59, 52, 5, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (158429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [60, 55, 7, 2, 0, 52], ⟨areaIndex (0, 3, 5), true, ((mkRat (54727) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [60, 55, 7, 2, 4, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (43567) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [60, 55, 7, 2, 5, 57], ⟨areaIndex (0, 5, 8), true, ((mkRat (83507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 61, 66, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (643267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [27, 61, 66, 2, 27], ⟨areaIndex (4, 5, 8), false, ((mkRat (56603) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [27, 63, 57, 59, 27], ⟨areaIndex (0, 4, 6), false, ((mkRat (484929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [27, 63, 57, 59, 27], ⟨areaIndex (0, 6, 8), false, ((mkRat (37857) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [68, 20, 63, 55, 0, 64, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (8531) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 7, false⟩, [68, 20, 63, 55, 4, 65, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (117079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [5, 7, 2, 57, 69], ⟨areaIndex (0, 5, 8), true, ((mkRat (168131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 57, 14, 59, 62], ⟨areaIndex (4, 6, 8), true, ((mkRat (40059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [74, 7, 59, 20, 70], ⟨areaIndex (4, 5, 6), true, ((mkRat (11037) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [15, 5, 18, 58, 29], ⟨areaIndex (0, 7, 8), true, ((mkRat (133321) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 73, 9, 67], ⟨areaIndex (0, 6, 8), true, ((mkRat (2996) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [75, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (29637) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [74, 27, 77], ⟨areaIndex (0, 4, 6), false, ((mkRat (29629) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [75, 74, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (181803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 78, 71, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (601981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [24, 9, 78, 71, 5, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (80397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [79, 75, 7, 2, 0, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (231349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [79, 75, 7, 2, 4, 72], ⟨areaIndex (0, 5, 7), true, ((mkRat (91041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [79, 75, 7, 2, 5, 77], ⟨areaIndex (0, 5, 8), true, ((mkRat (173761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 80, 85, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (63517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [27, 80, 85, 2, 27], ⟨areaIndex (4, 5, 8), false, ((mkRat (559283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [27, 82, 77, 78, 27], ⟨areaIndex (0, 4, 6), false, ((mkRat (236753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [27, 82, 77, 78, 27], ⟨areaIndex (0, 6, 8), false, ((mkRat (4611) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [87, 20, 82, 75, 0, 83, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (88029) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 7, false⟩, [87, 20, 82, 75, 4, 84, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (240571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [5, 7, 2, 77, 88], ⟨areaIndex (0, 5, 8), true, ((mkRat (86983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 77, 14, 78, 81], ⟨areaIndex (4, 6, 8), true, ((mkRat (166981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [93, 7, 78, 20, 89], ⟨areaIndex (4, 5, 6), true, ((mkRat (116817) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 92, 9, 86], ⟨areaIndex (0, 6, 8), true, ((mkRat (195043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [94, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (302817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [93, 27, 95], ⟨areaIndex (0, 4, 6), false, ((mkRat (23201) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [93, 27, 96], ⟨areaIndex (0, 6, 8), false, ((mkRat (178123) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [94, 93, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (188399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 96, 90, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (297767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [24, 9, 96, 90, 4, 10], ⟨areaIndex (4, 6, 7), true, ((mkRat (18791) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [97, 94, 7, 2, 0, 90], ⟨areaIndex (0, 3, 5), true, ((mkRat (238537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [97, 94, 7, 2, 4, 91], ⟨areaIndex (0, 5, 7), true, ((mkRat (46827) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [97, 94, 7, 2, 5, 95], ⟨areaIndex (0, 5, 8), true, ((mkRat (22273) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 99, 104, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (314931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [27, 99, 104, 2, 27], ⟨areaIndex (4, 5, 8), false, ((mkRat (27743) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [106, 20, 93, 94, 0, 102, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (358719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 7, false⟩, [106, 20, 93, 94, 4, 103, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (243543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [101, 96, 108], ⟨areaIndex (0, 4, 7), true, ((mkRat (43543) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [10, 96, 9, 109, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (7529) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 95, 14, 96, 100], ⟨areaIndex (4, 6, 8), true, ((mkRat (43081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [111, 7, 96, 20, 98], ⟨areaIndex (4, 5, 6), true, ((mkRat (62019) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 104, 9, 105], ⟨areaIndex (0, 6, 8), true, ((mkRat (197309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [112, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (155019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [110, 114, 108], ⟨areaIndex (0, 4, 7), true, ((mkRat (704161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [111, 27, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (456411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [111, 27, 114], ⟨areaIndex (0, 6, 8), false, ((mkRat (171841) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [112, 111, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (194681) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 114, 107, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (588313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [24, 9, 114, 107, 115, 10], ⟨areaIndex (4, 6, 7), true, ((mkRat (153313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [24, 9, 114, 107, 6, 12], ⟨areaIndex (4, 6, 9), true, ((mkRat (9419) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [116, 112, 7, 2, 0, 107], ⟨areaIndex (0, 3, 5), true, ((mkRat (243859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 7, false⟩, [116, 112, 7, 2, 115, 108], ⟨areaIndex (0, 5, 7), true, ((mkRat (193107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [116, 112, 7, 2, 5, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (11351) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 118, 124, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (625743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [27, 118, 124, 2, 27], ⟨areaIndex (4, 5, 8), false, ((mkRat (137857) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [126, 20, 111, 112, 0, 122, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (363919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 7, false⟩, [126, 20, 111, 112, 115, 123, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (124139) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [120, 114, 128], ⟨areaIndex (0, 4, 7), true, ((mkRat (711629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [10, 114, 9, 129, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (77007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 113, 14, 114, 119], ⟨areaIndex (4, 6, 8), true, ((mkRat (89111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [131, 7, 114, 20, 117], ⟨areaIndex (4, 5, 6), true, ((mkRat (66061) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 124, 9, 125], ⟨areaIndex (0, 6, 8), true, ((mkRat (99559) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 4 6 9), [114, 22, 121, 124, 6, 20, 126], ⟨areaIndex (0, 6, 9), true, ((mkRat (50089) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [132, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (159061) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [130, 135, 128], ⟨areaIndex (0, 4, 7), true, ((mkRat (360207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [131, 27, 133], ⟨areaIndex (0, 4, 6), false, ((mkRat (7011) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [131, 27, 135], ⟨areaIndex (0, 6, 8), false, ((mkRat (3297) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [131, 135, 133], ⟨areaIndex (0, 4, 8), true, ((mkRat (347731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [27, 135, 133], ⟨areaIndex (4, 6, 8), false, ((mkRat (77201) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [132, 131, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (25209) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 135, 127, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (580229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [24, 9, 135, 127, 136, 10], ⟨areaIndex (4, 6, 7), true, ((mkRat (157113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [137, 132, 7, 2, 0, 127], ⟨areaIndex (0, 3, 5), true, ((mkRat (1993) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [137, 132, 7, 2, 139, 133], ⟨areaIndex (0, 5, 8), true, ((mkRat (185413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [137, 132, 7, 2, 27, 140], ⟨areaIndex (4, 5, 8), false, ((mkRat (54763) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 7, true⟩, [26, 143, 128, 135, 26], ⟨areaIndex (0, 6, 7), false, ((mkRat (487509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 141, 145, 2, 24, 42], ⟨areaIndex (3, 4, 5), false, ((mkRat (310593) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [146, 20, 131, 132, 0, 144, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (92289) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 133, 14, 135, 142], ⟨areaIndex (4, 6, 8), true, ((mkRat (92441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [150, 7, 135, 20, 138], ⟨areaIndex (4, 5, 6), true, ((mkRat (35471) 250000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [18, 134, 23, 135, 19, 133, 147], ⟨areaIndex (4, 8, 9), true, ((mkRat (34223) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 42, 20, 0, 145, 9, 148], ⟨areaIndex (0, 6, 8), true, ((mkRat (201147) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [151, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (81971) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [150, 27, 153], ⟨areaIndex (0, 4, 6), false, ((mkRat (88003) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [150, 27, 154], ⟨areaIndex (0, 6, 8), false, ((mkRat (156639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [150, 154, 153], ⟨areaIndex (0, 4, 8), true, ((mkRat (713913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [27, 154, 153], ⟨areaIndex (4, 6, 8), false, ((mkRat (297013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [12, 16, 152], ⟨areaIndex (3, 4, 8), true, ((mkRat (80723) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [151, 150, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (209883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 154, 149, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (570467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [155, 151, 7, 2, 0, 149], ⟨areaIndex (0, 3, 5), true, ((mkRat (15947) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [155, 151, 7, 2, 157, 153], ⟨areaIndex (0, 5, 8), true, ((mkRat (193403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [155, 151, 7, 2, 27, 158], ⟨areaIndex (4, 5, 8), false, ((mkRat (13491) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [27, 160, 163, 2, 24, 159], ⟨areaIndex (3, 4, 5), false, ((mkRat (611281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [164, 20, 150, 151, 0, 162, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (375837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 153, 14, 154, 161], ⟨areaIndex (4, 6, 8), true, ((mkRat (193151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [167, 7, 154, 20, 156], ⟨areaIndex (4, 5, 6), true, ((mkRat (77337) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [7, 159, 20, 0, 163, 9, 165], ⟨areaIndex (0, 6, 8), true, ((mkRat (4121) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [168, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (170337) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [167, 27, 169], ⟨areaIndex (0, 4, 6), false, ((mkRat (426843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [167, 27, 170], ⟨areaIndex (0, 6, 8), false, ((mkRat (292219) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [167, 170, 169], ⟨areaIndex (0, 4, 8), true, ((mkRat (5919) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [27, 170, 169], ⟨areaIndex (4, 6, 8), false, ((mkRat (6983) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 3, true⟩, [24, 9, 170, 166, 24], ⟨areaIndex (0, 3, 6), false, ((mkRat (557677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [171, 168, 7, 2, 173, 169], ⟨areaIndex (0, 5, 8), true, ((mkRat (12881) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 6, true⟩, [171, 168, 7, 2, 175, 9], ⟨areaIndex (3, 5, 6), false, ((mkRat (294403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [171, 168, 7, 2, 27, 174], ⟨areaIndex (4, 5, 8), false, ((mkRat (526947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 8, false⟩, [178, 20, 167, 168, 173, 176], ⟨areaIndex (0, 6, 8), true, ((mkRat (206123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [27, 170, 179], ⟨areaIndex (4, 6, 8), false, ((mkRat (279247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 179, 14, 170, 175], ⟨areaIndex (4, 6, 8), true, ((mkRat (204809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [9, 179, 14, 170, 180], ⟨areaIndex (0, 3, 6), true, ((mkRat (409019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [14, 7, 182, 20, 177], ⟨areaIndex (0, 6, 8), true, ((mkRat (10867) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [181, 7, 170, 20, 172], ⟨areaIndex (4, 5, 6), true, ((mkRat (86801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [184, 2, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (179801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [181, 27, 183], ⟨areaIndex (0, 4, 6), false, ((mkRat (80779) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [181, 185, 183], ⟨areaIndex (0, 4, 8), true, ((mkRat (781751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [27, 185, 183], ⟨areaIndex (4, 6, 8), false, ((mkRat (124551) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [184, 181, 20], ⟨areaIndex (4, 5, 8), true, ((mkRat (471411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 8, false⟩, [186, 184, 7, 2, 187, 183], ⟨areaIndex (0, 5, 8), true, ((mkRat (7189) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [186, 184, 7, 2, 27, 188], ⟨areaIndex (4, 5, 8), false, ((mkRat (100599) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 8, true⟩, [27, 189, 190, 2, 27], ⟨areaIndex (0, 5, 8), false, ((mkRat (261633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 5, false⟩, [191, 20, 181, 184, 2, 192], ⟨areaIndex (0, 5, 6), false, ((mkRat (89533) 1000000))⟩⟩]⟩, .interval 7 193⟩

def bittt_node_rmmpmmmEndInput : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]

def bittt_node_rmmpmmmEndFacts0 : List SFact := (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))

def bittt_node_rmmpmmmEndSignData1 : List SignStep := (bittt_node_rmmpmmmEnd.signs.drop 0).take 8
def bittt_node_rmmpmmmEndFacts1 : List SFact := bittt_node_rmmpmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmmEndFacts0
theorem bittt_node_rmmpmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts0 bittt_node_rmmpmmmEndSignData1 = some bittt_node_rmmpmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmpmmmEndSignData2 : List SignStep := (bittt_node_rmmpmmmEnd.signs.drop 8).take 8
def bittt_node_rmmpmmmEndFacts2 : List SFact := bittt_node_rmmpmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmmEndFacts1
theorem bittt_node_rmmpmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts1 bittt_node_rmmpmmmEndSignData2 = some bittt_node_rmmpmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmpmmmEndSignData3 : List SignStep := (bittt_node_rmmpmmmEnd.signs.drop 16).take 8
def bittt_node_rmmpmmmEndFacts3 : List SFact := bittt_node_rmmpmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmmEndFacts2
theorem bittt_node_rmmpmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts2 bittt_node_rmmpmmmEndSignData3 = some bittt_node_rmmpmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmpmmmEndSignData4 : List SignStep := (bittt_node_rmmpmmmEnd.signs.drop 24).take 8
def bittt_node_rmmpmmmEndFacts4 : List SFact := bittt_node_rmmpmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmmEndFacts3
theorem bittt_node_rmmpmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts3 bittt_node_rmmpmmmEndSignData4 = some bittt_node_rmmpmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmpmmmEndSignData5 : List SignStep := (bittt_node_rmmpmmmEnd.signs.drop 32).take 8
def bittt_node_rmmpmmmEndFacts5 : List SFact := bittt_node_rmmpmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmmEndFacts4
theorem bittt_node_rmmpmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts4 bittt_node_rmmpmmmEndSignData5 = some bittt_node_rmmpmmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmpmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts0 bittt_node_rmmpmmmEnd.signs = some bittt_node_rmmpmmmEndFacts5 := by
  let chunks := bittt_node_rmmpmmmEndSignData1 ++ (bittt_node_rmmpmmmEndSignData2 ++ (bittt_node_rmmpmmmEndSignData3 ++ (bittt_node_rmmpmmmEndSignData4 ++ (bittt_node_rmmpmmmEndSignData5))))
  have hSteps : chunks = bittt_node_rmmpmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts0 steps = some bittt_node_rmmpmmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmpmmmEndSigns1_checked (replaySigns_compose bittt_node_rmmpmmmEndSigns2_checked (replaySigns_compose bittt_node_rmmpmmmEndSigns3_checked (replaySigns_compose bittt_node_rmmpmmmEndSigns4_checked (bittt_node_rmmpmmmEndSigns5_checked)))))

theorem bittt_node_rmmpmmmEndSeeds0_checked :
    (listSlice bittt_node_rmmpmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndSeeds1_checked :
    (listSlice bittt_node_rmmpmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndSeeds2_checked :
    (listSlice bittt_node_rmmpmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndSeeds3_checked :
    (listSlice bittt_node_rmmpmmmEnd.area.seeds (24,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndSeeds_checked : bittt_node_rmmpmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmmEndSeeds0_checked, bittt_node_rmmpmmmEndSeeds1_checked, bittt_node_rmmpmmmEndSeeds2_checked, bittt_node_rmmpmmmEndSeeds3_checked]

def bittt_node_rmmpmmmEndRecords : Array Endpoint := #[⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨46, false, ((mkRat (125069237) 200000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (173202226849) 226750000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (319054567623) 500000000000))⟩,
    ⟨58, true, ((mkRat (1463) 12500))⟩,
    ⟨467, true, ((mkRat (1149) 8000))⟩,
    ⟨468, true, ((mkRat (1149) 8000))⟩,
    ⟨348, true, ((mkRat (141037) 500000))⟩,
    ⟨489, true, ((mkRat (134079) 1000000))⟩,
    ⟨78, true, ((mkRat (3061) 25000))⟩,
    ⟨68, true, ((mkRat (37657) 250000))⟩,
    ⟨36, true, ((mkRat (52237) 200000))⟩,
    ⟨67, true, ((mkRat (168151) 1000000))⟩,
    ⟨38, true, ((mkRat (36761) 125000))⟩,
    ⟨46, false, ((mkRat (531791) 1000000))⟩,
    ⟨348, true, ((mkRat (320079) 1000000))⟩,
    ⟨458, true, ((mkRat (2637) 8000))⟩,
    ⟨468, true, ((mkRat (77593) 500000))⟩,
    ⟨35, true, ((mkRat (48059) 250000))⟩,
    ⟨57, true, ((mkRat (150773) 1000000))⟩,
    ⟨58, true, ((mkRat (147709) 1000000))⟩,
    ⟨345, false, ((mkRat (166609) 250000))⟩,
    ⟨458, false, ((mkRat (117067) 200000))⟩,
    ⟨46, false, ((mkRat (52023) 100000))⟩,
    ⟨68, false, ((mkRat (195929) 500000))⟩,
    ⟨36, true, ((mkRat (77757) 250000))⟩,
    ⟨67, true, ((mkRat (220763) 1000000))⟩,
    ⟨58, true, ((mkRat (150991) 1000000))⟩,
    ⟨456, true, ((mkRat (20609) 200000))⟩,
    ⟨78, true, ((mkRat (128383) 1000000))⟩,
    ⟨68, true, ((mkRat (91343) 500000))⟩,
    ⟨38, true, ((mkRat (332093) 1000000))⟩,
    ⟨46, true, ((mkRat (57809) 200000))⟩,
    ⟨46, false, ((mkRat (122043) 250000))⟩,
    ⟨458, true, ((mkRat (351231) 1000000))⟩,
    ⟨36, false, ((mkRat (304653) 500000))⟩,
    ⟨468, true, ((mkRat (158429) 1000000))⟩,
    ⟨35, true, ((mkRat (54727) 250000))⟩,
    ⟨57, true, ((mkRat (43567) 250000))⟩,
    ⟨58, true, ((mkRat (83507) 500000))⟩,
    ⟨345, false, ((mkRat (643267) 1000000))⟩,
    ⟨458, false, ((mkRat (56603) 100000))⟩,
    ⟨46, false, ((mkRat (484929) 1000000))⟩,
    ⟨68, false, ((mkRat (37857) 100000))⟩,
    ⟨36, true, ((mkRat (8531) 25000))⟩,
    ⟨67, true, ((mkRat (117079) 500000))⟩,
    ⟨58, true, ((mkRat (168131) 1000000))⟩,
    ⟨468, true, ((mkRat (40059) 250000))⟩,
    ⟨456, true, ((mkRat (11037) 100000))⟩,
    ⟨78, true, ((mkRat (133321) 1000000))⟩,
    ⟨68, true, ((mkRat (2996) 15625))⟩,
    ⟨46, true, ((mkRat (29637) 100000))⟩,
    ⟨46, false, ((mkRat (29629) 62500))⟩,
    ⟨458, true, ((mkRat (181803) 500000))⟩,
    ⟨36, false, ((mkRat (601981) 1000000))⟩,
    ⟨468, true, ((mkRat (80397) 500000))⟩,
    ⟨35, true, ((mkRat (231349) 1000000))⟩,
    ⟨57, true, ((mkRat (91041) 500000))⟩,
    ⟨58, true, ((mkRat (173761) 1000000))⟩,
    ⟨345, false, ((mkRat (63517) 100000))⟩,
    ⟨458, false, ((mkRat (559283) 1000000))⟩,
    ⟨46, false, ((mkRat (236753) 500000))⟩,
    ⟨68, false, ((mkRat (4611) 12500))⟩,
    ⟨36, true, ((mkRat (88029) 250000))⟩,
    ⟨67, true, ((mkRat (240571) 1000000))⟩,
    ⟨58, true, ((mkRat (86983) 500000))⟩,
    ⟨468, true, ((mkRat (166981) 1000000))⟩,
    ⟨456, true, ((mkRat (116817) 1000000))⟩,
    ⟨68, true, ((mkRat (195043) 1000000))⟩,
    ⟨46, true, ((mkRat (302817) 1000000))⟩,
    ⟨46, false, ((mkRat (23201) 50000))⟩,
    ⟨68, false, ((mkRat (178123) 500000))⟩,
    ⟨458, true, ((mkRat (188399) 500000))⟩,
    ⟨36, false, ((mkRat (297767) 500000))⟩,
    ⟨467, true, ((mkRat (18791) 125000))⟩,
    ⟨35, true, ((mkRat (238537) 1000000))⟩,
    ⟨57, true, ((mkRat (46827) 250000))⟩,
    ⟨58, true, ((mkRat (22273) 125000))⟩,
    ⟨345, false, ((mkRat (314931) 500000))⟩,
    ⟨458, false, ((mkRat (27743) 50000))⟩,
    ⟨36, true, ((mkRat (358719) 1000000))⟩,
    ⟨67, true, ((mkRat (243543) 1000000))⟩,
    ⟨47, true, ((mkRat (43543) 62500))⟩,
    ⟨467, true, ((mkRat (7529) 50000))⟩,
    ⟨468, true, ((mkRat (43081) 250000))⟩,
    ⟨456, true, ((mkRat (62019) 500000))⟩,
    ⟨68, true, ((mkRat (197309) 1000000))⟩,
    ⟨46, true, ((mkRat (155019) 500000))⟩,
    ⟨47, true, ((mkRat (704161) 1000000))⟩,
    ⟨46, false, ((mkRat (456411) 1000000))⟩,
    ⟨68, false, ((mkRat (171841) 500000))⟩,
    ⟨458, true, ((mkRat (194681) 500000))⟩,
    ⟨36, false, ((mkRat (588313) 1000000))⟩,
    ⟨467, true, ((mkRat (153313) 1000000))⟩,
    ⟨469, true, ((mkRat (9419) 100000))⟩,
    ⟨35, true, ((mkRat (243859) 1000000))⟩,
    ⟨57, true, ((mkRat (193107) 1000000))⟩,
    ⟨58, true, ((mkRat (11351) 62500))⟩,
    ⟨345, false, ((mkRat (625743) 1000000))⟩,
    ⟨458, false, ((mkRat (137857) 250000))⟩,
    ⟨36, true, ((mkRat (363919) 1000000))⟩,
    ⟨67, true, ((mkRat (124139) 500000))⟩,
    ⟨47, true, ((mkRat (711629) 1000000))⟩,
    ⟨467, true, ((mkRat (77007) 500000))⟩,
    ⟨468, true, ((mkRat (89111) 500000))⟩,
    ⟨456, true, ((mkRat (66061) 500000))⟩,
    ⟨68, true, ((mkRat (99559) 500000))⟩,
    ⟨69, true, ((mkRat (50089) 250000))⟩,
    ⟨46, true, ((mkRat (159061) 500000))⟩,
    ⟨47, true, ((mkRat (360207) 500000))⟩,
    ⟨46, false, ((mkRat (7011) 15625))⟩,
    ⟨68, false, ((mkRat (3297) 10000))⟩,
    ⟨48, true, ((mkRat (347731) 500000))⟩,
    ⟨468, false, ((mkRat (77201) 250000))⟩,
    ⟨458, true, ((mkRat (25209) 62500))⟩,
    ⟨36, false, ((mkRat (580229) 1000000))⟩,
    ⟨467, true, ((mkRat (157113) 1000000))⟩,
    ⟨35, true, ((mkRat (1993) 8000))⟩,
    ⟨58, true, ((mkRat (185413) 1000000))⟩,
    ⟨458, false, ((mkRat (54763) 100000))⟩,
    ⟨67, false, ((mkRat (487509) 1000000))⟩,
    ⟨345, false, ((mkRat (310593) 500000))⟩,
    ⟨36, true, ((mkRat (92289) 250000))⟩,
    ⟨468, true, ((mkRat (92441) 500000))⟩,
    ⟨456, true, ((mkRat (35471) 250000))⟩,
    ⟨489, true, ((mkRat (34223) 250000))⟩,
    ⟨68, true, ((mkRat (201147) 1000000))⟩,
    ⟨46, true, ((mkRat (81971) 250000))⟩,
    ⟨46, false, ((mkRat (88003) 200000))⟩,
    ⟨68, false, ((mkRat (156639) 500000))⟩,
    ⟨48, true, ((mkRat (713913) 1000000))⟩,
    ⟨468, false, ((mkRat (297013) 1000000))⟩,
    ⟨348, true, ((mkRat (80723) 250000))⟩,
    ⟨458, true, ((mkRat (209883) 500000))⟩,
    ⟨36, false, ((mkRat (570467) 1000000))⟩,
    ⟨35, true, ((mkRat (15947) 62500))⟩,
    ⟨58, true, ((mkRat (193403) 1000000))⟩,
    ⟨458, false, ((mkRat (13491) 25000))⟩,
    ⟨345, false, ((mkRat (611281) 1000000))⟩,
    ⟨36, true, ((mkRat (375837) 1000000))⟩,
    ⟨468, true, ((mkRat (193151) 1000000))⟩,
    ⟨456, true, ((mkRat (77337) 500000))⟩,
    ⟨68, true, ((mkRat (4121) 20000))⟩,
    ⟨46, true, ((mkRat (170337) 500000))⟩,
    ⟨46, false, ((mkRat (426843) 1000000))⟩,
    ⟨68, false, ((mkRat (292219) 1000000))⟩,
    ⟨48, true, ((mkRat (5919) 8000))⟩,
    ⟨468, false, ((mkRat (6983) 25000))⟩,
    ⟨36, false, ((mkRat (557677) 1000000))⟩,
    ⟨58, true, ((mkRat (12881) 62500))⟩,
    ⟨356, false, ((mkRat (294403) 1000000))⟩,
    ⟨458, false, ((mkRat (526947) 1000000))⟩,
    ⟨68, true, ((mkRat (206123) 1000000))⟩,
    ⟨468, false, ((mkRat (279247) 1000000))⟩,
    ⟨468, true, ((mkRat (204809) 1000000))⟩,
    ⟨36, true, ((mkRat (409019) 1000000))⟩,
    ⟨68, true, ((mkRat (10867) 50000))⟩,
    ⟨456, true, ((mkRat (86801) 500000))⟩,
    ⟨46, true, ((mkRat (179801) 500000))⟩,
    ⟨46, false, ((mkRat (80779) 200000))⟩,
    ⟨48, true, ((mkRat (781751) 1000000))⟩,
    ⟨468, false, ((mkRat (124551) 500000))⟩,
    ⟨458, true, ((mkRat (471411) 1000000))⟩,
    ⟨58, true, ((mkRat (7189) 31250))⟩,
    ⟨458, false, ((mkRat (100599) 200000))⟩,
    ⟨58, false, ((mkRat (261633) 1000000))⟩,
    ⟨56, false, ((mkRat (89533) 1000000))⟩]
theorem bittt_node_rmmpmmmEndRecords_eq : bittt_node_rmmpmmmEndRecords = bittt_node_rmmpmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmmEndArea0_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea1_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea2_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea3_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea4_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea5_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea6_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea7_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea8_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea9_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea10_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea11_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea12_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea13_checked :
    bittt_node_rmmpmmmEnd.area.checkSlice .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 bittt_node_rmmpmmmEndRecords (156,7) = true := by
  decide +kernel

theorem bittt_node_rmmpmmmEndArea_checked :
    bittt_node_rmmpmmmEnd.area.check .bittt bittt_node_rmmpmmmEndInput bittt_node_rmmpmmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 7)] bittt_node_rmmpmmmEndRecords_eq (by decide +kernel) bittt_node_rmmpmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmmEndArea0_checked, bittt_node_rmmpmmmEndArea1_checked, bittt_node_rmmpmmmEndArea2_checked, bittt_node_rmmpmmmEndArea3_checked, bittt_node_rmmpmmmEndArea4_checked, bittt_node_rmmpmmmEndArea5_checked, bittt_node_rmmpmmmEndArea6_checked, bittt_node_rmmpmmmEndArea7_checked, bittt_node_rmmpmmmEndArea8_checked, bittt_node_rmmpmmmEndArea9_checked, bittt_node_rmmpmmmEndArea10_checked, bittt_node_rmmpmmmEndArea11_checked, bittt_node_rmmpmmmEndArea12_checked, bittt_node_rmmpmmmEndArea13_checked]

theorem bittt_node_rmmpmmmEnd_checked : bittt_node_rmmpmmmEnd.check .bittt bittt_node_rmmpmmmEndInput (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpmmmEndSigns_checked bittt_node_rmmpmmmEndArea_checked
  rw [← bittt_node_rmmpmmmEndRecords_eq]
  decide +kernel

def bittt_node_rmmpmmm : Branch :=
  .area bittt_node_rmmpmmmEnd

theorem bittt_node_rmmpmmm_checked : bittt_node_rmmpmmm.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true := by
  change bittt_node_rmmpmmmEnd.check .bittt bittt_node_rmmpmmmEndInput (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true
  rw [bittt_node_rmmpmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
