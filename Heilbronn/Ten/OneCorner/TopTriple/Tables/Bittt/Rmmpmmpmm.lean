module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (1282439221) 45350000000)),
    .box (0, 3, 6) true ((mkRat (-20411628357) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-28595508309) 226750000000)),
    .box (3, 5, 8) false ((mkRat (3944581517983) 181400000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (319054567623) 500000000000)),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 1, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 1, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (118206629) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (217004666107) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (122903460143) 250000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (302851848663) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (173202226849) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (405526417877) 500000000000)))], #[⟨.relation (.fan (0, 1, 3) 6), [45, 17, 3], ⟨areaIndex (0, 3, 6), false, ((mkRat (157) 250))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [46, 10, 2], ⟨areaIndex (1, 4, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [48, 23, 2], ⟨areaIndex (0, 5, 8), false, ((mkRat (255077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 2, 10, 0, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (17703) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [9, 3, 0, 13, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (161403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 7, 8, 9⟩), [5, 15, 6, 14, 47], ⟨areaIndex (0, 8, 9), true, ((mkRat (32271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [19, 1, 21, 0, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (161403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [18, 3, 17, 4, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (142383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [19, 3, 17, 5, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (142383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [21, 4, 25, 1, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [67, 65, 17, 7, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (10399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [28, 9, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (7257) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 1, 21, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (94293) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [27, 10, 37, 7, 57], ⟨areaIndex (0, 4, 8), true, ((mkRat (170037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [37, 2, 23, 10, 63], ⟨areaIndex (1, 4, 5), true, ((mkRat (50861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [25, 66, 5, 44, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (15797) 125000))⟩⟩,
    ⟨.relation (.six 0 4 3 5 6 8), [41, 7, 30, 10, 29, 11, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (78587) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 25, 26, 5, 8, 21, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (85687) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 25, 26, 5, 8, 21, 52], ⟨areaIndex (1, 3, 8), true, ((mkRat (12361) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [76, 28, 44, 7, 15, 27, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (161559) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 5), [1, 77, 10, 17, 2, 71, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (28727) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [1, 30, 21, 81, 74, 17, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (19297) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [4, 34, 15, 79, 6, 32, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (166893) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [36, 34, 42, 27, 38, 32, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (3839) 40000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 34, 21, 72, 5, 28, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (25177) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 6), [17, 78, 81, 70, 3, 26, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (139183) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 84, 80, 70, 6, 40, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (153437) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [17, 74, 81, 21, 3, 27, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (136183) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 7 8), [4, 41, 25, 12, 76, 22, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (96291) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 8 9), [87, 12, 80, 22, 6, 41, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (26593) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 4 5), [1, 89, 10, 68, 2, 86, 62], ⟨areaIndex (0, 6, 7), true, ((mkRat (122563) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 4 5), [1, 41, 10, 69, 2, 88, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (47919) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 7 9), [83, 92, 15, 69, 6, 43, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (11777) 100000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 5), [1, 90, 10, 24, 2, 39, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (6783) 31250))⟩⟩,
    ⟨.relation (.six 6 9 0 1 4 8), [1, 93, 21, 94, 74, 24, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (47991) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 44, 27, 15, 74, 33, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (143301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [16, 64, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (36303) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [75, 10, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (143861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [33, 72, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (16557) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 72, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (399699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [86, 11, 91], ⟨areaIndex (0, 4, 7), true, ((mkRat (477309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [88, 11, 92], ⟨areaIndex (0, 4, 8), true, ((mkRat (234389) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [77, 17, 22], ⟨areaIndex (1, 3, 5), true, ((mkRat (171587) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [33, 85, 83], ⟨areaIndex (1, 3, 7), true, ((mkRat (192889) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 85, 87], ⟨areaIndex (1, 3, 8), true, ((mkRat (186161) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [22, 69, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (328383) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 96], ⟨areaIndex (3, 4, 7), true, ((mkRat (329301) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [34, 31, 93], ⟨areaIndex (3, 6, 8), true, ((mkRat (30377) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [35, 95, 90], ⟨areaIndex (4, 5, 9), true, ((mkRat (147677) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 9, 7, 4, 1) true)) ⟨areaIndex (0, 1, 9), areaIndex (0, 1, 4), areaIndex (0, 4, 9), (mkRat (1023) 1000)⟩, [6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (210499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 8, true⟩, [45, 103, 64, 2, 48, 100], ⟨areaIndex (0, 5, 8), false, ((mkRat (46021) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 4, true⟩, [45, 103, 64, 2, 98, 73], ⟨areaIndex (1, 4, 5), true, ((mkRat (116277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [45, 103, 64, 2, 76, 25, 32], ⟨areaIndex (5, 7, 8), true, ((mkRat (104453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 7, true⟩, [45, 17, 81, 3, 47, 99], ⟨areaIndex (0, 6, 7), false, ((mkRat (133903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [45, 17, 81, 3, 4, 104], ⟨areaIndex (1, 6, 7), true, ((mkRat (86087) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [45, 17, 81, 3, 5, 105], ⟨areaIndex (1, 6, 8), true, ((mkRat (168419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 17, 81, 3, 101, 70, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (200683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 17, 81, 3, 102, 21, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (179841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 112, 10, 2, 97, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (361469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [46, 112, 10, 2, 4, 101], ⟨areaIndex (0, 5, 7), true, ((mkRat (27069) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [46, 112, 10, 2, 5, 102], ⟨areaIndex (0, 5, 8), true, ((mkRat (268719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [46, 112, 10, 2, 6, 110], ⟨areaIndex (0, 5, 9), true, ((mkRat (257677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 112, 10, 2, 45, 73], ⟨areaIndex (1, 3, 5), false, ((mkRat (61777) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 7, false⟩, [46, 112, 10, 2, 47, 70], ⟨areaIndex (1, 5, 7), false, ((mkRat (514093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 8, false⟩, [46, 112, 10, 2, 48, 21], ⟨areaIndex (1, 5, 8), false, ((mkRat (7077) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [46, 112, 10, 2, 100, 105, 27], ⟨areaIndex (3, 5, 8), true, ((mkRat (167721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [46, 112, 10, 2, 72, 85, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (23133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 8, false⟩, [46, 112, 10, 2, 53, 55], ⟨areaIndex (4, 5, 8), false, ((mkRat (557857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [46, 112, 10, 2, 114, 115, 117], ⟨areaIndex (5, 6, 7), false, ((mkRat (50471) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [46, 112, 10, 2, 15, 83, 96], ⟨areaIndex (5, 7, 9), true, ((mkRat (121701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 4, true⟩, [48, 106, 121, 2, 98, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (116909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 3, false⟩, [48, 116, 92, 3, 97, 100], ⟨areaIndex (0, 3, 6), true, ((mkRat (80903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 8, true⟩, [48, 116, 92, 3, 48], ⟨areaIndex (0, 6, 8), false, ((mkRat (86947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [49, 82, 11, 132, 76, 32, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (98197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [50, 33, 15, 72, 98, 73, 70], ⟨areaIndex (1, 4, 9), true, ((mkRat (8319) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [50, 33, 15, 72, 5, 105, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (19211) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [50, 33, 15, 72, 102, 27, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (156247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [50, 33, 15, 72, 121, 126, 113], ⟨areaIndex (5, 8, 9), true, ((mkRat (18619) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [50, 33, 15, 72, 92, 108, 134], ⟨areaIndex (6, 8, 9), true, ((mkRat (6863) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 5, true⟩, [51, 34, 80, 72, 2, 123, 125], ⟨areaIndex (1, 5, 9), false, ((mkRat (43013) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [123, 77, 22, 17, 135, 28, 109], ⟨areaIndex (4, 6, 9), true, ((mkRat (17979) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [54, 34, 136, 85, 45, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (875769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 7, false⟩, [125, 41, 116, 22, 4, 120, 76], ⟨areaIndex (0, 6, 7), true, ((mkRat (296589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 8, false⟩, [125, 41, 116, 22, 5, 121], ⟨areaIndex (0, 6, 8), true, ((mkRat (242421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 9, false⟩, [125, 41, 116, 22, 6, 122, 80], ⟨areaIndex (0, 6, 9), true, ((mkRat (153313) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 1, 7, false⟩, [125, 41, 116, 22, 124, 25], ⟨areaIndex (1, 6, 7), false, ((mkRat (7097) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 1, 8, false⟩, [125, 41, 116, 22, 125], ⟨areaIndex (1, 6, 8), false, ((mkRat (16683) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 7, 9, true⟩, [125, 41, 116, 22, 83, 130, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (29711) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [58, 96, 33, 28, 17, 20, 115], ⟨areaIndex (1, 6, 9), true, ((mkRat (103287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 137, 34, 28, 7, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (160823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [128, 41, 118, 35, 7, 119, 100], ⟨areaIndex (0, 3, 6), true, ((mkRat (223647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [17, 151, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (409647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [131, 10, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (302909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [115, 3, 143], ⟨areaIndex (0, 1, 7), true, ((mkRat (747763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 150, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (207691) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [117, 11, 143], ⟨areaIndex (0, 4, 7), true, ((mkRat (9223) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [118, 11, 144], ⟨areaIndex (0, 4, 8), true, ((mkRat (257631) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [141, 11, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (271729) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [34, 85, 136], ⟨areaIndex (1, 3, 8), true, ((mkRat (82199) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [22, 116, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (354419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (342247) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 127, 138], ⟨areaIndex (3, 5, 8), true, ((mkRat (357617) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 148], ⟨areaIndex (3, 6, 7), true, ((mkRat (76211) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (16163) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [35, 117, 89], ⟨areaIndex (4, 5, 7), true, ((mkRat (194987) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 118, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (365841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 2, 10, 152, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (76603) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [158, 2, 10, 6, 46], ⟨areaIndex (0, 5, 9), true, ((mkRat (285977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [147, 45, 17, 5, 3], ⟨areaIndex (1, 3, 8), false, ((mkRat (362699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [21, 154, 25, 153, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (22153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 8, 9⟩), [34, 152, 85, 155, 169], ⟨areaIndex (0, 3, 9), true, ((mkRat (177123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [166, 2, 160, 10, 111], ⟨areaIndex (1, 4, 5), true, ((mkRat (145551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [166, 2, 160, 10, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (309507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [146, 61, 17, 143, 3], ⟨areaIndex (3, 6, 7), false, ((mkRat (270061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [164, 3, 17, 144, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (179513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [147, 61, 17, 144, 3], ⟨areaIndex (3, 6, 8), false, ((mkRat (520021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 8⟩), [175, 12, 3, 41, 133], ⟨areaIndex (1, 5, 6), true, ((mkRat (49043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [32, 5, 25, 155, 169], ⟨areaIndex (0, 7, 8), true, ((mkRat (35557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [40, 5, 21, 178, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (47073) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [17, 156, 163, 153, 104, 11, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (18471) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [17, 157, 164, 153, 159, 11, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (92833) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 8), [161, 2, 21, 167, 159, 10, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (14351) 62500))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [35, 159, 41, 182, 166, 17, 123], ⟨areaIndex (4, 6, 8), true, ((mkRat (18939) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [49, 147, 157, 17, 155, 20, 3], ⟨areaIndex (3, 4, 8), false, ((mkRat (319121) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 7 8 9), [178, 149, 44, 3, 15, 181, 146], ⟨areaIndex (0, 8, 9), true, ((mkRat (101987) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [154, 34, 15, 159, 6, 32, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (182209) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [156, 34, 15, 161, 158, 32, 51], ⟨areaIndex (4, 7, 9), true, ((mkRat (72577) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [153, 34, 21, 171, 5, 28, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (66089) 500000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 3 8), [152, 166, 159, 10, 155, 172, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (112909) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 187, 185, 170, 6, 40, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (97571) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 5 8 9), [173, 187, 185, 165, 168, 40, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (9807) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 7 8), [154, 41, 179, 12, 178, 177, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (104571) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 8 9), [190, 12, 185, 177, 6, 41, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (1819) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [7, 41, 161, 12, 155, 35, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (3593) 20000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 193, 44, 35, 187, 41, 129], ⟨areaIndex (4, 8, 9), true, ((mkRat (20417) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 6), [152, 41, 17, 173, 3, 162, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (226033) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 6), [61, 125, 152, 41, 17, 173, 3], ⟨areaIndex (3, 5, 8), false, ((mkRat (643227) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 6 7), [3, 113, 180, 173, 154, 41, 125], ⟨areaIndex (0, 6, 7), true, ((mkRat (344101) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 6 9), [3, 191, 149, 173, 6, 41, 125], ⟨areaIndex (0, 6, 9), true, ((mkRat (38717) 125000))⟩⟩,
    ⟨.relation (.six 6 7 1 4 5 8), [172, 134, 166, 180, 21, 192, 125], ⟨areaIndex (4, 6, 7), true, ((mkRat (101111) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 4 5), [153, 41, 10, 181, 2, 183, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (72833) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 7 9), [186, 201, 15, 181, 6, 134, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (69249) 500000))⟩⟩,
    ⟨.relation (.six 6 9 1 4 5 8), [172, 202, 166, 149, 21, 193, 125], ⟨areaIndex (4, 6, 9), true, ((mkRat (75919) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [152, 44, 159, 15, 5, 33, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (189243) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 3 4 5 8), [189, 44, 166, 33, 161, 130, 197], ⟨areaIndex (4, 7, 9), true, ((mkRat (45737) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [152, 195, 182, 185, 153, 34, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (26331) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [17, 196, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (412033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [172, 10, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (331551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [177, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (142043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [180, 209, 198], ⟨areaIndex (0, 1, 7), true, ((mkRat (812897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [181, 209, 201], ⟨areaIndex (0, 1, 8), true, ((mkRat (190271) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [149, 142, 209], ⟨areaIndex (0, 6, 9), false, ((mkRat (122099) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [149, 209, 199], ⟨areaIndex (0, 1, 9), true, ((mkRat (697109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [174, 61, 198], ⟨areaIndex (0, 3, 7), false, ((mkRat (824021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [176, 61, 201], ⟨areaIndex (0, 3, 8), false, ((mkRat (856689) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [33, 171, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (363123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 171, 185], ⟨areaIndex (0, 3, 8), true, ((mkRat (474097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [200, 11, 198], ⟨areaIndex (0, 4, 7), true, ((mkRat (639323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [183, 11, 201], ⟨areaIndex (0, 4, 8), true, ((mkRat (286861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [203, 11, 199], ⟨areaIndex (0, 4, 9), true, ((mkRat (277287) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [194, 17, 177], ⟨areaIndex (1, 3, 5), true, ((mkRat (23171) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [174, 17, 146], ⟨areaIndex (1, 3, 7), false, ((mkRat (365501) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [176, 17, 147], ⟨areaIndex (1, 3, 8), false, ((mkRat (693949) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [33, 188, 204], ⟨areaIndex (1, 3, 7), true, ((mkRat (414421) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 188, 206], ⟨areaIndex (1, 3, 8), true, ((mkRat (217913) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 223, 188], ⟨areaIndex (1, 8, 9), false, ((mkRat (468771) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [125, 177, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (130921) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [177, 181, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (23547) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [28, 33, 205], ⟨areaIndex (3, 4, 7), true, ((mkRat (92237) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 195], ⟨areaIndex (3, 4, 8), true, ((mkRat (43667) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [35, 183, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (37539) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [35, 203, 193], ⟨areaIndex (4, 5, 9), true, ((mkRat (180627) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 8, 7, 9, 0) false)) ⟨areaIndex (0, 6, 8), areaIndex (0, 6, 9), areaIndex (6, 8, 9), (mkRat (1023) 1000)⟩, [201, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (30449) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 8, 7, 9, 5) false)) ⟨areaIndex (1, 5, 8), areaIndex (1, 5, 9), areaIndex (1, 8, 9), (mkRat (1023) 1000)⟩, [228, 140], ⟨areaIndex (1, 8, 9), true, ((mkRat (218343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 7, true⟩, [45, 221, 167, 2, 214, 222], ⟨areaIndex (3, 5, 7), false, ((mkRat (8897) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 7, true⟩, [45, 17, 196, 209, 47, 216], ⟨areaIndex (0, 6, 7), false, ((mkRat (129939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [45, 17, 196, 209, 210, 224], ⟨areaIndex (1, 6, 7), true, ((mkRat (19333) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [45, 17, 196, 209, 211, 225], ⟨areaIndex (1, 6, 8), true, ((mkRat (6081) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [45, 17, 196, 209, 218, 170, 229], ⟨areaIndex (4, 6, 7), true, ((mkRat (233267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 17, 196, 209, 219, 21, 230], ⟨areaIndex (4, 6, 8), true, ((mkRat (6579) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [46, 172, 10, 2, 207, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (192059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [46, 172, 10, 2, 210, 218], ⟨areaIndex (0, 5, 7), true, ((mkRat (335609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [46, 172, 10, 2, 213, 220], ⟨areaIndex (0, 5, 9), true, ((mkRat (57853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 3, false⟩, [46, 172, 10, 2, 45, 182], ⟨areaIndex (1, 3, 5), false, ((mkRat (242367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 1, 7, false⟩, [46, 172, 10, 2, 47, 170], ⟨areaIndex (1, 5, 7), false, ((mkRat (2561) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [46, 172, 10, 2, 171, 188, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (414) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 7, false⟩, [46, 172, 10, 2, 236, 237, 239], ⟨areaIndex (5, 6, 7), false, ((mkRat (180937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [46, 172, 10, 2, 15, 204, 205], ⟨areaIndex (5, 7, 9), true, ((mkRat (34007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 8, 9, true⟩, [46, 172, 10, 2, 185, 234, 195], ⟨areaIndex (5, 8, 9), true, ((mkRat (95373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 8, true⟩, [48, 228, 173, 2, 48], ⟨areaIndex (0, 5, 8), false, ((mkRat (206201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 4, true⟩, [48, 228, 173, 2, 208, 21], ⟨areaIndex (1, 4, 5), true, ((mkRat (151403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 8, true⟩, [48, 238, 201, 209, 48], ⟨areaIndex (0, 6, 8), false, ((mkRat (100869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 1, 4, true⟩, [48, 238, 201, 209, 208, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (20617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [214, 33, 15, 171, 219, 230, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (35237) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [215, 34, 185, 171, 208, 182, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (2366) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [244, 194, 177, 17, 255, 28, 232], ⟨areaIndex (4, 6, 9), true, ((mkRat (166119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, false⟩, [223, 34, 234, 188, 207, 217], ⟨areaIndex (0, 3, 9), true, ((mkRat (10037) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 3, false⟩, [125, 41, 238, 177, 207, 241, 217], ⟨areaIndex (0, 3, 6), true, ((mkRat (246969) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 7, false⟩, [125, 41, 238, 177, 210, 242, 178], ⟨areaIndex (0, 6, 7), true, ((mkRat (363019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 0, 9, false⟩, [125, 41, 238, 177, 213, 243, 185], ⟨areaIndex (0, 6, 9), true, ((mkRat (341873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 8), 6, 1, 7, false⟩, [125, 41, 238, 177, 245, 179], ⟨areaIndex (1, 6, 7), false, ((mkRat (6893) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [184, 254, 34, 28, 17, 253, 238], ⟨areaIndex (1, 6, 9), true, ((mkRat (13659) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [235, 248, 33, 246, 230, 231, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (178887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [17, 258, 209], ⟨areaIndex (0, 1, 3), true, ((mkRat (54439) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [251, 10, 2], ⟨areaIndex (0, 1, 4), true, ((mkRat (337403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [237, 209, 259], ⟨areaIndex (0, 1, 7), true, ((mkRat (168087) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [228, 2, 173], ⟨areaIndex (0, 1, 8), true, ((mkRat (779259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [262, 209, 260], ⟨areaIndex (0, 1, 9), true, ((mkRat (735231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [33, 257, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (19337) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 257, 185], ⟨areaIndex (0, 3, 8), true, ((mkRat (248857) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [240, 11, 201], ⟨areaIndex (0, 4, 8), true, ((mkRat (29743) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [34, 188, 234], ⟨areaIndex (1, 3, 8), true, ((mkRat (443521) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 6), [177, 237, 192], ⟨areaIndex (1, 5, 7), true, ((mkRat (395987) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [177, 238, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (192839) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [28, 34, 263], ⟨areaIndex (3, 4, 8), true, ((mkRat (364887) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 246, 249], ⟨areaIndex (3, 5, 8), true, ((mkRat (208113) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 233], ⟨areaIndex (3, 6, 8), true, ((mkRat (67649) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [35, 239, 192], ⟨areaIndex (4, 5, 7), true, ((mkRat (215419) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [35, 240, 41], ⟨areaIndex (4, 5, 8), true, ((mkRat (24783) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [35, 256, 193], ⟨areaIndex (4, 5, 9), true, ((mkRat (75107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 2, 10, 264, 46], ⟨areaIndex (0, 3, 5), true, ((mkRat (39497) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [49, 48, 270, 265, 264], ⟨areaIndex (0, 4, 8), false, ((mkRat (811223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [272, 265, 21, 264, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (130731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [261, 45, 17, 266, 209], ⟨areaIndex (1, 3, 7), false, ((mkRat (347711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [272, 209, 17, 267, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (198469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [227, 45, 17, 267, 209], ⟨areaIndex (1, 3, 8), false, ((mkRat (333299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [21, 266, 179, 265, 48], ⟨areaIndex (1, 4, 7), true, ((mkRat (12461) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [275, 264, 283, 270, 49], ⟨areaIndex (1, 3, 8), true, ((mkRat (225933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [28, 264, 283, 257, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (26931) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 8, 9⟩), [34, 264, 289, 270, 286], ⟨areaIndex (0, 3, 9), true, ((mkRat (11103) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 7⟩), [278, 2, 273, 10, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (355299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [279, 2, 274, 10, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (168063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 5, 8⟩), [285, 12, 209, 41, 252], ⟨areaIndex (1, 5, 6), true, ((mkRat (111227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [32, 266, 179, 269, 284], ⟨areaIndex (0, 7, 8), true, ((mkRat (164749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [40, 266, 287, 294, 52], ⟨areaIndex (1, 7, 8), true, ((mkRat (25627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [32, 267, 295, 270, 286], ⟨areaIndex (0, 7, 8), true, ((mkRat (37051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [40, 267, 21, 296, 282], ⟨areaIndex (1, 7, 8), true, ((mkRat (110573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [297, 185, 267, 44, 226], ⟨areaIndex (0, 7, 8), true, ((mkRat (202711) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [17, 271, 277, 265, 288, 11, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (42663) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 4 8), [275, 2, 21, 281, 288, 10, 250], ⟨areaIndex (1, 3, 4), true, ((mkRat (273253) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 6 8), [240, 2, 299, 10, 21, 12, 250], ⟨areaIndex (1, 4, 6), true, ((mkRat (14569) 125000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 8), [40, 2, 297, 10, 21, 291, 250], ⟨areaIndex (1, 4, 7), true, ((mkRat (12603) 100000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [35, 288, 41, 300, 279, 17, 244], ⟨areaIndex (4, 6, 8), true, ((mkRat (53799) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [275, 209, 271, 17, 270, 301, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (218883) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 7 8 9), [298, 262, 44, 209, 15, 304, 261], ⟨areaIndex (0, 8, 9), true, ((mkRat (62497) 250000))⟩⟩,
    ⟨.relation (.six 3 8 4 5 7 9), [278, 34, 248, 275, 280, 32, 197], ⟨areaIndex (4, 7, 9), true, ((mkRat (193753) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [265, 34, 21, 290, 267, 28, 282], ⟨areaIndex (1, 3, 9), true, ((mkRat (153473) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [267, 306, 305, 302, 268, 40, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (130287) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 8 9), [308, 12, 305, 293, 268, 41, 48], ⟨areaIndex (5, 6, 9), true, ((mkRat (136501) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [40, 309, 44, 35, 306, 41, 247], ⟨areaIndex (4, 8, 9), true, ((mkRat (54387) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 1 3 6), [264, 41, 17, 292, 209, 276, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (50893) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 4 5), [265, 41, 10, 304, 2, 303, 252], ⟨areaIndex (1, 4, 5), true, ((mkRat (5557) 31250))⟩⟩,
    ⟨.relation (.six 6 8 0 1 4 5), [265, 41, 10, 304, 2, 303, 62], ⟨areaIndex (0, 6, 8), true, ((mkRat (165759) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [264, 310, 300, 305, 265, 34, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (2917) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [293, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (297227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [304, 48, 315], ⟨areaIndex (0, 6, 8), false, ((mkRat (91511) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [304, 315, 313], ⟨areaIndex (0, 1, 8), true, ((mkRat (211907) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [303, 11, 313], ⟨areaIndex (0, 4, 8), true, ((mkRat (319857) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 307, 314], ⟨areaIndex (1, 3, 8), true, ((mkRat (538173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 8)), [279, 312, 125], ⟨areaIndex (1, 4, 8), true, ((mkRat (7589) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [28, 34, 310], ⟨areaIndex (3, 4, 8), true, ((mkRat (100887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [45, 17, 311, 315, 317, 319], ⟨areaIndex (1, 6, 8), true, ((mkRat (59697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 17, 311, 315, 318, 320, 321], ⟨areaIndex (4, 6, 8), true, ((mkRat (253479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 6, 8, false⟩, [46, 312, 10, 2, 316, 322, 323], ⟨areaIndex (5, 6, 8), false, ((mkRat (16619) 200000))⟩⟩]⟩, .interval 41 324⟩

def bittt_node_rmmpmmpmmEndInput : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]

def bittt_node_rmmpmmpmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmpmmEndSignData1 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 0).take 8
def bittt_node_rmmpmmpmmEndFacts1 : List SFact := bittt_node_rmmpmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts0
theorem bittt_node_rmmpmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts0 bittt_node_rmmpmmpmmEndSignData1 = some bittt_node_rmmpmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmpmmpmmEndSignData2 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 8).take 8
def bittt_node_rmmpmmpmmEndFacts2 : List SFact := bittt_node_rmmpmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts1
theorem bittt_node_rmmpmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts1 bittt_node_rmmpmmpmmEndSignData2 = some bittt_node_rmmpmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmpmmpmmEndSignData3 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 16).take 8
def bittt_node_rmmpmmpmmEndFacts3 : List SFact := bittt_node_rmmpmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts2
theorem bittt_node_rmmpmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts2 bittt_node_rmmpmmpmmEndSignData3 = some bittt_node_rmmpmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmpmmpmmEndSignData4 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 24).take 8
def bittt_node_rmmpmmpmmEndFacts4 : List SFact := bittt_node_rmmpmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts3
theorem bittt_node_rmmpmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts3 bittt_node_rmmpmmpmmEndSignData4 = some bittt_node_rmmpmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmpmmpmmEndSignData5 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 32).take 8
def bittt_node_rmmpmmpmmEndFacts5 : List SFact := bittt_node_rmmpmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts4
theorem bittt_node_rmmpmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts4 bittt_node_rmmpmmpmmEndSignData5 = some bittt_node_rmmpmmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmpmmpmmEndSignData6 : List SignStep := (bittt_node_rmmpmmpmmEnd.signs.drop 40).take 7
def bittt_node_rmmpmmpmmEndFacts6 : List SFact := bittt_node_rmmpmmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmmEndFacts5
theorem bittt_node_rmmpmmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts5 bittt_node_rmmpmmpmmEndSignData6 = some bittt_node_rmmpmmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts0 bittt_node_rmmpmmpmmEnd.signs = some bittt_node_rmmpmmpmmEndFacts6 := by
  let chunks := bittt_node_rmmpmmpmmEndSignData1 ++ (bittt_node_rmmpmmpmmEndSignData2 ++ (bittt_node_rmmpmmpmmEndSignData3 ++ (bittt_node_rmmpmmpmmEndSignData4 ++ (bittt_node_rmmpmmpmmEndSignData5 ++ (bittt_node_rmmpmmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts0 steps = some bittt_node_rmmpmmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rmmpmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rmmpmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rmmpmmpmmEndSigns4_checked (replaySigns_compose bittt_node_rmmpmmpmmEndSigns5_checked (bittt_node_rmmpmmpmmEndSigns6_checked))))))

theorem bittt_node_rmmpmmpmmEndSeeds0_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds1_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds2_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds3_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds4_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds5_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds6_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds7_checked :
    (listSlice bittt_node_rmmpmmpmmEnd.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndSeeds_checked : bittt_node_rmmpmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmmEndSeeds0_checked, bittt_node_rmmpmmpmmEndSeeds1_checked, bittt_node_rmmpmmpmmEndSeeds2_checked, bittt_node_rmmpmmpmmEndSeeds3_checked, bittt_node_rmmpmmpmmEndSeeds4_checked, bittt_node_rmmpmmpmmEndSeeds5_checked, bittt_node_rmmpmmpmmEndSeeds6_checked, bittt_node_rmmpmmpmmEndSeeds7_checked]

def bittt_node_rmmpmmpmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (279) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (118206629) 125000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨138, false, ((mkRat (217004666107) 250000000000))⟩,
    ⟨148, false, ((mkRat (122903460143) 250000000000))⟩,
    ⟨189, false, ((mkRat (302851848663) 500000000000))⟩,
    ⟨345, false, ((mkRat (173202226849) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (405526417877) 500000000000))⟩,
    ⟨36, false, ((mkRat (157) 250))⟩,
    ⟨145, false, ((mkRat (108211) 500000))⟩,
    ⟨58, false, ((mkRat (255077) 500000))⟩,
    ⟨35, true, ((mkRat (17703) 50000))⟩,
    ⟨36, true, ((mkRat (161403) 1000000))⟩,
    ⟨89, true, ((mkRat (32271) 250000))⟩,
    ⟨134, true, ((mkRat (161403) 1000000))⟩,
    ⟨167, true, ((mkRat (142383) 1000000))⟩,
    ⟨168, true, ((mkRat (142383) 1000000))⟩,
    ⟨147, true, ((mkRat (102577) 1000000))⟩,
    ⟨346, true, ((mkRat (10399) 100000))⟩,
    ⟨39, true, ((mkRat (7257) 50000))⟩,
    ⟨134, true, ((mkRat (94293) 500000))⟩,
    ⟨48, true, ((mkRat (170037) 500000))⟩,
    ⟨145, true, ((mkRat (50861) 500000))⟩,
    ⟨78, true, ((mkRat (15797) 125000))⟩,
    ⟨356, true, ((mkRat (78587) 500000))⟩,
    ⟨47, true, ((mkRat (85687) 250000))⟩,
    ⟨138, true, ((mkRat (12361) 40000))⟩,
    ⟨89, true, ((mkRat (161559) 1000000))⟩,
    ⟨36, true, ((mkRat (28727) 100000))⟩,
    ⟨346, true, ((mkRat (19297) 125000))⟩,
    ⟨179, true, ((mkRat (166893) 1000000))⟩,
    ⟨479, true, ((mkRat (3839) 40000))⟩,
    ⟨139, true, ((mkRat (25177) 200000))⟩,
    ⟨467, true, ((mkRat (139183) 1000000))⟩,
    ⟨189, true, ((mkRat (153437) 1000000))⟩,
    ⟨468, true, ((mkRat (136183) 1000000))⟩,
    ⟨567, true, ((mkRat (96291) 1000000))⟩,
    ⟨569, true, ((mkRat (26593) 250000))⟩,
    ⟨67, true, ((mkRat (122563) 500000))⟩,
    ⟨68, true, ((mkRat (47919) 200000))⟩,
    ⟨689, true, ((mkRat (11777) 100000))⟩,
    ⟨69, true, ((mkRat (6783) 31250))⟩,
    ⟨469, true, ((mkRat (47991) 500000))⟩,
    ⟨479, true, ((mkRat (143301) 1000000))⟩,
    ⟨13, true, ((mkRat (36303) 50000))⟩,
    ⟨14, true, ((mkRat (143861) 500000))⟩,
    ⟨37, true, ((mkRat (16557) 50000))⟩,
    ⟨38, true, ((mkRat (399699) 1000000))⟩,
    ⟨47, true, ((mkRat (477309) 1000000))⟩,
    ⟨48, true, ((mkRat (234389) 500000))⟩,
    ⟨135, true, ((mkRat (171587) 500000))⟩,
    ⟨137, true, ((mkRat (192889) 500000))⟩,
    ⟨138, true, ((mkRat (186161) 500000))⟩,
    ⟨158, true, ((mkRat (328383) 1000000))⟩,
    ⟨347, true, ((mkRat (329301) 1000000))⟩,
    ⟨368, true, ((mkRat (30377) 100000))⟩,
    ⟨459, true, ((mkRat (147677) 500000))⟩,
    ⟨49, true, ((mkRat (210499) 500000))⟩,
    ⟨58, false, ((mkRat (46021) 100000))⟩,
    ⟨145, true, ((mkRat (116277) 1000000))⟩,
    ⟨578, true, ((mkRat (104453) 1000000))⟩,
    ⟨67, false, ((mkRat (133903) 250000))⟩,
    ⟨167, true, ((mkRat (86087) 500000))⟩,
    ⟨168, true, ((mkRat (168419) 1000000))⟩,
    ⟨467, true, ((mkRat (200683) 1000000))⟩,
    ⟨468, true, ((mkRat (179841) 1000000))⟩,
    ⟨35, true, ((mkRat (361469) 1000000))⟩,
    ⟨57, true, ((mkRat (27069) 100000))⟩,
    ⟨58, true, ((mkRat (268719) 1000000))⟩,
    ⟨59, true, ((mkRat (257677) 1000000))⟩,
    ⟨135, false, ((mkRat (61777) 125000))⟩,
    ⟨157, false, ((mkRat (514093) 1000000))⟩,
    ⟨158, false, ((mkRat (7077) 15625))⟩,
    ⟨358, true, ((mkRat (167721) 500000))⟩,
    ⟨359, true, ((mkRat (23133) 200000))⟩,
    ⟨458, false, ((mkRat (557857) 1000000))⟩,
    ⟨567, false, ((mkRat (50471) 250000))⟩,
    ⟨579, true, ((mkRat (121701) 1000000))⟩,
    ⟨145, true, ((mkRat (116909) 1000000))⟩,
    ⟨36, true, ((mkRat (80903) 250000))⟩,
    ⟨68, false, ((mkRat (86947) 200000))⟩,
    ⟨678, true, ((mkRat (98197) 1000000))⟩,
    ⟨149, true, ((mkRat (8319) 62500))⟩,
    ⟨189, true, ((mkRat (19211) 100000))⟩,
    ⟨489, true, ((mkRat (156247) 1000000))⟩,
    ⟨589, true, ((mkRat (18619) 125000))⟩,
    ⟨689, true, ((mkRat (6863) 50000))⟩,
    ⟨159, false, ((mkRat (43013) 100000))⟩,
    ⟨469, true, ((mkRat (17979) 125000))⟩,
    ⟨19, false, ((mkRat (875769) 1000000))⟩,
    ⟨67, true, ((mkRat (296589) 1000000))⟩,
    ⟨68, true, ((mkRat (242421) 1000000))⟩,
    ⟨69, true, ((mkRat (153313) 500000))⟩,
    ⟨167, false, ((mkRat (7097) 25000))⟩,
    ⟨168, false, ((mkRat (16683) 62500))⟩,
    ⟨679, true, ((mkRat (29711) 250000))⟩,
    ⟨169, true, ((mkRat (103287) 1000000))⟩,
    ⟨39, true, ((mkRat (160823) 1000000))⟩,
    ⟨36, true, ((mkRat (223647) 500000))⟩,
    ⟨13, true, ((mkRat (409647) 500000))⟩,
    ⟨14, true, ((mkRat (302909) 1000000))⟩,
    ⟨17, true, ((mkRat (747763) 1000000))⟩,
    ⟨38, true, ((mkRat (207691) 500000))⟩,
    ⟨47, true, ((mkRat (9223) 15625))⟩,
    ⟨48, true, ((mkRat (257631) 500000))⟩,
    ⟨49, true, ((mkRat (271729) 500000))⟩,
    ⟨138, true, ((mkRat (82199) 200000))⟩,
    ⟨158, true, ((mkRat (354419) 1000000))⟩,
    ⟨348, true, ((mkRat (342247) 1000000))⟩,
    ⟨358, true, ((mkRat (357617) 1000000))⟩,
    ⟨367, true, ((mkRat (76211) 250000))⟩,
    ⟨368, true, ((mkRat (16163) 50000))⟩,
    ⟨457, true, ((mkRat (194987) 500000))⟩,
    ⟨458, true, ((mkRat (365841) 1000000))⟩,
    ⟨35, true, ((mkRat (76603) 200000))⟩,
    ⟨59, true, ((mkRat (285977) 1000000))⟩,
    ⟨138, false, ((mkRat (362699) 500000))⟩,
    ⟨147, true, ((mkRat (22153) 200000))⟩,
    ⟨39, true, ((mkRat (177123) 1000000))⟩,
    ⟨145, true, ((mkRat (145551) 1000000))⟩,
    ⟨58, true, ((mkRat (309507) 1000000))⟩,
    ⟨367, false, ((mkRat (270061) 500000))⟩,
    ⟨168, true, ((mkRat (179513) 1000000))⟩,
    ⟨368, false, ((mkRat (520021) 1000000))⟩,
    ⟨156, true, ((mkRat (49043) 500000))⟩,
    ⟨78, true, ((mkRat (35557) 250000))⟩,
    ⟨178, true, ((mkRat (47073) 500000))⟩,
    ⟨167, true, ((mkRat (18471) 100000))⟩,
    ⟨168, true, ((mkRat (92833) 500000))⟩,
    ⟨134, true, ((mkRat (14351) 62500))⟩,
    ⟨468, true, ((mkRat (18939) 100000))⟩,
    ⟨348, false, ((mkRat (319121) 500000))⟩,
    ⟨89, true, ((mkRat (101987) 500000))⟩,
    ⟨179, true, ((mkRat (182209) 1000000))⟩,
    ⟨479, true, ((mkRat (72577) 500000))⟩,
    ⟨139, true, ((mkRat (66089) 500000))⟩,
    ⟨345, true, ((mkRat (112909) 250000))⟩,
    ⟨189, true, ((mkRat (97571) 500000))⟩,
    ⟨589, true, ((mkRat (9807) 62500))⟩,
    ⟨567, true, ((mkRat (104571) 1000000))⟩,
    ⟨569, true, ((mkRat (1819) 15625))⟩,
    ⟨356, true, ((mkRat (3593) 20000))⟩,
    ⟨489, true, ((mkRat (20417) 125000))⟩,
    ⟨36, true, ((mkRat (226033) 500000))⟩,
    ⟨358, false, ((mkRat (643227) 1000000))⟩,
    ⟨67, true, ((mkRat (344101) 1000000))⟩,
    ⟨69, true, ((mkRat (38717) 125000))⟩,
    ⟨467, true, ((mkRat (101111) 500000))⟩,
    ⟨68, true, ((mkRat (72833) 250000))⟩,
    ⟨689, true, ((mkRat (69249) 500000))⟩,
    ⟨469, true, ((mkRat (75919) 500000))⟩,
    ⟨179, true, ((mkRat (189243) 1000000))⟩,
    ⟨479, true, ((mkRat (45737) 250000))⟩,
    ⟨189, true, ((mkRat (26331) 125000))⟩,
    ⟨13, true, ((mkRat (412033) 500000))⟩,
    ⟨14, true, ((mkRat (331551) 1000000))⟩,
    ⟨16, true, ((mkRat (142043) 500000))⟩,
    ⟨17, true, ((mkRat (812897) 1000000))⟩,
    ⟨18, true, ((mkRat (190271) 250000))⟩,
    ⟨69, false, ((mkRat (122099) 250000))⟩,
    ⟨19, true, ((mkRat (697109) 1000000))⟩,
    ⟨37, false, ((mkRat (824021) 1000000))⟩,
    ⟨38, false, ((mkRat (856689) 1000000))⟩,
    ⟨37, true, ((mkRat (363123) 1000000))⟩,
    ⟨38, true, ((mkRat (474097) 1000000))⟩,
    ⟨47, true, ((mkRat (639323) 1000000))⟩,
    ⟨48, true, ((mkRat (286861) 500000))⟩,
    ⟨49, true, ((mkRat (277287) 500000))⟩,
    ⟨135, true, ((mkRat (23171) 62500))⟩,
    ⟨137, false, ((mkRat (365501) 500000))⟩,
    ⟨138, false, ((mkRat (693949) 1000000))⟩,
    ⟨137, true, ((mkRat (414421) 1000000))⟩,
    ⟨138, true, ((mkRat (217913) 500000))⟩,
    ⟨189, false, ((mkRat (468771) 1000000))⟩,
    ⟨168, false, ((mkRat (130921) 500000))⟩,
    ⟨158, true, ((mkRat (23547) 62500))⟩,
    ⟨347, true, ((mkRat (92237) 250000))⟩,
    ⟨348, true, ((mkRat (43667) 125000))⟩,
    ⟨458, true, ((mkRat (37539) 100000))⟩,
    ⟨459, true, ((mkRat (180627) 500000))⟩,
    ⟨689, true, ((mkRat (30449) 200000))⟩,
    ⟨189, true, ((mkRat (218343) 1000000))⟩,
    ⟨357, false, ((mkRat (8897) 12500))⟩,
    ⟨67, false, ((mkRat (129939) 250000))⟩,
    ⟨167, true, ((mkRat (19333) 100000))⟩,
    ⟨168, true, ((mkRat (6081) 31250))⟩,
    ⟨467, true, ((mkRat (233267) 1000000))⟩,
    ⟨468, true, ((mkRat (6579) 31250))⟩,
    ⟨35, true, ((mkRat (192059) 500000))⟩,
    ⟨57, true, ((mkRat (335609) 1000000))⟩,
    ⟨59, true, ((mkRat (57853) 200000))⟩,
    ⟨135, false, ((mkRat (242367) 500000))⟩,
    ⟨157, false, ((mkRat (2561) 5000))⟩,
    ⟨359, true, ((mkRat (414) 3125))⟩,
    ⟨567, false, ((mkRat (180937) 1000000))⟩,
    ⟨579, true, ((mkRat (34007) 250000))⟩,
    ⟨589, true, ((mkRat (95373) 500000))⟩,
    ⟨58, false, ((mkRat (206201) 500000))⟩,
    ⟨145, true, ((mkRat (151403) 1000000))⟩,
    ⟨68, false, ((mkRat (100869) 250000))⟩,
    ⟨146, true, ((mkRat (20617) 200000))⟩,
    ⟨489, true, ((mkRat (35237) 200000))⟩,
    ⟨149, true, ((mkRat (2366) 15625))⟩,
    ⟨469, true, ((mkRat (166119) 1000000))⟩,
    ⟨39, true, ((mkRat (10037) 50000))⟩,
    ⟨36, true, ((mkRat (246969) 500000))⟩,
    ⟨67, true, ((mkRat (363019) 1000000))⟩,
    ⟨69, true, ((mkRat (341873) 1000000))⟩,
    ⟨167, false, ((mkRat (6893) 25000))⟩,
    ⟨169, true, ((mkRat (13659) 125000))⟩,
    ⟨489, true, ((mkRat (178887) 1000000))⟩,
    ⟨13, true, ((mkRat (54439) 62500))⟩,
    ⟨14, true, ((mkRat (337403) 1000000))⟩,
    ⟨17, true, ((mkRat (168087) 200000))⟩,
    ⟨18, true, ((mkRat (779259) 1000000))⟩,
    ⟨19, true, ((mkRat (735231) 1000000))⟩,
    ⟨37, true, ((mkRat (19337) 50000))⟩,
    ⟨38, true, ((mkRat (248857) 500000))⟩,
    ⟨48, true, ((mkRat (29743) 50000))⟩,
    ⟨138, true, ((mkRat (443521) 1000000))⟩,
    ⟨157, true, ((mkRat (395987) 1000000))⟩,
    ⟨158, true, ((mkRat (192839) 500000))⟩,
    ⟨348, true, ((mkRat (364887) 1000000))⟩,
    ⟨358, true, ((mkRat (208113) 500000))⟩,
    ⟨368, true, ((mkRat (67649) 200000))⟩,
    ⟨457, true, ((mkRat (215419) 500000))⟩,
    ⟨458, true, ((mkRat (24783) 62500))⟩,
    ⟨459, true, ((mkRat (75107) 200000))⟩,
    ⟨35, true, ((mkRat (39497) 100000))⟩,
    ⟨48, false, ((mkRat (811223) 1000000))⟩,
    ⟨134, true, ((mkRat (130731) 500000))⟩,
    ⟨137, false, ((mkRat (347711) 500000))⟩,
    ⟨168, true, ((mkRat (198469) 1000000))⟩,
    ⟨138, false, ((mkRat (333299) 500000))⟩,
    ⟨147, true, ((mkRat (12461) 100000))⟩,
    ⟨138, true, ((mkRat (225933) 500000))⟩,
    ⟨139, true, ((mkRat (26931) 200000))⟩,
    ⟨39, true, ((mkRat (11103) 50000))⟩,
    ⟨57, true, ((mkRat (355299) 1000000))⟩,
    ⟨58, true, ((mkRat (168063) 500000))⟩,
    ⟨156, true, ((mkRat (111227) 1000000))⟩,
    ⟨78, true, ((mkRat (164749) 1000000))⟩,
    ⟨178, true, ((mkRat (25627) 250000))⟩,
    ⟨78, true, ((mkRat (37051) 200000))⟩,
    ⟨178, true, ((mkRat (110573) 1000000))⟩,
    ⟨78, true, ((mkRat (202711) 1000000))⟩,
    ⟨168, true, ((mkRat (42663) 200000))⟩,
    ⟨134, true, ((mkRat (273253) 1000000))⟩,
    ⟨146, true, ((mkRat (14569) 125000))⟩,
    ⟨147, true, ((mkRat (12603) 100000))⟩,
    ⟨468, true, ((mkRat (53799) 250000))⟩,
    ⟨168, true, ((mkRat (218883) 1000000))⟩,
    ⟨89, true, ((mkRat (62497) 250000))⟩,
    ⟨479, true, ((mkRat (193753) 1000000))⟩,
    ⟨139, true, ((mkRat (153473) 1000000))⟩,
    ⟨189, true, ((mkRat (130287) 500000))⟩,
    ⟨569, true, ((mkRat (136501) 1000000))⟩,
    ⟨489, true, ((mkRat (54387) 250000))⟩,
    ⟨36, true, ((mkRat (50893) 100000))⟩,
    ⟨145, true, ((mkRat (5557) 31250))⟩,
    ⟨68, true, ((mkRat (165759) 500000))⟩,
    ⟨189, true, ((mkRat (2917) 10000))⟩,
    ⟨16, true, ((mkRat (297227) 1000000))⟩,
    ⟨68, false, ((mkRat (91511) 250000))⟩,
    ⟨18, true, ((mkRat (211907) 250000))⟩,
    ⟨48, true, ((mkRat (319857) 500000))⟩,
    ⟨138, true, ((mkRat (538173) 1000000))⟩,
    ⟨148, true, ((mkRat (7589) 62500))⟩,
    ⟨348, true, ((mkRat (100887) 250000))⟩,
    ⟨168, true, ((mkRat (59697) 250000))⟩,
    ⟨468, true, ((mkRat (253479) 1000000))⟩,
    ⟨568, false, ((mkRat (16619) 200000))⟩]
theorem bittt_node_rmmpmmpmmEndRecords_eq : bittt_node_rmmpmmpmmEndRecords = bittt_node_rmmpmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmpmmEndArea0_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea1_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea2_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea3_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea4_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea5_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea6_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea7_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea8_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea9_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea10_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea11_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea12_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea13_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea14_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea15_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea16_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea17_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea18_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea19_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea20_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea21_checked :
    bittt_node_rmmpmmpmmEnd.area.checkSlice .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 bittt_node_rmmpmmpmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmmEndArea_checked :
    bittt_node_rmmpmmpmmEnd.area.check .bittt bittt_node_rmmpmmpmmEndInput bittt_node_rmmpmmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12)] bittt_node_rmmpmmpmmEndRecords_eq (by decide +kernel) bittt_node_rmmpmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmmEndArea0_checked, bittt_node_rmmpmmpmmEndArea1_checked, bittt_node_rmmpmmpmmEndArea2_checked, bittt_node_rmmpmmpmmEndArea3_checked, bittt_node_rmmpmmpmmEndArea4_checked, bittt_node_rmmpmmpmmEndArea5_checked, bittt_node_rmmpmmpmmEndArea6_checked, bittt_node_rmmpmmpmmEndArea7_checked, bittt_node_rmmpmmpmmEndArea8_checked, bittt_node_rmmpmmpmmEndArea9_checked, bittt_node_rmmpmmpmmEndArea10_checked, bittt_node_rmmpmmpmmEndArea11_checked, bittt_node_rmmpmmpmmEndArea12_checked, bittt_node_rmmpmmpmmEndArea13_checked, bittt_node_rmmpmmpmmEndArea14_checked, bittt_node_rmmpmmpmmEndArea15_checked, bittt_node_rmmpmmpmmEndArea16_checked, bittt_node_rmmpmmpmmEndArea17_checked, bittt_node_rmmpmmpmmEndArea18_checked, bittt_node_rmmpmmpmmEndArea19_checked, bittt_node_rmmpmmpmmEndArea20_checked, bittt_node_rmmpmmpmmEndArea21_checked]

theorem bittt_node_rmmpmmpmmEnd_checked : bittt_node_rmmpmmpmmEnd.check .bittt bittt_node_rmmpmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmpmmpmmEndSigns_checked bittt_node_rmmpmmpmmEndArea_checked
  rw [← bittt_node_rmmpmmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rmmpmmpmm : Branch :=
  .area bittt_node_rmmpmmpmmEnd

theorem bittt_node_rmmpmmpmm_checked : bittt_node_rmmpmmpmm.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpmmpmmEnd.check .bittt bittt_node_rmmpmmpmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
