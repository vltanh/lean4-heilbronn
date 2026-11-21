module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1805795929) 22675000000)),
    .box (0, 3, 9) true ((mkRat (-4344833973) 56687500000)),
    .box (0, 4, 6) false ((mkRat (70844112) 1771484375)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 3, ((0, 3, 6), true)⟩ 2 3 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), true),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨6, 0, 1, 4, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨7, 0, 2, 3, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), true),
    .capacity ⟨(0, 8, 9), [5], 6, ((0, 6, 8), true)⟩ true ((mkRat (9204968149) 15625000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (11568029729) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 6) false .box, ((mkRat (907) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (426504237) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (481102307) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (9204968149) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 4, 8) 5), [59, 8, 14], ⟨areaIndex (4, 5, 8), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [59, 45, 19], ⟨areaIndex (0, 4, 9), false, ((mkRat (113511) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [61, 33, 44], ⟨areaIndex (3, 7, 9), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [62, 33, 45], ⟨areaIndex (3, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 15, 7, 14, 60], ⟨areaIndex (0, 3, 5), true, ((mkRat (96) 625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 11, 14, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (62119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (11919) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [33, 9, 44, 5, 64], ⟨areaIndex (3, 4, 7), true, ((mkRat (62761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [33, 10, 45, 5, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (62761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [33, 10, 45, 5, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 6, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (126423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 18, 44, 7, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 64, 33, 18, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (30921) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [33, 19, 45, 7, 64], ⟨areaIndex (3, 8, 9), true, ((mkRat (39859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [66, 64, 33, 19, 7], ⟨areaIndex (4, 8, 9), false, ((mkRat (154603) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [31, 16, 34, 10, 32, 14, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (51487) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [41, 19, 44, 16, 42, 73, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (118937) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [69, 3, 5, 21, 0, 25, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (104323) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 4 8 9), [45, 4, 19, 28, 72, 30, 59], ⟨areaIndex (2, 7, 9), true, ((mkRat (32417) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [13, 33, 18, 31, 15, 70, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (116683) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 19, 31, 15, 71, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (116683) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [68, 38, 14, 32, 10, 34, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (26481) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [70, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (189657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [45, 59, 72], ⟨areaIndex (0, 8, 9), false, ((mkRat (266991) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [13, 15, 82], ⟨areaIndex (0, 7, 9), true, ((mkRat (302683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 83], ⟨areaIndex (0, 8, 9), true, ((mkRat (302683) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [29, 81, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (78917) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 34, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (144487) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 74, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 76, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (77059) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 79], ⟨areaIndex (4, 6, 7), true, ((mkRat (304937) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 3, 7, 8, 9) true)) ⟨areaIndex (0, 3, 9), areaIndex (0, 8, 9), areaIndex (0, 3, 8), (mkRat (1023) 1000)⟩, [7, 86], ⟨areaIndex (0, 3, 8), true, ((mkRat (82937) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [50, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (831) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [57, 37, 15, 67, 5, 72], ⟨areaIndex (0, 4, 5), true, ((mkRat (63607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [57, 37, 15, 67, 0, 69, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (25913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 8, true⟩, [57, 37, 15, 67, 10, 92, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (321441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [57, 37, 15, 67, 87, 74], ⟨areaIndex (5, 7, 9), true, ((mkRat (120729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 8, 9, false⟩, [57, 37, 15, 67, 88, 76], ⟨areaIndex (5, 8, 9), true, ((mkRat (120729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [57, 39, 17, 84, 73, 40, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (96643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 2, true⟩, [58, 44, 87, 72, 52, 53], ⟨areaIndex (0, 2, 9), false, ((mkRat (878969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [59, 98, 14, 96, 49, 51], ⟨areaIndex (0, 1, 5), false, ((mkRat (121217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 98, 14, 96, 9, 73], ⟨areaIndex (0, 5, 7), true, ((mkRat (97603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 88, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (430361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 88, 72, 4, 89, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (22143) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 88, 72, 85, 91, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (105493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [86, 100, 15, 14, 94, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (178647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [86, 100, 15, 14, 10, 72], ⟨areaIndex (0, 4, 5), true, ((mkRat (77769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [86, 100, 15, 14, 54, 92, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (35171) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [86, 100, 15, 14, 58, 43, 75], ⟨areaIndex (4, 5, 7), false, ((mkRat (6647) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [86, 100, 15, 14, 59, 77], ⟨areaIndex (4, 5, 8), false, ((mkRat (592163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, false⟩, [110, 78, 34, 32, 48, 49, 103], ⟨areaIndex (0, 1, 6), false, ((mkRat (816109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [110, 78, 34, 32, 5, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (21003) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [110, 78, 34, 32, 91, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (13723) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [110, 78, 34, 32, 92, 36], ⟨areaIndex (3, 6, 8), true, ((mkRat (13723) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [110, 78, 34, 32, 61, 111], ⟨areaIndex (4, 6, 7), false, ((mkRat (294519) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [61, 44, 107, 33, 54, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (841067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [112, 100, 45, 95, 93, 46, 101], ⟨areaIndex (6, 7, 9), true, ((mkRat (8553) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [117, 119, 44, 42, 59, 16, 73], ⟨areaIndex (0, 8, 9), false, ((mkRat (530561) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [80, 3, 109], ⟨areaIndex (0, 2, 4), true, ((mkRat (352861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [116, 114, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (46351) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [104, 15, 99], ⟨areaIndex (0, 7, 9), true, ((mkRat (77833) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [14, 15, 100], ⟨areaIndex (0, 8, 9), true, ((mkRat (306729) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 106, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (45393) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 107, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (198493) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 115, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (36973) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 119], ⟨areaIndex (4, 6, 7), true, ((mkRat (10089) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 121, 85, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (132611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 121, 122, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (19709) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [122, 15, 7, 14, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (93323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [9, 14, 109, 73, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (50969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 120], ⟨areaIndex (0, 4, 5), true, ((mkRat (156541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 131, 34, 5, 110], ⟨areaIndex (0, 3, 6), true, ((mkRat (84673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [126, 34, 32, 127, 110], ⟨areaIndex (3, 6, 7), true, ((mkRat (114489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 121, 105], ⟨areaIndex (1, 2, 4), true, ((mkRat (96349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (201199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 122, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (138351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [33, 123, 44, 7, 105], ⟨areaIndex (3, 7, 9), true, ((mkRat (217249) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [136, 14, 97, 130, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (106479) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [90, 16, 34, 10, 32, 14, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (103937) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [128, 124, 44, 16, 42, 138, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (145927) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [132, 33, 123, 90, 15, 126, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (34389) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 124, 90, 15, 92, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [122, 44, 124, 126, 7, 43, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (229467) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [140, 3, 133], ⟨areaIndex (0, 2, 4), true, ((mkRat (17801) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [126, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (136419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [92, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (397309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [141, 133, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (176739) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [59, 133, 14], ⟨areaIndex (4, 5, 8), false, ((mkRat (576503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 144], ⟨areaIndex (0, 8, 9), true, ((mkRat (320279) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 34, 141], ⟨areaIndex (3, 4, 5), true, ((mkRat (289937) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 139, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (403249) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 145, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (415467) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 135, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (300489) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 95, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (165577) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 142], ⟨areaIndex (4, 6, 7), true, ((mkRat (331927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [113, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (52543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 149, 134, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (804109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 131, 0, 137, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (104963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [118, 39, 17, 134, 138, 40, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (49007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 156, 14, 133, 9, 138], ⟨areaIndex (0, 5, 7), true, ((mkRat (3261) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [59, 156, 14, 133, 58, 43], ⟨areaIndex (4, 5, 7), false, ((mkRat (653907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 151, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (82553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 151, 72, 129, 125, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (202201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 151, 72, 147, 153, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (116769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [120, 144, 15, 14, 54, 154, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (138671) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [167, 141, 34, 32, 153, 155], ⟨areaIndex (3, 6, 7), true, ((mkRat (11799) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [167, 141, 34, 32, 61, 163], ⟨areaIndex (4, 6, 7), false, ((mkRat (585389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 6, 7, false⟩, [150, 144, 45, 158, 157, 46, 161], ⟨areaIndex (6, 7, 9), true, ((mkRat (37391) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [169, 170, 44, 42, 59, 16, 138], ⟨areaIndex (0, 8, 9), false, ((mkRat (65853) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [162, 15, 143], ⟨areaIndex (0, 7, 9), true, ((mkRat (83727) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 165, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (388201) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 166, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (209769) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 168, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (30399) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [44, 42, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (83891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 146, 147, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (10193) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 146, 148, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (207789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [148, 15, 7, 14, 171], ⟨areaIndex (0, 3, 5), true, ((mkRat (24081) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 171], ⟨areaIndex (0, 4, 5), true, ((mkRat (157651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 179, 34, 5, 167], ⟨areaIndex (0, 3, 6), true, ((mkRat (172811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [174, 34, 32, 175, 167], ⟨areaIndex (3, 6, 7), true, ((mkRat (30327) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 146, 164], ⟨areaIndex (1, 2, 4), true, ((mkRat (6323) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 164], ⟨areaIndex (1, 3, 4), true, ((mkRat (13111) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 148, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (28359) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [183, 14, 160, 178, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (108553) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [152, 16, 34, 10, 32, 14, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (10403) 100000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [176, 151, 44, 16, 42, 185, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (156541) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [162, 33, 172, 152, 15, 174, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (18387) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 151, 152, 15, 154, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (14137) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 174, 151, 147, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (123509) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [186, 3, 180], ⟨areaIndex (0, 2, 4), true, ((mkRat (89801) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [174, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (29539) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [154, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (427481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [187, 180, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (354681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 190], ⟨areaIndex (0, 8, 9), true, ((mkRat (32737) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 34, 187], ⟨areaIndex (3, 4, 5), true, ((mkRat (29003) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 191, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (216509) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 182, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (76827) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 158, 190], ⟨areaIndex (4, 5, 8), true, ((mkRat (5304) 15625))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 188], ⟨areaIndex (4, 6, 7), true, ((mkRat (342541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [159, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (52633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 195, 181, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (40101) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 179, 0, 184, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (13239) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 200, 14, 180, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (98397) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 200, 14, 180, 9, 185], ⟨areaIndex (0, 5, 7), true, ((mkRat (21039) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [59, 200, 14, 180, 58, 43], ⟨areaIndex (4, 5, 7), false, ((mkRat (652489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 196, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (202837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 196, 72, 177, 173, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (108941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 196, 72, 193, 174, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (61299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [171, 190, 15, 14, 54, 198, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (68561) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [211, 187, 34, 32, 54, 205], ⟨areaIndex (0, 4, 6), false, ((mkRat (360953) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [211, 187, 34, 32, 174, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (123241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [211, 187, 34, 32, 61, 207], ⟨areaIndex (4, 6, 7), false, ((mkRat (145919) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [214, 188, 44, 42, 59, 16, 185], ⟨areaIndex (0, 8, 9), false, ((mkRat (525397) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [206, 15, 189], ⟨areaIndex (0, 7, 9), true, ((mkRat (345291) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 209, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (201941) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 210, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (107799) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 213, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (309241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 192, 193, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (21517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 192, 194, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (219997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [194, 15, 7, 14, 215], ⟨areaIndex (0, 3, 5), true, ((mkRat (12407) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 215], ⟨areaIndex (0, 4, 5), true, ((mkRat (494) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 218, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (142897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 222, 34, 5, 211], ⟨areaIndex (0, 3, 6), true, ((mkRat (175757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [218, 34, 32, 219, 211], ⟨areaIndex (3, 6, 7), true, ((mkRat (62773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 192, 208], ⟨areaIndex (1, 2, 4), true, ((mkRat (51833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 208], ⟨areaIndex (1, 3, 4), true, ((mkRat (213443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 194, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (29143) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 208, 33, 216, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (263403) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [227, 14, 204, 221, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (22101) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [197, 16, 34, 10, 32, 14, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (104039) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [201, 196, 44, 16, 42, 229, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (40657) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [206, 33, 216, 197, 15, 218, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (75669) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 196, 197, 15, 198, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (145121) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 218, 196, 193, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (4004) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [231, 3, 223], ⟨areaIndex (0, 2, 4), true, ((mkRat (72317) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [218, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (38381) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [198, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (55629) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [232, 223, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (355119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 235], ⟨areaIndex (0, 8, 9), true, ((mkRat (331121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 34, 232], ⟨areaIndex (3, 4, 5), true, ((mkRat (290039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 236, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (27641) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 226, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (155773) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 202, 235], ⟨areaIndex (4, 5, 8), true, ((mkRat (343387) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 233], ⟨areaIndex (4, 6, 7), true, ((mkRat (87157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [203, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (52649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 240, 225, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (200061) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 222, 0, 228, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (106317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [212, 232, 12, 223, 2, 224, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (24857) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 245, 14, 223, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (389657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 245, 14, 223, 9, 229], ⟨areaIndex (0, 5, 7), true, ((mkRat (106019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 245, 14, 223, 220, 217, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (160897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 241, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (401923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 241, 72, 220, 217, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (226527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 241, 72, 238, 218, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (50533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [215, 235, 15, 14, 54, 243, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (10913) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [215, 235, 15, 14, 58, 43, 230], ⟨areaIndex (4, 5, 7), false, ((mkRat (65173) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [257, 232, 34, 32, 54, 251], ⟨areaIndex (0, 4, 6), false, ((mkRat (143967) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [257, 232, 34, 32, 218, 244], ⟨areaIndex (3, 6, 7), true, ((mkRat (1978) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [257, 232, 34, 32, 61, 258], ⟨areaIndex (4, 6, 7), false, ((mkRat (582859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 256, 33, 250, 231, 253], ⟨areaIndex (2, 5, 9), true, ((mkRat (27831) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [261, 233, 44, 42, 59, 16, 229], ⟨areaIndex (0, 8, 9), false, ((mkRat (524351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [262, 3, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (74331) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [252, 15, 234], ⟨areaIndex (0, 7, 9), true, ((mkRat (350357) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 255, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (412527) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 256, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (87733) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 260, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (19537) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 237, 238, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (177097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 237, 239, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (9097) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [270, 15, 264, 14, 263], ⟨areaIndex (0, 2, 5), true, ((mkRat (9307) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [239, 15, 7, 14, 263], ⟨areaIndex (0, 3, 5), true, ((mkRat (202021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 263], ⟨areaIndex (0, 4, 5), true, ((mkRat (31679) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 267, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (71869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 272, 34, 5, 257], ⟨areaIndex (0, 3, 6), true, ((mkRat (177269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [267, 34, 32, 268, 257], ⟨areaIndex (3, 6, 7), true, ((mkRat (128043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 237, 254], ⟨areaIndex (1, 2, 4), true, ((mkRat (21037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 254], ⟨areaIndex (1, 3, 4), true, ((mkRat (43087) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 239, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (29599) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 254, 33, 265, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (259861) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 273, 250, 0, 21, 5, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (25479) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [277, 14, 249, 270, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (55831) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [242, 16, 34, 10, 32, 14, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (2601) 25000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [246, 241, 44, 16, 42, 279, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (1043) 6250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [243, 1, 10, 281, 239, 249, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (80281) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [252, 33, 265, 242, 15, 267, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (153601) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 241, 242, 15, 243, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (9193) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 267, 241, 238, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (130817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [281, 272, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (396937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [285, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (173281) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [262, 271, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (148697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [267, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (314517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [243, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (45427) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [283, 273, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (71087) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 287], ⟨areaIndex (0, 8, 9), true, ((mkRat (10409) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 34, 283], ⟨areaIndex (3, 4, 5), true, ((mkRat (7251) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 288, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (223817) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 276, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (314043) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 247, 287], ⟨areaIndex (4, 5, 8), true, ((mkRat (172693) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 284], ⟨areaIndex (4, 6, 7), true, ((mkRat (4411) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [248, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (4213) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 294, 275, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (799333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 272, 0, 278, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (53269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [259, 283, 12, 273, 2, 274, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (19911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 299, 14, 273, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (193829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 299, 14, 273, 9, 279], ⟨areaIndex (0, 5, 7), true, ((mkRat (6657) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 299, 14, 273, 269, 266, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (20517) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 295, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (99989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 295, 72, 269, 266, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (231311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 295, 72, 292, 267, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (257323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [263, 287, 15, 14, 270, 291], ⟨areaIndex (0, 2, 5), true, ((mkRat (93083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [263, 287, 15, 14, 54, 297, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (543807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [263, 287, 15, 14, 58, 43, 280], ⟨areaIndex (4, 5, 7), false, ((mkRat (650483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [312, 283, 34, 32, 54, 305], ⟨areaIndex (0, 4, 6), false, ((mkRat (718573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [312, 283, 34, 32, 267, 298], ⟨areaIndex (3, 6, 7), true, ((mkRat (5149) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [312, 283, 34, 32, 61, 313], ⟨areaIndex (4, 6, 7), false, ((mkRat (145549) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 310, 33, 304, 282, 307], ⟨areaIndex (2, 5, 9), true, ((mkRat (56149) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [62, 45, 288, 33, 289, 0, 290], ⟨areaIndex (0, 1, 9), true, ((mkRat (41359) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [316, 284, 44, 42, 59, 16, 279], ⟨areaIndex (0, 8, 9), false, ((mkRat (523643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [282, 311, 273], ⟨areaIndex (0, 2, 4), true, ((mkRat (18157) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [317, 311, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (298381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [306, 15, 286], ⟨areaIndex (0, 7, 9), true, ((mkRat (353113) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 309, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (417311) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 310, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (443323) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 315, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (12589) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 320, 292, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (36063) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 320, 293, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (231507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [327, 15, 321, 14, 319], ⟨areaIndex (0, 2, 5), true, ((mkRat (94109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [293, 15, 7, 14, 319], ⟨areaIndex (0, 3, 5), true, ((mkRat (101967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 319], ⟨areaIndex (0, 4, 5), true, ((mkRat (158609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 324, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (144263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 329, 34, 5, 312], ⟨areaIndex (0, 3, 6), true, ((mkRat (178197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [324, 34, 32, 325, 312], ⟨areaIndex (3, 6, 7), true, ((mkRat (64819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 320, 308], ⟨areaIndex (1, 2, 4), true, ((mkRat (6629) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 308], ⟨areaIndex (1, 3, 4), true, ((mkRat (108247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 293, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (37299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 308, 33, 322, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (25799) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [334, 14, 303, 327, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (7019) 62500))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [300, 295, 44, 16, 42, 336, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (4239) 25000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 304, 318, 21, 7, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (51003) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [297, 1, 10, 340, 293, 303, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (81111) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [306, 33, 322, 296, 15, 324, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (154891) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 295, 296, 15, 297, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (148169) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 324, 295, 292, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (52973) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [340, 329, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (19947) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [341, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (174111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [317, 328, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (299407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [324, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (12767) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [297, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (7182) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [283, 330, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (355649) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 343], ⟨areaIndex (0, 8, 9), true, ((mkRat (334169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 344, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (90173) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 333, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (157819) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 301, 343], ⟨areaIndex (4, 5, 8), true, ((mkRat (173247) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 339], ⟨areaIndex (4, 6, 7), true, ((mkRat (8889) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [302, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (105339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 350, 332, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (798773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 329, 0, 335, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (21331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [314, 283, 12, 330, 2, 331, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (49817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 354, 14, 330, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (7731) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 354, 14, 330, 9, 336], ⟨areaIndex (0, 5, 7), true, ((mkRat (106781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 354, 14, 330, 326, 323, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (166137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 351, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (3191) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 351, 72, 326, 323, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (234027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 351, 72, 348, 324, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (32523) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [319, 343, 15, 14, 327, 347], ⟨areaIndex (0, 2, 5), true, ((mkRat (94291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [319, 343, 15, 14, 54, 352, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (135657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [319, 343, 15, 14, 58, 43, 337], ⟨areaIndex (4, 5, 7), false, ((mkRat (649729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [367, 283, 34, 32, 54, 360], ⟨areaIndex (0, 4, 6), false, ((mkRat (71779) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [367, 283, 34, 32, 324, 353], ⟨areaIndex (3, 6, 7), true, ((mkRat (32519) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [367, 283, 34, 32, 61, 368], ⟨areaIndex (4, 6, 7), false, ((mkRat (36361) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 365, 33, 359, 338, 362], ⟨areaIndex (2, 5, 9), true, ((mkRat (1411) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [62, 45, 344, 33, 345, 0, 346], ⟨areaIndex (0, 1, 9), true, ((mkRat (20739) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [371, 339, 44, 42, 59, 16, 336], ⟨areaIndex (0, 8, 9), false, ((mkRat (16351) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [338, 366, 330], ⟨areaIndex (0, 2, 4), true, ((mkRat (91301) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [372, 366, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (300171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [361, 15, 342], ⟨areaIndex (0, 7, 9), true, ((mkRat (22167) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 364, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (420027) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 365, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (55773) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 370, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (79019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 375, 348, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (91343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 375, 349, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (117217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [382, 15, 376, 14, 374], ⟨areaIndex (0, 2, 5), true, ((mkRat (95021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [349, 15, 7, 14, 374], ⟨areaIndex (0, 3, 5), true, ((mkRat (205051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 374], ⟨areaIndex (0, 4, 5), true, ((mkRat (79367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 379, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (28917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 384, 34, 5, 367], ⟨areaIndex (0, 3, 6), true, ((mkRat (22347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [379, 34, 32, 380, 367], ⟨areaIndex (3, 6, 7), true, ((mkRat (65321) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 375, 363], ⟨areaIndex (1, 2, 4), true, ((mkRat (6677) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 363], ⟨areaIndex (1, 3, 4), true, ((mkRat (217081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 349, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (29979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 363, 33, 377, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (64239) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [389, 14, 358, 382, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (11277) 100000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [355, 351, 44, 16, 42, 391, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (34237) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 359, 373, 21, 7, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (4083) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [352, 1, 10, 395, 349, 358, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (32641) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [361, 33, 377, 296, 15, 379, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (3891) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 351, 296, 15, 352, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (37197) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 379, 351, 348, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (266807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [395, 384, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (200063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [396, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (69841) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [372, 383, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (300901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [379, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (80509) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [352, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (462879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [283, 385, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (177887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 398], ⟨areaIndex (0, 8, 9), true, ((mkRat (83697) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 399, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (452807) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 388, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (158321) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 356, 398], ⟨areaIndex (4, 5, 8), true, ((mkRat (347127) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 394], ⟨areaIndex (4, 6, 7), true, ((mkRat (71437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [357, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (26337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 405, 387, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (99803) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 384, 0, 390, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (667) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [369, 283, 12, 385, 2, 386, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (99683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 409, 14, 385, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (385917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 409, 14, 385, 9, 391], ⟨areaIndex (0, 5, 7), true, ((mkRat (53469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 409, 14, 385, 381, 378, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (83753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 406, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (24891) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 406, 72, 381, 378, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (117819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 406, 72, 403, 379, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (32741) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [374, 398, 15, 14, 382, 402], ⟨areaIndex (0, 2, 5), true, ((mkRat (95151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [374, 398, 15, 14, 54, 407, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (541931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [374, 398, 15, 14, 58, 43, 392], ⟨areaIndex (4, 5, 7), false, ((mkRat (6493) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [422, 283, 34, 32, 54, 415], ⟨areaIndex (0, 4, 6), false, ((mkRat (71733) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [422, 283, 34, 32, 379, 408], ⟨areaIndex (3, 6, 7), true, ((mkRat (130907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [422, 283, 34, 32, 61, 423], ⟨areaIndex (4, 6, 7), false, ((mkRat (58153) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 420, 33, 414, 393, 417], ⟨areaIndex (2, 5, 9), true, ((mkRat (28321) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [62, 45, 399, 33, 400, 0, 401], ⟨areaIndex (0, 1, 9), true, ((mkRat (83097) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [426, 394, 44, 42, 59, 16, 391], ⟨areaIndex (0, 8, 9), false, ((mkRat (522993) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [393, 421, 385], ⟨areaIndex (0, 2, 4), true, ((mkRat (73331) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [427, 421, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (60287) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [416, 15, 397], ⟨areaIndex (0, 7, 9), true, ((mkRat (177789) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 419, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (210819) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 420, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (55991) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 425, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (316907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 430, 403, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (184211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 430, 404, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (118151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [437, 15, 431, 14, 429], ⟨areaIndex (0, 2, 5), true, ((mkRat (95621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [404, 15, 7, 14, 429], ⟨areaIndex (0, 3, 5), true, ((mkRat (205719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 429], ⟨areaIndex (0, 4, 5), true, ((mkRat (79403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 434, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (144781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [32, 439, 34, 5, 422], ⟨areaIndex (0, 3, 6), true, ((mkRat (2239) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [434, 34, 32, 435, 422], ⟨areaIndex (3, 6, 7), true, ((mkRat (32813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 430, 418], ⟨areaIndex (1, 2, 4), true, ((mkRat (107337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 418], ⟨areaIndex (1, 3, 4), true, ((mkRat (108709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 404, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (75157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 418, 33, 432, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (128181) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [444, 14, 413, 437, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (56533) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [410, 406, 44, 16, 42, 446, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (172157) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 414, 428, 21, 7, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (102117) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [407, 1, 10, 450, 404, 413, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (32759) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [416, 33, 432, 296, 15, 434, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (39021) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 406, 296, 15, 407, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (149151) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 434, 406, 403, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (267977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [450, 439, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (100209) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [451, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (69959) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [427, 438, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (60381) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [434, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (16189) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [407, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (464821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [283, 440, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (177923) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 453], ⟨areaIndex (0, 8, 9), true, ((mkRat (335151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 454, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (453977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 443, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (79313) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 411, 453], ⟨areaIndex (4, 5, 8), true, ((mkRat (347499) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 449], ⟨areaIndex (4, 6, 7), true, ((mkRat (358157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [412, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (52677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [54, 32, 460, 442, 48, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (798217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 439, 0, 445, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (106757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [424, 283, 12, 440, 2, 441, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (99713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 464, 14, 440, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (77109) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 464, 14, 440, 9, 446], ⟨areaIndex (0, 5, 7), true, ((mkRat (107031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 464, 14, 440, 436, 433, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (16837) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 461, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (397893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [59, 45, 461, 72, 436, 433, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (236607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 461, 72, 458, 434, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (262987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [429, 453, 15, 14, 437, 457], ⟨areaIndex (0, 2, 5), true, ((mkRat (19141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [429, 453, 15, 14, 54, 462, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (541517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [429, 453, 15, 14, 58, 43, 447], ⟨areaIndex (4, 5, 7), false, ((mkRat (649051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [477, 283, 34, 32, 54, 470], ⟨areaIndex (0, 4, 6), false, ((mkRat (11204) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [477, 283, 34, 32, 434, 463], ⟨areaIndex (3, 6, 7), true, ((mkRat (131411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [477, 283, 34, 32, 61, 478], ⟨areaIndex (4, 6, 7), false, ((mkRat (116277) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 475, 33, 469, 448, 472], ⟨areaIndex (2, 5, 9), true, ((mkRat (113539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [62, 45, 454, 33, 455, 0, 456], ⟨areaIndex (0, 1, 9), true, ((mkRat (166363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [481, 449, 44, 42, 59, 16, 446], ⟨areaIndex (0, 8, 9), false, ((mkRat (10457) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [448, 476, 440], ⟨areaIndex (0, 2, 4), true, ((mkRat (367577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [482, 476, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (75561) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [471, 15, 452], ⟨areaIndex (0, 7, 9), true, ((mkRat (71223) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [29, 474, 44], ⟨areaIndex (2, 4, 7), true, ((mkRat (422607) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 475, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (448987) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 480, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (317411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 9, 485, 458, 54], ⟨areaIndex (0, 2, 7), true, ((mkRat (185157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 485, 459, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (237453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [492, 15, 486, 14, 484], ⟨areaIndex (0, 2, 5), true, ((mkRat (23999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [459, 15, 7, 14, 484], ⟨areaIndex (0, 3, 5), true, ((mkRat (5153) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 484], ⟨areaIndex (0, 4, 5), true, ((mkRat (3177) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 5, 489, 2, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (1449) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [489, 34, 32, 490, 477], ⟨areaIndex (3, 6, 7), true, ((mkRat (131621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 485, 473], ⟨areaIndex (1, 2, 4), true, ((mkRat (107651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [33, 0, 23, 5, 473], ⟨areaIndex (1, 3, 4), true, ((mkRat (217617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 459, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (150567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [65, 473, 33, 487, 7], ⟨areaIndex (4, 7, 9), false, ((mkRat (256013) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [498, 14, 468, 492, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (113249) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [465, 461, 44, 16, 42, 500, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (172737) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 469, 483, 21, 7, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (102141) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [462, 1, 10, 504, 459, 468, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (41037) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 461, 296, 15, 462, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (149367) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 489, 461, 458, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (67171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [504, 494, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (401261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [505, 1, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (87537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [482, 493, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (60507) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [489, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (324839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [462, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (465991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 506], ⟨areaIndex (0, 8, 9), true, ((mkRat (335367) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 507, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (113671) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 497, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (317621) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 466, 506], ⟨areaIndex (4, 5, 8), true, ((mkRat (347721) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [44, 42, 503], ⟨areaIndex (4, 6, 7), true, ((mkRat (358737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [467, 24, 12, 1, 72, 23, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (105357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [118, 37, 15, 494, 0, 499, 23], ⟨areaIndex (1, 4, 5), true, ((mkRat (106779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [479, 283, 12, 495, 2, 496, 26], ⟨areaIndex (2, 3, 5), true, ((mkRat (99731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [59, 516, 14, 495, 491, 488, 30], ⟨areaIndex (2, 5, 7), true, ((mkRat (84451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [59, 45, 513, 72, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (397677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 513, 72, 511, 489, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (263629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [484, 506, 15, 14, 492, 510], ⟨areaIndex (0, 2, 5), true, ((mkRat (6003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [484, 506, 15, 14, 54, 514, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (135317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [484, 506, 15, 14, 58, 43, 501], ⟨areaIndex (4, 5, 7), false, ((mkRat (648903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [525, 283, 34, 32, 489, 515], ⟨areaIndex (3, 6, 7), true, ((mkRat (131717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [525, 283, 34, 32, 61, 526], ⟨areaIndex (4, 6, 7), false, ((mkRat (290649) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [61, 44, 523, 33, 520, 502, 521], ⟨areaIndex (2, 5, 9), true, ((mkRat (113697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [62, 45, 507, 33, 508, 0, 509], ⟨areaIndex (0, 1, 9), true, ((mkRat (2601) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [528, 503, 44, 42, 59, 16, 500], ⟨areaIndex (0, 8, 9), false, ((mkRat (130691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [502, 524, 495], ⟨areaIndex (0, 2, 4), true, ((mkRat (368147) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [529, 524, 15], ⟨areaIndex (0, 2, 9), true, ((mkRat (60549) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [33, 523, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (449629) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 527, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (317717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 10, 532, 512, 54], ⟨areaIndex (0, 2, 8), true, ((mkRat (119077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [536, 15, 533, 14, 531], ⟨areaIndex (0, 2, 5), true, ((mkRat (48113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [512, 15, 7, 14, 531], ⟨areaIndex (0, 3, 5), true, ((mkRat (206363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [10, 15, 72, 14, 531], ⟨areaIndex (0, 4, 5), true, ((mkRat (39719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [534, 34, 32, 535, 525], ⟨areaIndex (3, 6, 7), true, ((mkRat (32961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [29, 0, 23, 532, 522], ⟨areaIndex (1, 2, 4), true, ((mkRat (53921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [40, 10, 43, 512, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (150719) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [541, 14, 519, 536, 21, 10, 51], ⟨areaIndex (2, 4, 5), true, ((mkRat (1417) 12500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 5), [20, 15, 520, 530, 21, 7, 102], ⟨areaIndex (1, 3, 5), true, ((mkRat (25539) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 33, 513, 296, 15, 514, 54], ⟨areaIndex (5, 8, 9), true, ((mkRat (149497) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [16, 44, 513, 517, 17, 43, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (160989) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 47, 534, 513, 511, 45, 58], ⟨areaIndex (3, 8, 9), true, ((mkRat (269111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [544, 538, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (401519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [543, 537, 539], ⟨areaIndex (0, 2, 4), true, ((mkRat (184231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [534, 5, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (325481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [514, 5, 59], ⟨areaIndex (0, 3, 8), true, ((mkRat (233349) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [283, 539, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (88979) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 545], ⟨areaIndex (0, 8, 9), true, ((mkRat (335497) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 547, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (455111) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 540, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (79461) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [45, 518, 545], ⟨areaIndex (4, 5, 8), true, ((mkRat (173927) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [45, 42, 546], ⟨areaIndex (4, 6, 8), true, ((mkRat (346989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [59, 556, 14, 539, 59], ⟨areaIndex (0, 4, 5), false, ((mkRat (38519) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [59, 556, 14, 539, 9, 542], ⟨areaIndex (0, 5, 7), true, ((mkRat (53561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [59, 45, 553, 72, 550, 534, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (132009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [531, 545, 15, 14, 551, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (25811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [531, 545, 15, 14, 54, 554, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (270559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [562, 283, 34, 32, 5, 561], ⟨areaIndex (0, 3, 6), true, ((mkRat (89761) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [562, 283, 34, 32, 534, 555], ⟨areaIndex (3, 6, 7), true, ((mkRat (65951) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [61, 44, 560, 33, 550, 58], ⟨areaIndex (0, 7, 9), false, ((mkRat (167469) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 549 (0, 2, 4) true, [((mkRat (-184231) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 548 (0, 1, 3) false, [((mkRat (-401519) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 9 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 40 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 534 (3, 4, 7) false, [((mkRat (-1449629) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 554 (3, 4, 8) false, [((mkRat (-1455111) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 555 (3, 5, 7) false, [((mkRat (-79461) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 556 (4, 5, 8) true, [((mkRat (-173927) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 564 (3, 6, 7) false, [((mkRat (-65951) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 557 (4, 6, 8) true, [((mkRat (-346989) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 560 (3, 7, 9) true, [((mkRat (-132009) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 44 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 547 (3, 8, 9) true, [((mkRat (-269111) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 539 (0, 4, 5) false, [((mkRat (-39719) 250000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 558 (0, 4, 5) false, [((mkRat (38519) 100000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 559 (0, 5, 7) false, [((mkRat (-53561) 500000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 14 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 15 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 7 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 552 (0, 4, 6) false, [((mkRat (-88979) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 563 (0, 3, 6) true, [((mkRat (-89761) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 17 (0, 6, 9) true, [((mkRat (-279) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 553 (0, 8, 9) true, [((mkRat (-335497) 1000000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 9, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (362) 625)), ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 47, (mkRat (93) 1000)⟩, ⟨.record 553, (mkRat (335497) 1000000)⟩, ⟨.record 550, (mkRat (325481) 1000000)⟩, ⟨.record 65, (mkRat (529769) 1000000)⟩, ⟨.record 7, (mkRat (347) 500)⟩, ⟨.record 565, (mkRat (167469) 250000)⟩⟩, false, ⟨.record 118, (mkRat (841067) 1000000)⟩⟩, [((mkRat (-841067) 1000000), [2, 8]), ((mkRat (287569) 200000), [2, 12]), ((mkRat (287569) 200000), [8, 13]), ((mkRat (841067) 1000000), [9]), ((mkRat (-287569) 200000), [9, 12]), ((mkRat (-287569) 200000), [13])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 27 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 43 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 47 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 23 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (184231) 500000))⟩,
    ⟨1, 0, true, ((mkRat (401519) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (146359) 200000))⟩,
    ⟨3, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨4, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (96607) 250000))⟩,
    ⟨5, 9, true, ((mkRat (147183) 250000))⟩,
    ⟨6, 11, true, ((mkRat (356311) 500000))⟩,
    ⟨7, 0, false, ((mkRat (994073) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (395969) 500000))⟩,
    ⟨9, 4, false, ((mkRat (298619) 500000))⟩,
    ⟨10, 5, false, ((mkRat (559207) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (416429) 500000))⟩,
    ⟨12, 7, false, ((mkRat (560303) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (133089) 200000))⟩,
    ⟨14, 13, true, ((mkRat (53009) 100000))⟩,
    ⟨15, 13, false, ((mkRat (27151) 31250))⟩,
    ⟨16, 12, false, ((mkRat (129301) 200000))⟩,
    ⟨17, 7, true, ((mkRat (213899) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (175663) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (559581) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (10527) 50000))⟩,
    ⟨21, 5, true, ((mkRat (247327) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (196249) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (90393) 125000))⟩,
    ⟨24, 6, true, ((mkRat (5872) 15625))⟩,
    ⟨25, 7, true, ((mkRat (26809) 125000))⟩,
    ⟨26, 6, true, ((mkRat (398479) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (302367) 500000))⟩,
    ⟨28, 1, false, ((mkRat (994073) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (11699) 20000))⟩,
    ⟨30, 2, true, ((mkRat (46777) 500000))⟩,
    ⟨3, 3, false, ((mkRat (264031) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (760273) 1000000))⟩,
    ⟨31, 3, true, ((mkRat (46777) 500000))⟩,
    ⟨32, 1, false, ((mkRat (485781) 500000))⟩,
    ⟨4, 8, true, ((mkRat (844847) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (882071) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (3089) 8000))⟩,
    ⟨5, 9, true, ((mkRat (589589) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (142713) 200000))⟩,
    ⟨33, 9, false, ((mkRat (441029) 500000))⟩,
    ⟨7, 0, false, ((mkRat (242973) 250000))⟩,
    ⟨8, 0, true, ((mkRat (214941) 500000))⟩,
    ⟨8, 1, true, ((mkRat (39159) 100000))⟩,
    ⟨10, 5, false, ((mkRat (558851) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (832719) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (139987) 250000))⟩,
    ⟨34, 11, true, ((mkRat (372509) 500000))⟩,
    ⟨14, 12, true, ((mkRat (8183) 25000))⟩,
    ⟨35, 0, false, ((mkRat (937987) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (433493) 500000))⟩,
    ⟨17, 7, true, ((mkRat (48253) 200000))⟩,
    ⟨19, 4, false, ((mkRat (66593) 125000))⟩,
    ⟨21, 5, true, ((mkRat (27119) 100000))⟩,
    ⟨22, 4, true, ((mkRat (52413) 250000))⟩,
    ⟨23, 13, true, ((mkRat (362311) 500000))⟩,
    ⟨26, 6, true, ((mkRat (412891) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (144039) 250000))⟩,
    ⟨28, 1, false, ((mkRat (937987) 1000000))⟩,
    ⟨30, 2, true, ((mkRat (24787) 250000))⟩,
    ⟨3, 3, false, ((mkRat (252439) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (763699) 1000000))⟩,
    ⟨31, 3, true, ((mkRat (24787) 250000))⟩,
    ⟨32, 1, false, ((mkRat (37331) 40000))⟩,
    ⟨4, 8, true, ((mkRat (53597) 62500))⟩,
    ⟨4, 10, false, ((mkRat (881213) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (382943) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (598263) 1000000))⟩,
    ⟨33, 9, false, ((mkRat (176217) 200000))⟩,
    ⟨8, 0, true, ((mkRat (11957) 25000))⟩,
    ⟨8, 1, true, ((mkRat (434391) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (555211) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (415657) 500000))⟩,
    ⟨12, 7, false, ((mkRat (556317) 1000000))⟩,
    ⟨34, 11, true, ((mkRat (758829) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (335397) 1000000))⟩,
    ⟨35, 0, false, ((mkRat (28983) 31250))⟩,
    ⟨15, 13, false, ((mkRat (865579) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (253537) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (525347) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (522199) 1000000))⟩,
    ⟨21, 5, true, ((mkRat (286071) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (21829) 100000))⟩,
    ⟨23, 13, true, ((mkRat (727253) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (52571) 125000))⟩,
    ⟨27, 12, false, ((mkRat (35191) 62500))⟩,
    ⟨28, 1, false, ((mkRat (28983) 31250))⟩],
    [((mkRat (11957) 25000), (mkRat (28983) 31250)), ((mkRat (434391) 1000000), (mkRat (28983) 31250)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (21829) 100000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]⟩⟩

def bittt_node_rmmppppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-86098548343) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (32404438551) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-31977165387) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-280131892837) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-116891102819) 1000000000000)),
    .box (0, 6, 9) true ((mkRat (922285631) 125000000000)),
    .box (0, 7, 9) true ((mkRat (-3986158403) 31250000000)),
    .box (0, 8, 9) true ((mkRat (7653611153) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-1959163851) 15625000000)),
    .box (1, 3, 9) true ((mkRat (17574973339) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (5073991093) 100000000000)),
    .box (1, 5, 8) true ((mkRat (6551556093) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-5515927517) 500000000000)),
    .box (1, 6, 7) true ((mkRat (3446998707) 125000000000)),
    .box (1, 6, 8) true ((mkRat (-49222712951) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (41952649559) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-43687778751) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-1599367217) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-4921862587) 31250000000)),
    .box (2, 8, 9) true ((mkRat (-27706307731) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-2447840097) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-69445803009) 500000000000)),
    .box (3, 5, 9) false ((mkRat (747910221) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-3249457297) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-160775033037) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (18338712429) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-4490355663) 125000000000)),
    .box (5, 7, 9) true ((mkRat (29629531) 12500000000)),
    .box (5, 8, 9) true ((mkRat (14878717299) 250000000000)),
    .box (6, 7, 9) true ((mkRat (-3934342209) 250000000000)),
    .box (6, 8, 9) true ((mkRat (142689459) 31250000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 4, 8), [5, 9], 6, ((0, 6, 8), true)⟩ false ((mkRat (201494155577) 250000000000)),
    .capacity ⟨(0, 7, 9), [5], 6, ((0, 6, 7), true)⟩ true ((mkRat (664923384589) 1000000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (11957) 25000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (261009353) 2500000000))),
    (.floor (0, 1, 7) false, ((mkRat (640859329) 1562500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (434391) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (124266667761) 1000000000000))),
    (.floor (0, 2, 8) true, ((mkRat (329628488139) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (903330252023) 1000000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (421374650141) 1000000000000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (116891102819) 1000000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (989466811) 7812500000))),
    (.floor (1, 2, 4) true, ((mkRat (3858370881) 31250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (34867646379) 250000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (28983) 31250))),
    (.cap (0, 1, 4) false .box, ((mkRat (7316439537) 31250000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (25540196379) 31250000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (28983) 31250))),
    (.cap (0, 3, 4) true .box, ((mkRat (61885604631) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (6219222143) 7812500000))),
    (.cap (0, 3, 9) true .box, ((mkRat (208081264561) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (235170855019) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (201494155577) 250000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (254125248607) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (284813481207) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (176102377581) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (35226240969) 50000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (61124797227) 100000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (217611130609) 1000000000000))),
    (.cap (4, 8, 9) false .box, ((mkRat (42661176511) 200000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [61, 49, 23], ⟨areaIndex (0, 4, 9), false, ((mkRat (433977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 17, 10, 12, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (76427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 70, 15, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (153) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [10, 18, 11, 17, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (204091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 17, 71, 21, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (47101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 15, 17, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (148377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 72, 39, 8, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (90401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 69], ⟨areaIndex (1, 3, 4), true, ((mkRat (21351) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 13, 48, 8, 69], ⟨areaIndex (3, 4, 7), true, ((mkRat (342303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 13, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (26361) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [38, 14, 49, 8, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (342303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [44, 14, 47, 10, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (147233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [38, 22, 48, 11, 69], ⟨areaIndex (3, 7, 9), true, ((mkRat (208511) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 74, 31, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (15021) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [36, 19, 39, 13, 37, 73, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (31169) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [25, 17, 27, 7, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (130529) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [38, 6, 78, 31, 11, 84, 57], ⟨areaIndex (2, 5, 9), true, ((mkRat (24593) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [73, 38, 22, 36, 18, 77, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (119611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 23, 36, 18, 79, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (59749) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [47, 75, 80, 37, 14, 42, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (50521) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 7 8), [47, 16, 80, 83, 14, 50, 60], ⟨areaIndex (5, 6, 8), true, ((mkRat (2433) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 4 8 9), [49, 19, 23, 45, 78, 51, 61], ⟨areaIndex (6, 7, 9), true, ((mkRat (32911) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 77, 23, 9, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (109207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [85, 6, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (340231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 75], ⟨areaIndex (0, 4, 6), false, ((mkRat (44773) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [79, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (54957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [42, 75, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (183401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [83, 74, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (366053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 61, 78], ⟨areaIndex (0, 8, 9), false, ((mkRat (502089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [73, 18, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (306813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 87], ⟨areaIndex (0, 8, 9), true, ((mkRat (152749) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 83], ⟨areaIndex (3, 4, 5), true, ((mkRat (77669) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 81, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (394511) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 91, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (202207) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [39, 88, 89], ⟨areaIndex (3, 5, 8), true, ((mkRat (145681) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [48, 46, 90], ⟨areaIndex (4, 6, 7), true, ((mkRat (79411) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [20, 97], ⟨areaIndex (0, 6, 8), true, ((mkRat (71033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 82, 72, 2, 78, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (54137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [57, 100, 74, 72, 80, 44, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (1719) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [57, 37, 96, 75, 95, 101], ⟨areaIndex (3, 6, 7), true, ((mkRat (106487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [58, 108, 19, 75, 17, 103, 107], ⟨areaIndex (5, 6, 8), true, ((mkRat (60019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [59, 41, 18, 72, 8, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (38161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 72, 1, 76, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (21293) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 8, true⟩, [59, 41, 18, 72, 14, 102, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (164627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [59, 41, 18, 72, 98, 81], ⟨areaIndex (5, 7, 9), true, ((mkRat (126143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 8, 9, false⟩, [59, 41, 18, 72, 99, 91], ⟨areaIndex (5, 8, 9), true, ((mkRat (126809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 75, 80, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (99059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [93, 83, 16, 110, 4, 30, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (12379) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [61, 112, 17, 110, 13, 80], ⟨areaIndex (0, 5, 7), true, ((mkRat (107963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 112, 17, 110, 19, 104, 115], ⟨areaIndex (5, 6, 7), true, ((mkRat (30017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 99, 78, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (407479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 99, 78, 95, 101, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (119439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 99, 78, 19, 104, 115], ⟨areaIndex (6, 7, 9), true, ((mkRat (89867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [97, 114, 18, 17, 94, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (104991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [97, 114, 18, 17, 14, 78], ⟨areaIndex (0, 4, 5), true, ((mkRat (20951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [97, 114, 18, 17, 57, 102, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (265613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [97, 114, 18, 17, 60, 47, 67], ⟨areaIndex (4, 5, 7), false, ((mkRat (615287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 83, 39, 37, 8, 122], ⟨areaIndex (0, 3, 6), true, ((mkRat (194903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [124, 83, 39, 37, 101, 40], ⟨areaIndex (3, 6, 7), true, ((mkRat (117909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [124, 83, 39, 37, 102, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (121807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [124, 83, 39, 37, 64, 125], ⟨areaIndex (4, 6, 7), false, ((mkRat (565489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 120, 38, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (92869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [64, 48, 120, 38, 65, 44], ⟨areaIndex (3, 8, 9), false, ((mkRat (506217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [129, 121, 48, 46, 61, 105, 80], ⟨areaIndex (0, 8, 9), false, ((mkRat (246649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [127, 126, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (101453) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [128, 126, 105], ⟨areaIndex (0, 3, 8), true, ((mkRat (57347) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [117, 18, 113], ⟨areaIndex (0, 7, 9), true, ((mkRat (163553) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [17, 18, 114], ⟨areaIndex (0, 8, 9), true, ((mkRat (312809) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 120, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (212439) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 127, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (330977) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 121], ⟨areaIndex (4, 6, 7), true, ((mkRat (182867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [134, 1, 14, 0, 57], ⟨areaIndex (0, 1, 8), true, ((mkRat (378311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [140, 18, 130, 17, 132], ⟨areaIndex (0, 1, 5), true, ((mkRat (53169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [7, 18, 92, 17, 132], ⟨areaIndex (0, 2, 5), true, ((mkRat (63143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [134, 18, 11, 17, 132], ⟨areaIndex (0, 3, 5), true, ((mkRat (217329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 17, 123, 80, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (110697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 78, 17, 132], ⟨areaIndex (0, 4, 5), true, ((mkRat (34119) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 137, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (4849) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 143, 39, 8, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (19619) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [137, 39, 37, 138, 124], ⟨areaIndex (3, 6, 7), true, ((mkRat (5293) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 119], ⟨areaIndex (1, 3, 4), true, ((mkRat (45479) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [44, 14, 47, 134, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (15217) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 145, 116, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (123807) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [100, 19, 39, 13, 37, 144, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (130303) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [25, 17, 111, 7, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (3399) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [38, 142, 78, 116, 11, 153, 57], ⟨areaIndex (2, 5, 9), true, ((mkRat (64123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [144, 38, 135, 100, 18, 137, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (30587) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 136, 100, 18, 102, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (28973) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [47, 147, 150, 37, 14, 148, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (4127) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 137, 136, 133, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (270713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [154, 142, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (86883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 147], ⟨areaIndex (0, 4, 6), false, ((mkRat (35049) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [102, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (501767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [148, 147, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (84303) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 156], ⟨areaIndex (0, 8, 9), true, ((mkRat (66173) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 152], ⟨areaIndex (3, 4, 5), true, ((mkRat (316303) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 158, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (456713) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 148, 118], ⟨areaIndex (3, 5, 7), true, ((mkRat (345393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 8)), [39, 157, 109], ⟨areaIndex (3, 5, 8), true, ((mkRat (172551) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 106, 156], ⟨areaIndex (4, 5, 8), true, ((mkRat (346139) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [20, 132], ⟨areaIndex (0, 6, 8), true, ((mkRat (9029) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 151, 143, 141, 78, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (1699) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [57, 164, 145, 143, 150, 44, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (111901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [58, 148, 19, 147, 17, 167, 171], ⟨areaIndex (5, 6, 8), true, ((mkRat (12711) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 143, 1, 149, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (6751) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 147, 150, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (99611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [160, 152, 16, 145, 4, 146, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (101247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [61, 168, 17, 145, 13, 150], ⟨areaIndex (0, 5, 7), true, ((mkRat (112287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 168, 17, 145, 19, 139, 174], ⟨areaIndex (5, 6, 7), true, ((mkRat (125869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 163, 78, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (11941) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 163, 78, 162, 137, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (267147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 163, 78, 19, 139, 174], ⟨areaIndex (6, 7, 9), true, ((mkRat (206691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [132, 156, 18, 17, 7, 159], ⟨areaIndex (0, 2, 5), true, ((mkRat (127663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [132, 156, 18, 17, 161, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (112717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [132, 156, 18, 17, 57, 165, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (513187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [132, 156, 18, 17, 60, 47, 67], ⟨areaIndex (4, 5, 7), false, ((mkRat (38093) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [132, 156, 18, 17, 61, 68], ⟨areaIndex (4, 5, 8), false, ((mkRat (271147) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [183, 152, 39, 37, 8, 182], ⟨areaIndex (0, 3, 6), true, ((mkRat (40911) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [183, 152, 39, 37, 137, 166], ⟨areaIndex (3, 6, 7), true, ((mkRat (34897) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [183, 152, 39, 37, 165, 167], ⟨areaIndex (3, 6, 8), true, ((mkRat (29061) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [183, 152, 39, 37, 183], ⟨areaIndex (4, 5, 6), false, ((mkRat (327187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [183, 152, 39, 37, 64, 184], ⟨areaIndex (4, 6, 7), false, ((mkRat (111911) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [183, 152, 39, 37, 65, 185], ⟨areaIndex (4, 6, 8), false, ((mkRat (547451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [190, 180, 48, 46, 61, 169, 150], ⟨areaIndex (0, 8, 9), false, ((mkRat (488763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [154, 181, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (348909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [187, 186, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (437143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [176, 18, 155], ⟨areaIndex (0, 7, 9), true, ((mkRat (179111) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 179, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (453147) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 6), [39, 188, 172], ⟨areaIndex (3, 5, 8), true, ((mkRat (73083) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [49, 170, 156], ⟨areaIndex (4, 5, 8), true, ((mkRat (346601) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 180], ⟨areaIndex (4, 6, 7), true, ((mkRat (392691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [161, 1, 14, 0, 57], ⟨areaIndex (0, 1, 8), true, ((mkRat (382349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [200, 18, 130, 17, 192], ⟨areaIndex (0, 1, 5), true, ((mkRat (108093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [7, 18, 193, 17, 192], ⟨areaIndex (0, 2, 5), true, ((mkRat (129109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [161, 18, 11, 17, 192], ⟨areaIndex (0, 3, 5), true, ((mkRat (113763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 78, 17, 192], ⟨areaIndex (0, 4, 5), true, ((mkRat (86089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 196, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (15847) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 203, 39, 8, 183], ⟨areaIndex (0, 3, 6), true, ((mkRat (102467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 5, 178], ⟨areaIndex (1, 2, 4), true, ((mkRat (64179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 178], ⟨areaIndex (1, 3, 4), true, ((mkRat (24249) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 177, 39, 199, 189], ⟨areaIndex (3, 6, 7), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [44, 14, 47, 161, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (31569) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 204, 175, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (24849) 200000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [199, 17, 174, 204, 47, 16, 191], ⟨areaIndex (0, 5, 7), true, ((mkRat (28459) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [164, 19, 39, 13, 37, 212, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (131327) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [207, 17, 173, 7, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (68571) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [165, 201, 14, 211, 161, 173, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (47919) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [38, 202, 78, 175, 11, 214, 57], ⟨areaIndex (2, 5, 9), true, ((mkRat (129811) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [212, 38, 195, 164, 18, 196, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (41921) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 163, 164, 18, 165, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (157323) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [4, 198, 205, 17, 5, 197, 57], ⟨areaIndex (2, 5, 8), true, ((mkRat (103873) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 196, 163, 194, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (291909) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [215, 201, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (392769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [216, 202, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (4399) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 206], ⟨areaIndex (0, 4, 6), false, ((mkRat (173059) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [165, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (277033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [209, 206, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (44533) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [212, 18, 217], ⟨areaIndex (0, 7, 9), true, ((mkRat (9363) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 218], ⟨areaIndex (0, 8, 9), true, ((mkRat (343323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 213], ⟨areaIndex (3, 4, 5), true, ((mkRat (317327) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 220, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (477909) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 209, 177], ⟨areaIndex (3, 5, 7), true, ((mkRat (73253) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 170, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (359059) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [20, 192], ⟨areaIndex (0, 6, 8), true, ((mkRat (145701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 211, 203, 201, 78, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (13599) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 203, 1, 208, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (109703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 206, 210, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (20049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [223, 213, 16, 204, 4, 205, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (20359) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 231, 17, 204, 19, 199, 235], ⟨areaIndex (5, 6, 7), true, ((mkRat (16141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 227, 78, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (184827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 227, 78, 225, 196, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (143533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 227, 78, 19, 199, 235], ⟨areaIndex (6, 7, 9), true, ((mkRat (44511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [192, 218, 18, 17, 221, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (27519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [192, 218, 18, 17, 7, 222], ⟨areaIndex (0, 2, 5), true, ((mkRat (64841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [192, 218, 18, 17, 224, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (237477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [192, 218, 18, 17, 57, 229, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (63091) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [192, 218, 18, 17, 60, 47, 67], ⟨areaIndex (4, 5, 7), false, ((mkRat (121283) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [192, 218, 18, 17, 61, 68], ⟨areaIndex (4, 5, 8), false, ((mkRat (67481) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [244, 213, 39, 37, 8, 243], ⟨areaIndex (0, 3, 6), true, ((mkRat (105101) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [244, 213, 39, 37, 196, 230], ⟨areaIndex (3, 6, 7), true, ((mkRat (75491) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [244, 213, 39, 37, 244], ⟨areaIndex (4, 5, 6), false, ((mkRat (39841) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [244, 213, 39, 37, 64, 245], ⟨areaIndex (4, 6, 7), false, ((mkRat (556561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [244, 213, 39, 37, 65, 246], ⟨areaIndex (4, 6, 8), false, ((mkRat (34023) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [65, 49, 220, 38, 236, 214, 219], ⟨areaIndex (2, 5, 9), true, ((mkRat (65213) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [250, 240, 48, 46, 61, 232, 210], ⟨areaIndex (0, 8, 9), false, ((mkRat (242951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [215, 241, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (6168) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [214, 242, 204], ⟨areaIndex (0, 2, 4), true, ((mkRat (219501) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [252, 242, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (88277) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [248, 247, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (56773) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 239, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (236533) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 248, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (37311) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 233, 217], ⟨areaIndex (4, 5, 7), true, ((mkRat (92369) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 240], ⟨areaIndex (4, 6, 7), true, ((mkRat (81711) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [254, 18, 130, 17, 253], ⟨areaIndex (0, 1, 5), true, ((mkRat (111103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [7, 18, 256, 17, 253], ⟨areaIndex (0, 2, 5), true, ((mkRat (130673) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [224, 18, 11, 17, 253], ⟨areaIndex (0, 3, 5), true, ((mkRat (1911) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 78, 17, 253], ⟨areaIndex (0, 4, 5), true, ((mkRat (21649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 258, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (160797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 264, 39, 8, 244], ⟨areaIndex (0, 3, 6), true, ((mkRat (10523) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 255, 238], ⟨areaIndex (1, 2, 4), true, ((mkRat (33461) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 238], ⟨areaIndex (1, 3, 4), true, ((mkRat (250663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 238, 38, 13, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (43361) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 237, 39, 261, 249], ⟨areaIndex (3, 6, 7), true, ((mkRat (156887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 227, 224, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (2576) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 265, 236, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (124439) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [261, 17, 235, 265, 47, 16, 251], ⟨areaIndex (0, 5, 7), true, ((mkRat (117579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [228, 19, 39, 13, 37, 274, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (32971) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [268, 17, 234, 7, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (69223) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [258, 262, 13, 273, 257, 234, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (95309) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [229, 262, 14, 273, 224, 234, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (50557) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 9), [38, 263, 78, 236, 11, 276, 57], ⟨areaIndex (2, 5, 9), true, ((mkRat (130989) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [274, 38, 226, 228, 18, 258, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (351) 2000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 227, 228, 18, 229, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (2557) 15625))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 260, 266, 274, 255, 259, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (109609) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 258, 227, 257, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (61373) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [277, 262, 274], ⟨areaIndex (0, 1, 7), true, ((mkRat (4193) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [278, 262, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (406331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [279, 263, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (177331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 267], ⟨areaIndex (0, 4, 6), false, ((mkRat (68671) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [229, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (287631) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [271, 267, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (460347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [274, 18, 280], ⟨areaIndex (0, 7, 9), true, ((mkRat (386079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 281], ⟨areaIndex (0, 8, 9), true, ((mkRat (21853) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 275], ⟨areaIndex (3, 4, 5), true, ((mkRat (79471) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 283, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (98573) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 271, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (75803) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 233, 281], ⟨areaIndex (4, 5, 8), true, ((mkRat (1142) 3125))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [20, 253], ⟨areaIndex (0, 6, 8), true, ((mkRat (146481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 273, 264, 262, 78, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (108817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 264, 1, 269, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (13827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 267, 272, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (101029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [287, 275, 16, 265, 4, 266, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (102181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 295, 17, 265, 19, 261, 299], ⟨areaIndex (5, 6, 7), true, ((mkRat (2049) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 291, 78, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (363329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 291, 78, 289, 258, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (300267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 291, 78, 19, 261, 299], ⟨areaIndex (6, 7, 9), true, ((mkRat (115997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [253, 281, 18, 17, 285, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (2833) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [253, 281, 18, 17, 7, 286], ⟨areaIndex (0, 2, 5), true, ((mkRat (13097) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [253, 281, 18, 17, 288, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (60733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [253, 281, 18, 17, 57, 293, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (499007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [253, 281, 18, 17, 60, 47, 270], ⟨areaIndex (4, 5, 7), false, ((mkRat (604293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [253, 281, 18, 17, 61, 68], ⟨areaIndex (4, 5, 8), false, ((mkRat (538281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [308, 275, 39, 37, 8, 307], ⟨areaIndex (0, 3, 6), true, ((mkRat (213629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [308, 275, 39, 37, 258, 294], ⟨areaIndex (3, 6, 7), true, ((mkRat (79401) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [308, 275, 39, 37, 308], ⟨areaIndex (4, 5, 6), false, ((mkRat (313007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [308, 275, 39, 37, 64, 309], ⟨areaIndex (4, 6, 7), false, ((mkRat (55447) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [308, 275, 39, 37, 65, 310], ⟨areaIndex (4, 6, 8), false, ((mkRat (3389) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 303, 38, 0, 1, 284], ⟨areaIndex (0, 1, 9), true, ((mkRat (93473) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 301, 312, 39, 8, 265, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (204537) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [314, 304, 48, 46, 61, 296, 272], ⟨areaIndex (0, 8, 9), false, ((mkRat (483387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [314, 304, 48, 46, 276, 35, 282], ⟨areaIndex (2, 5, 9), true, ((mkRat (26637) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [278, 305, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (102137) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [276, 306, 265], ⟨areaIndex (0, 2, 4), true, ((mkRat (27663) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [319, 306, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (71431) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [312, 311, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (465431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 303, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (486267) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 312, 301], ⟨areaIndex (3, 5, 7), true, ((mkRat (191469) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 297, 280], ⟨areaIndex (4, 5, 7), true, ((mkRat (377317) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 304], ⟨areaIndex (4, 6, 7), true, ((mkRat (208997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [320, 18, 316, 17, 318], ⟨areaIndex (0, 1, 5), true, ((mkRat (14321) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [7, 18, 322, 17, 318], ⟨areaIndex (0, 2, 5), true, ((mkRat (132131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [288, 18, 11, 17, 318], ⟨areaIndex (0, 3, 5), true, ((mkRat (61049) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 78, 17, 318], ⟨areaIndex (0, 4, 5), true, ((mkRat (174093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 324, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (8117) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 330, 39, 8, 308], ⟨areaIndex (0, 3, 6), true, ((mkRat (26733) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 321, 302], ⟨areaIndex (1, 2, 4), true, ((mkRat (137097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 302], ⟨areaIndex (1, 3, 4), true, ((mkRat (255027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 302, 38, 13, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (211873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 302, 38, 14, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (211919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 301, 39, 327, 313], ⟨areaIndex (3, 6, 7), true, ((mkRat (40789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 291, 288, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (531) 3125))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 331, 300, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (623) 5000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [327, 17, 299, 331, 47, 16, 315], ⟨areaIndex (0, 5, 7), true, ((mkRat (120077) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 333, 44, 317, 293, 19, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (73657) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [292, 19, 39, 13, 37, 341, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (132241) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [334, 17, 298, 7, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (27837) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [324, 328, 13, 340, 323, 298, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (195589) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [293, 328, 14, 340, 288, 298, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (104311) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [341, 38, 290, 292, 18, 324, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (5653) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 291, 292, 18, 293, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (167277) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 326, 332, 341, 321, 325, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (226299) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 324, 291, 323, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (9877) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [340, 330, 328], ⟨areaIndex (0, 1, 3), true, ((mkRat (120841) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [345, 328, 341], ⟨areaIndex (0, 1, 7), true, ((mkRat (215117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [346, 328, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (41619) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [319, 329, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (89579) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 333], ⟨areaIndex (0, 4, 6), false, ((mkRat (341653) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [293, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (295109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [338, 333, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (23501) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [341, 18, 347], ⟨areaIndex (0, 7, 9), true, ((mkRat (393973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 348], ⟨areaIndex (0, 8, 9), true, ((mkRat (353277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 343], ⟨areaIndex (3, 4, 5), true, ((mkRat (318241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 350, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (31379) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 338, 301], ⟨areaIndex (3, 5, 7), true, ((mkRat (96823) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 297, 348], ⟨areaIndex (4, 5, 8), true, ((mkRat (184547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [53, 340, 330, 328, 78, 28, 38], ⟨areaIndex (4, 5, 9), true, ((mkRat (108837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 37, 317, 333, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (172649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 330, 1, 335, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (1736) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 333, 339, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (50797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [355, 343, 16, 331, 4, 332, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (102437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 363, 17, 331, 19, 327, 367], ⟨areaIndex (5, 6, 7), true, ((mkRat (33089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 359, 78, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (3597) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 359, 78, 357, 324, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (308881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 359, 78, 19, 327, 367], ⟨areaIndex (6, 7, 9), true, ((mkRat (2377) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [318, 348, 18, 17, 353, 316], ⟨areaIndex (0, 1, 5), true, ((mkRat (58019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [318, 348, 18, 17, 7, 354], ⟨areaIndex (0, 2, 5), true, ((mkRat (26471) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [318, 348, 18, 17, 356, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (247073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [318, 348, 18, 17, 57, 361, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (247341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [318, 348, 18, 17, 60, 47, 336], ⟨areaIndex (4, 5, 7), false, ((mkRat (601593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [318, 348, 18, 17, 61, 337], ⟨areaIndex (4, 5, 8), false, ((mkRat (536621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [376, 343, 39, 37, 8, 375], ⟨areaIndex (0, 3, 6), true, ((mkRat (8651) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [376, 343, 39, 37, 324, 362], ⟨areaIndex (3, 6, 7), true, ((mkRat (41057) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [376, 343, 39, 37, 376], ⟨areaIndex (4, 5, 6), false, ((mkRat (154341) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [376, 343, 39, 37, 64, 377], ⟨areaIndex (4, 6, 7), false, ((mkRat (138163) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [376, 343, 39, 37, 65, 378], ⟨areaIndex (4, 6, 8), false, ((mkRat (540509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 371, 38, 351, 1, 352], ⟨areaIndex (0, 1, 9), true, ((mkRat (189061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 369, 380, 39, 8, 331, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (4111) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [66, 369, 380, 39, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (96473) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [382, 372, 48, 46, 61, 342, 339], ⟨areaIndex (0, 8, 9), false, ((mkRat (240667) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [382, 372, 48, 46, 344, 35, 349], ⟨areaIndex (2, 5, 9), true, ((mkRat (2114) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [346, 373, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (20883) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [344, 374, 331], ⟨areaIndex (0, 2, 4), true, ((mkRat (445633) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [388, 374, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (360651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [380, 379, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (473503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 78, 358], ⟨areaIndex (0, 4, 7), true, ((mkRat (697861) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 371, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (494881) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 380, 369], ⟨areaIndex (3, 5, 7), true, ((mkRat (24349) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 364, 347], ⟨areaIndex (4, 5, 7), true, ((mkRat (382733) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 372], ⟨areaIndex (4, 6, 7), true, ((mkRat (4237) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [389, 18, 384, 17, 387], ⟨areaIndex (0, 1, 5), true, ((mkRat (58613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 390, 356, 57], ⟨areaIndex (0, 2, 8), true, ((mkRat (165407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [399, 18, 391, 17, 387], ⟨areaIndex (0, 2, 5), true, ((mkRat (167) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [356, 18, 11, 17, 387], ⟨areaIndex (0, 3, 5), true, ((mkRat (248127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 78, 17, 387], ⟨areaIndex (0, 4, 5), true, ((mkRat (43709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 394, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (81673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 401, 39, 8, 376], ⟨areaIndex (0, 3, 6), true, ((mkRat (216473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 390, 370], ⟨areaIndex (1, 2, 4), true, ((mkRat (69631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 370], ⟨areaIndex (1, 3, 4), true, ((mkRat (257599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 393, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (105699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 370, 38, 393, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (41729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 370, 38, 14, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (209089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 369, 39, 397, 381], ⟨areaIndex (3, 6, 7), true, ((mkRat (167529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 369, 39, 397, 386], ⟨areaIndex (4, 5, 6), true, ((mkRat (134009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 359, 356, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (86667) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 402, 368, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (124727) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [397, 17, 367, 402, 47, 16, 383], ⟨areaIndex (0, 5, 7), true, ((mkRat (24353) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 404, 44, 385, 361, 19, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (7457) 50000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [405, 17, 366, 399, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (139789) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [394, 398, 393, 413, 392, 366, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (1597) 8000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [361, 398, 14, 413, 356, 366, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (42617) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [414, 38, 358, 360, 18, 394, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (9227) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 359, 360, 18, 361, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (169433) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 396, 403, 414, 390, 395, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (231369) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 394, 359, 392, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (321973) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [413, 401, 398], ⟨areaIndex (0, 1, 3), true, ((mkRat (3063) 6250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [417, 398, 414], ⟨areaIndex (0, 1, 7), true, ((mkRat (54827) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [418, 398, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (423311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [388, 400, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (45237) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 404], ⟨areaIndex (0, 4, 6), false, ((mkRat (680697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [361, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (599417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [410, 404, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (238501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 407, 358], ⟨areaIndex (0, 4, 7), true, ((mkRat (698371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [414, 18, 419], ⟨areaIndex (0, 7, 9), true, ((mkRat (79861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 420], ⟨areaIndex (0, 8, 9), true, ((mkRat (355433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 411], ⟨areaIndex (3, 4, 5), true, ((mkRat (320009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 422, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (507973) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 410, 369], ⟨areaIndex (3, 5, 7), true, ((mkRat (78577) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 364, 420], ⟨areaIndex (4, 5, 8), true, ((mkRat (37127) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [365, 29, 16, 398, 407, 28, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (6809) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 37, 385, 404, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (68877) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 41, 18, 401, 1, 406, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (111391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 20, 404, 412, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (12747) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [427, 411, 16, 402, 4, 403, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (10261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 436, 17, 402, 19, 397, 440], ⟨areaIndex (5, 6, 7), true, ((mkRat (26621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 432, 407, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (44693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 432, 407, 429, 394, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (314537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 432, 407, 19, 397, 440], ⟨areaIndex (6, 7, 9), true, ((mkRat (241191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [387, 420, 18, 17, 425, 384], ⟨areaIndex (0, 1, 5), true, ((mkRat (59159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [387, 420, 18, 17, 399, 426], ⟨areaIndex (0, 2, 5), true, ((mkRat (1673) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [387, 420, 18, 17, 428, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (49981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [387, 420, 18, 17, 14, 407], ⟨areaIndex (0, 4, 5), true, ((mkRat (87467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [387, 420, 18, 17, 57, 434, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (491427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [387, 420, 18, 17, 60, 47, 408], ⟨areaIndex (4, 5, 7), false, ((mkRat (599523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [387, 420, 18, 17, 61, 409], ⟨areaIndex (4, 5, 8), false, ((mkRat (21397) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [450, 411, 39, 37, 8, 448], ⟨areaIndex (0, 3, 6), true, ((mkRat (218243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [450, 411, 39, 37, 394, 435], ⟨areaIndex (3, 6, 7), true, ((mkRat (33601) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [450, 411, 39, 37, 450], ⟨areaIndex (4, 5, 6), false, ((mkRat (305427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [450, 411, 39, 37, 64, 451], ⟨areaIndex (4, 6, 7), false, ((mkRat (110251) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [450, 411, 39, 37, 65, 452], ⟨areaIndex (4, 6, 8), false, ((mkRat (269551) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 444, 38, 423, 1, 424], ⟨areaIndex (0, 1, 9), true, ((mkRat (95527) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 444, 38, 8, 430], ⟨areaIndex (0, 4, 9), true, ((mkRat (42293) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 442, 454, 39, 8, 449, 430], ⟨areaIndex (0, 4, 6), true, ((mkRat (103297) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [66, 442, 454, 39, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (385143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [456, 445, 48, 46, 61, 415, 412], ⟨areaIndex (0, 8, 9), false, ((mkRat (119907) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [456, 445, 48, 46, 416, 35, 421], ⟨areaIndex (2, 5, 9), true, ((mkRat (27363) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [418, 446, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (424403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [416, 447, 449], ⟨areaIndex (0, 2, 4), true, ((mkRat (448563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [463, 447, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (72731) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [454, 453, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (29953) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 459, 431], ⟨areaIndex (0, 4, 7), true, ((mkRat (70377) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 444, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (500537) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 454, 442], ⟨areaIndex (3, 5, 7), true, ((mkRat (39411) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 437, 419], ⟨areaIndex (4, 5, 7), true, ((mkRat (96621) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 445], ⟨areaIndex (4, 6, 7), true, ((mkRat (427191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [464, 18, 458, 17, 462], ⟨areaIndex (0, 1, 5), true, ((mkRat (119337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 465, 428, 57], ⟨areaIndex (0, 2, 8), true, ((mkRat (42091) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [474, 18, 466, 17, 462], ⟨areaIndex (0, 2, 5), true, ((mkRat (33951) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [428, 18, 11, 17, 462], ⟨areaIndex (0, 3, 5), true, ((mkRat (250793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 459, 17, 462], ⟨areaIndex (0, 4, 5), true, ((mkRat (175569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 469, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (164007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 476, 39, 8, 450], ⟨areaIndex (0, 3, 6), true, ((mkRat (218411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 465, 443], ⟨areaIndex (1, 2, 4), true, ((mkRat (2201) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 443], ⟨areaIndex (1, 3, 4), true, ((mkRat (259153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 468, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (106089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 443, 38, 468, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (51589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 443, 38, 14, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (207407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 442, 39, 472, 455], ⟨areaIndex (3, 6, 7), true, ((mkRat (34121) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 442, 39, 472, 461], ⟨areaIndex (4, 5, 6), true, ((mkRat (135293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 432, 428, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (8771) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 477, 441, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (24969) 200000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [472, 17, 440, 477, 47, 16, 457], ⟨areaIndex (0, 5, 7), true, ((mkRat (30737) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 479, 44, 460, 434, 19, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (37613) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [39, 431, 43, 489, 41, 19, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (46803) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [480, 17, 439, 474, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (70447) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [469, 473, 468, 488, 467, 439, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (202973) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [434, 473, 14, 488, 428, 439, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (54039) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [489, 38, 431, 433, 18, 469, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (187609) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 432, 433, 18, 434, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (42829) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 471, 478, 489, 465, 470, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (117601) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 469, 432, 467, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (325813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [488, 476, 473], ⟨areaIndex (0, 1, 3), true, ((mkRat (19799) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [493, 473, 489], ⟨areaIndex (0, 1, 7), true, ((mkRat (222629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [494, 473, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (428493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [463, 475, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (365619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 479], ⟨areaIndex (0, 4, 6), false, ((mkRat (678759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [434, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (302663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [485, 479, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (15063) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 482, 431], ⟨areaIndex (0, 4, 7), true, ((mkRat (704483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [18, 16, 491], ⟨areaIndex (0, 6, 9), true, ((mkRat (139803) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [489, 18, 495], ⟨areaIndex (0, 7, 9), true, ((mkRat (403557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 496], ⟨areaIndex (0, 8, 9), true, ((mkRat (89329) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 486], ⟨areaIndex (3, 4, 5), true, ((mkRat (321293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 498, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (511813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 485, 442], ⟨areaIndex (3, 5, 7), true, ((mkRat (39671) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 43, 491], ⟨areaIndex (3, 5, 9), true, ((mkRat (139803) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 437, 496], ⟨areaIndex (4, 5, 8), true, ((mkRat (18663) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [438, 29, 16, 473, 482, 28, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (109091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 37, 460, 479, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (171853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 513, 18, 476, 1, 481, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (22313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 507, 479, 487, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (102209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [503, 486, 16, 477, 4, 478, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (102729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 514, 17, 477, 19, 472, 518], ⟨areaIndex (5, 6, 7), true, ((mkRat (133567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 509, 482, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (355661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 509, 482, 505, 469, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (159281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 509, 482, 19, 472, 518], ⟨areaIndex (6, 7, 9), true, ((mkRat (121791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [462, 496, 18, 17, 501, 458], ⟨areaIndex (0, 1, 5), true, ((mkRat (12013) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [462, 496, 18, 17, 474, 502], ⟨areaIndex (0, 2, 5), true, ((mkRat (27237) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [462, 496, 18, 17, 504, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (251939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [462, 496, 18, 17, 14, 482], ⟨areaIndex (0, 4, 5), true, ((mkRat (43927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [462, 496, 18, 17, 57, 511, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (122227) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [462, 496, 18, 17, 60, 47, 483], ⟨areaIndex (4, 5, 7), false, ((mkRat (298933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [462, 496, 18, 17, 61, 484], ⟨areaIndex (4, 5, 8), false, ((mkRat (106727) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [528, 486, 39, 37, 8, 526], ⟨areaIndex (0, 3, 6), true, ((mkRat (43951) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [528, 486, 39, 37, 469, 512], ⟨areaIndex (3, 6, 7), true, ((mkRat (85337) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [528, 486, 39, 37, 528], ⟨areaIndex (4, 5, 6), false, ((mkRat (75727) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [528, 486, 39, 37, 64, 529], ⟨areaIndex (4, 6, 7), false, ((mkRat (550151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [528, 486, 39, 37, 65, 530], ⟨areaIndex (4, 6, 8), false, ((mkRat (134501) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 522, 38, 499, 1, 500], ⟨areaIndex (0, 1, 9), true, ((mkRat (192577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 522, 38, 8, 506], ⟨areaIndex (0, 4, 9), true, ((mkRat (13267) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 520, 532, 39, 8, 527, 506], ⟨areaIndex (0, 4, 6), true, ((mkRat (103789) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [66, 520, 532, 39, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (384681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [534, 523, 48, 46, 61, 490, 487], ⟨areaIndex (0, 8, 9), false, ((mkRat (239199) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [534, 523, 48, 46, 492, 35, 497], ⟨areaIndex (2, 5, 9), true, ((mkRat (138243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [494, 524, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (214643) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [492, 525, 527], ⟨areaIndex (0, 2, 4), true, ((mkRat (452787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [541, 525, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (91857) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [532, 531, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (483429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 537, 508], ⟨areaIndex (0, 4, 7), true, ((mkRat (708829) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 522, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (252281) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 532, 520], ⟨areaIndex (3, 5, 7), true, ((mkRat (397241) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 515, 495], ⟨areaIndex (4, 5, 7), true, ((mkRat (3897) 10000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 523], ⟨areaIndex (4, 6, 7), true, ((mkRat (214791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [542, 18, 536, 17, 540], ⟨areaIndex (0, 1, 5), true, ((mkRat (120889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 543, 504, 57], ⟨areaIndex (0, 2, 8), true, ((mkRat (341987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [552, 18, 544, 17, 540], ⟨areaIndex (0, 2, 5), true, ((mkRat (137909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [504, 18, 11, 17, 540], ⟨areaIndex (0, 3, 5), true, ((mkRat (252587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 537, 17, 540], ⟨areaIndex (0, 4, 5), true, ((mkRat (88089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 547, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (164477) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 554, 39, 8, 528], ⟨areaIndex (0, 3, 6), true, ((mkRat (109939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 543, 521], ⟨areaIndex (1, 2, 4), true, ((mkRat (28543) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 521], ⟨areaIndex (1, 3, 4), true, ((mkRat (10421) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 546, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (106423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 521, 38, 546, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (102183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 521, 38, 14, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (102969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 520, 39, 550, 533], ⟨areaIndex (3, 6, 7), true, ((mkRat (1729) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 520, 39, 550, 539], ⟨areaIndex (4, 5, 6), true, ((mkRat (68073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 509, 504, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (44213) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 555, 519, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (6247) 50000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [550, 17, 518, 555, 47, 16, 535], ⟨areaIndex (0, 5, 7), true, ((mkRat (30951) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 557, 44, 538, 511, 19, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (151413) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [39, 508, 43, 567, 513, 19, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (47137) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [558, 17, 517, 552, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (70947) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [547, 551, 546, 566, 545, 517, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (205511) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [511, 551, 14, 566, 504, 517, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (218259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [567, 38, 508, 510, 18, 547, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (37993) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 509, 510, 18, 511, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (43187) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 549, 556, 567, 543, 548, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (119409) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 547, 509, 545, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (328757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [566, 554, 551], ⟨areaIndex (0, 1, 3), true, ((mkRat (31151) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [571, 551, 567], ⟨areaIndex (0, 1, 7), true, ((mkRat (112551) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [572, 551, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (108037) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [541, 553, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (5768) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 557], ⟨areaIndex (0, 4, 6), false, ((mkRat (169323) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [511, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (304583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [563, 557, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (242889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 560, 508], ⟨areaIndex (0, 4, 7), true, ((mkRat (709403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [18, 16, 569], ⟨areaIndex (0, 6, 9), true, ((mkRat (140137) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [567, 18, 573], ⟨areaIndex (0, 7, 9), true, ((mkRat (406769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 574], ⟨areaIndex (0, 8, 9), true, ((mkRat (89687) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 564], ⟨areaIndex (3, 4, 5), true, ((mkRat (161073) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 576, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (514757) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 43, 569], ⟨areaIndex (3, 5, 9), true, ((mkRat (140137) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 515, 574], ⟨areaIndex (4, 5, 8), true, ((mkRat (374839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [516, 29, 16, 551, 560, 28, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (109213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [57, 37, 538, 557, 53, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (137277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 590, 18, 554, 1, 559, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (55859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 585, 557, 565, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (102369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [581, 564, 16, 555, 4, 556, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (51407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 591, 17, 555, 19, 550, 595], ⟨areaIndex (5, 6, 7), true, ((mkRat (26777) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 587, 560, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (354229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 587, 560, 583, 547, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (40189) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 587, 560, 19, 550, 595], ⟨areaIndex (6, 7, 9), true, ((mkRat (24529) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [540, 574, 18, 17, 579, 536], ⟨areaIndex (0, 1, 5), true, ((mkRat (24289) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [540, 574, 18, 17, 552, 580], ⟨areaIndex (0, 2, 5), true, ((mkRat (34561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [540, 574, 18, 17, 582, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (253333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [540, 574, 18, 17, 14, 560], ⟨areaIndex (0, 4, 5), true, ((mkRat (176289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [540, 574, 18, 17, 57, 589, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (487047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [540, 574, 18, 17, 60, 47, 561], ⟨areaIndex (4, 5, 7), false, ((mkRat (298299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [540, 574, 18, 17, 61, 562], ⟨areaIndex (4, 5, 8), false, ((mkRat (532649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [605, 564, 39, 37, 8, 603], ⟨areaIndex (0, 3, 6), true, ((mkRat (11043) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [605, 564, 39, 37, 605], ⟨areaIndex (4, 5, 6), false, ((mkRat (301047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [605, 564, 39, 37, 64, 606], ⟨areaIndex (4, 6, 7), false, ((mkRat (549319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [605, 564, 39, 37, 65, 607], ⟨areaIndex (4, 6, 8), false, ((mkRat (26859) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 599, 38, 577, 1, 578], ⟨areaIndex (0, 1, 9), true, ((mkRat (38737) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 599, 38, 8, 584], ⟨areaIndex (0, 4, 9), true, ((mkRat (212921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 597, 563, 39, 8, 604, 584], ⟨areaIndex (0, 4, 6), true, ((mkRat (52081) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [66, 597, 563, 39, 66], ⟨areaIndex (3, 6, 7), false, ((mkRat (384363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [610, 600, 48, 46, 61, 568, 565], ⟨areaIndex (0, 8, 9), false, ((mkRat (477497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [610, 600, 48, 46, 570, 35, 575], ⟨areaIndex (2, 5, 9), true, ((mkRat (139519) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [572, 601, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (6761) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [570, 602, 604], ⟨areaIndex (0, 2, 4), true, ((mkRat (456427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [617, 602, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (370763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [563, 608, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (12169) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 613, 586], ⟨areaIndex (0, 4, 7), true, ((mkRat (71269) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 599, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (63439) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [39, 563, 597], ⟨areaIndex (3, 5, 7), true, ((mkRat (79957) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [48, 592, 573], ⟨areaIndex (4, 5, 7), true, ((mkRat (196089) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 600], ⟨areaIndex (4, 6, 7), true, ((mkRat (43129) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [618, 18, 612, 17, 616], ⟨areaIndex (0, 1, 5), true, ((mkRat (121999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 619, 582, 57], ⟨areaIndex (0, 2, 8), true, ((mkRat (172991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [628, 18, 620, 17, 616], ⟨areaIndex (0, 2, 5), true, ((mkRat (139597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [582, 18, 11, 17, 616], ⟨areaIndex (0, 3, 5), true, ((mkRat (253811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 613, 17, 616], ⟨areaIndex (0, 4, 5), true, ((mkRat (176637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [33, 8, 623, 4, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (82411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 630, 39, 8, 605], ⟨areaIndex (0, 3, 6), true, ((mkRat (27619) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 619, 598], ⟨areaIndex (1, 2, 4), true, ((mkRat (144247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 28, 8, 598], ⟨areaIndex (1, 3, 4), true, ((mkRat (130789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 622, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (42671) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 598, 38, 622, 8], ⟨areaIndex (4, 7, 9), false, ((mkRat (50713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [65, 598, 38, 14, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (102411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 597, 39, 626, 609], ⟨areaIndex (3, 6, 7), true, ((mkRat (87297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 597, 39, 626, 615], ⟨areaIndex (4, 5, 6), true, ((mkRat (136749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 587, 582, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (8891) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 631, 596, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (125011) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [626, 17, 595, 631, 47, 16, 611], ⟨areaIndex (0, 5, 7), true, ((mkRat (124429) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 633, 44, 614, 589, 19, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (7607) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [39, 586, 43, 643, 590, 19, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (237) 2500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [634, 17, 594, 628, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (71339) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [623, 627, 622, 642, 621, 594, 57], ⟨areaIndex (1, 5, 7), true, ((mkRat (51857) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [589, 627, 14, 642, 582, 594, 57], ⟨areaIndex (1, 5, 8), true, ((mkRat (54943) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [643, 38, 586, 588, 18, 623, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (191693) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 587, 588, 18, 589, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (173799) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [4, 625, 632, 643, 619, 624, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (241831) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 623, 587, 621, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (330979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [642, 630, 627], ⟨areaIndex (0, 1, 3), true, ((mkRat (500821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [647, 627, 643], ⟨areaIndex (0, 1, 7), true, ((mkRat (14183) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [648, 627, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (434771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 9)), [617, 629, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (93029) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [37, 57, 633], ⟨areaIndex (0, 4, 6), false, ((mkRat (338109) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [589, 8, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (61211) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [639, 633, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (244273) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 636, 586], ⟨areaIndex (0, 4, 7), true, ((mkRat (178281) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [18, 16, 645], ⟨areaIndex (0, 6, 9), true, ((mkRat (351) 1250))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [643, 18, 649], ⟨areaIndex (0, 7, 9), true, ((mkRat (204561) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 650], ⟨areaIndex (0, 8, 9), true, ((mkRat (359799) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 39, 640], ⟨areaIndex (3, 4, 5), true, ((mkRat (322749) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 652, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (516979) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [39, 43, 645], ⟨areaIndex (3, 5, 9), true, ((mkRat (351) 1250))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 592, 650], ⟨areaIndex (4, 5, 8), true, ((mkRat (94003) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [593, 29, 16, 627, 636, 28, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (109307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [59, 666, 18, 630, 1, 635, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (27959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 661, 633, 641, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (102477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [657, 640, 16, 631, 4, 632, 32], ⟨areaIndex (2, 3, 5), true, ((mkRat (102877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 667, 17, 631, 19, 626, 670], ⟨areaIndex (5, 6, 7), true, ((mkRat (134111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 49, 663, 636, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (176589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 49, 663, 636, 659, 623, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (64737) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [61, 49, 663, 636, 19, 626, 670], ⟨areaIndex (6, 7, 9), true, ((mkRat (123263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [616, 650, 18, 17, 655, 612], ⟨areaIndex (0, 1, 5), true, ((mkRat (122401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 2, false⟩, [616, 650, 18, 17, 628, 656], ⟨areaIndex (0, 2, 5), true, ((mkRat (6993) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [616, 650, 18, 17, 658, 11], ⟨areaIndex (0, 3, 5), true, ((mkRat (50877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [616, 650, 18, 17, 14, 636], ⟨areaIndex (0, 4, 5), true, ((mkRat (176721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [616, 650, 18, 17, 57, 665, 38], ⟨areaIndex (3, 4, 5), false, ((mkRat (97133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [616, 650, 18, 17, 60, 47, 637], ⟨areaIndex (4, 5, 7), false, ((mkRat (297827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [616, 650, 18, 17, 61, 638], ⟨areaIndex (4, 5, 8), false, ((mkRat (132979) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [680, 640, 39, 37, 8, 678], ⟨areaIndex (0, 3, 6), true, ((mkRat (22169) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [680, 640, 39, 37, 680], ⟨areaIndex (4, 5, 6), false, ((mkRat (59933) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [680, 640, 39, 37, 64, 681], ⟨areaIndex (4, 6, 7), false, ((mkRat (548697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [680, 640, 39, 37, 65, 682], ⟨areaIndex (4, 6, 8), false, ((mkRat (536563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [64, 48, 674, 38, 653, 1, 654], ⟨areaIndex (0, 1, 9), true, ((mkRat (48621) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [64, 48, 674, 38, 8, 660], ⟨areaIndex (0, 4, 9), true, ((mkRat (213413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 672, 639, 39, 8, 679, 660], ⟨areaIndex (0, 4, 6), true, ((mkRat (83551) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [685, 675, 48, 46, 61, 644, 641], ⟨areaIndex (0, 8, 9), false, ((mkRat (476837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 5, true⟩, [685, 675, 48, 46, 646, 35, 651], ⟨areaIndex (2, 5, 9), true, ((mkRat (28109) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [648, 676, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (435173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [646, 677, 679], ⟨areaIndex (0, 2, 4), true, ((mkRat (459259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [691, 677, 18], ⟨areaIndex (0, 2, 9), true, ((mkRat (74681) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [639, 683, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (122321) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [48, 688, 662], ⟨areaIndex (0, 4, 7), true, ((mkRat (143107) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [38, 674, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (101937) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [48, 46, 675], ⟨areaIndex (4, 6, 7), true, ((mkRat (216263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [692, 18, 687, 17, 690], ⟨areaIndex (0, 1, 5), true, ((mkRat (24561) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 14, 693, 658, 57], ⟨areaIndex (0, 2, 8), true, ((mkRat (34909) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 8, 9⟩), [700, 18, 694, 17, 690], ⟨areaIndex (0, 2, 5), true, ((mkRat (140911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [658, 18, 11, 17, 690], ⟨areaIndex (0, 3, 5), true, ((mkRat (254737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 18, 688, 17, 690], ⟨areaIndex (0, 4, 5), true, ((mkRat (176977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [37, 702, 39, 8, 680], ⟨areaIndex (0, 3, 6), true, ((mkRat (110879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [34, 1, 28, 693, 673], ⟨areaIndex (1, 2, 4), true, ((mkRat (72711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [38, 696, 48, 8, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (213731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [37, 672, 39, 698, 684], ⟨areaIndex (3, 6, 7), true, ((mkRat (175853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [44, 663, 658, 52, 131], ⟨areaIndex (0, 7, 8), true, ((mkRat (89277) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [24, 703, 671, 1, 26, 8, 56], ⟨areaIndex (1, 3, 5), true, ((mkRat (15633) 125000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [698, 17, 670, 703, 47, 16, 686], ⟨areaIndex (0, 5, 7), true, ((mkRat (124887) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [39, 662, 43, 710, 666, 19, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (9519) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 5), [705, 17, 669, 700, 26, 14, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (143287) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [17, 38, 663, 664, 18, 665, 57], ⟨areaIndex (5, 8, 9), true, ((mkRat (21821) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 52, 697, 663, 695, 49, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (332627) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 6 7), [689, 52, 698, 663, 19, 49, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (21593) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [709, 702, 699], ⟨areaIndex (0, 1, 3), true, ((mkRat (251303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [712, 701, 703], ⟨areaIndex (0, 2, 4), true, ((mkRat (18447) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [48, 706, 662], ⟨areaIndex (0, 4, 7), true, ((mkRat (715853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [18, 16, 711], ⟨areaIndex (0, 6, 9), true, ((mkRat (28119) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [17, 18, 713], ⟨areaIndex (0, 8, 9), true, ((mkRat (45071) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 714, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (518627) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [39, 707, 672], ⟨areaIndex (3, 5, 7), true, ((mkRat (100741) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [49, 668, 713], ⟨areaIndex (4, 5, 8), true, ((mkRat (603) 1600))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [49, 46, 715], ⟨areaIndex (4, 6, 8), true, ((mkRat (40193) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [59, 43, 719, 704, 708, 44, 52], ⟨areaIndex (6, 7, 8), true, ((mkRat (102559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [61, 723, 17, 703, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (168051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [61, 723, 17, 703, 19, 698, 725], ⟨areaIndex (5, 6, 7), true, ((mkRat (33569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [690, 713, 18, 17, 14, 706], ⟨areaIndex (0, 4, 5), true, ((mkRat (177039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [66, 727, 707, 39, 8, 728, 718], ⟨areaIndex (0, 4, 6), true, ((mkRat (209283) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 717 (0, 2, 4) true, [((mkRat (-18447) 40000), []), (1, [1])]⟩,
    ⟨.endpoint 716 (0, 1, 3) false, [((mkRat (-251303) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 14 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 44 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 697 (3, 4, 7) false, [((mkRat (-301937) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 721 (3, 4, 8) false, [((mkRat (-1518627) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 47 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 722 (3, 5, 7) false, [((mkRat (-100741) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 723 (4, 5, 8) true, [((mkRat (-603) 1600), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 707 (3, 6, 7) false, [((mkRat (-175853) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 724 (4, 6, 8) true, [((mkRat (-40193) 100000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 52 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (1, 4, 9) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 48 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 714 (3, 8, 9) true, [((mkRat (-332627) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 726 (0, 4, 5) false, [((mkRat (168051) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 17 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 18 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 11 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 729 (0, 4, 6) false, [((mkRat (-209283) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 720 (0, 8, 9) true, [((mkRat (-45071) 125000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 698 (4, 6, 7) true, [((mkRat (-216263) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩],
    [⟨0, 2, true, ((mkRat (50137) 500000))⟩,
    ⟨1, 1, true, ((mkRat (18447) 40000))⟩,
    ⟨2, 0, true, ((mkRat (251303) 500000))⟩,
    ⟨3, 3, false, ((mkRat (123357) 500000))⟩,
    ⟨3, 10, true, ((mkRat (192309) 250000))⟩,
    ⟨4, 3, true, ((mkRat (50137) 500000))⟩,
    ⟨5, 1, false, ((mkRat (922813) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (433807) 500000))⟩,
    ⟨6, 10, false, ((mkRat (440447) 500000))⟩,
    ⟨7, 2, false, ((mkRat (78649) 250000))⟩,
    ⟨7, 9, true, ((mkRat (666763) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (795807) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (27527) 31250))⟩,
    ⟨10, 0, true, ((mkRat (506711) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (48377) 100000))⟩,
    ⟨12, 5, false, ((mkRat (517211) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (387359) 500000))⟩,
    ⟨14, 7, false, ((mkRat (97023) 200000))⟩,
    ⟨15, 11, true, ((mkRat (12774) 15625))⟩,
    ⟨16, 12, true, ((mkRat (338059) 1000000))⟩,
    ⟨17, 0, false, ((mkRat (918729) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (17303) 20000))⟩,
    ⟨19, 12, false, ((mkRat (547303) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (272789) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (231853) 500000))⟩,
    ⟨22, 4, false, ((mkRat (221769) 500000))⟩,
    ⟨22, 5, true, ((mkRat (77041) 250000))⟩,
    ⟨23, 4, true, ((mkRat (227911) 1000000))⟩,
    ⟨24, 13, true, ((mkRat (363949) 500000))⟩,
    ⟨25, 6, true, ((mkRat (445919) 1000000))⟩,
    ⟨26, 12, false, ((mkRat (122789) 250000))⟩,
    ⟨27, 7, false, ((mkRat (236751) 500000))⟩,
    ⟨28, 1, false, ((mkRat (918729) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (50613) 500000))⟩,
    ⟨3, 3, false, ((mkRat (228607) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (775977) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (50613) 500000))⟩,
    ⟨5, 1, false, ((mkRat (227329) 250000))⟩,
    ⟨6, 8, true, ((mkRat (886003) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (440357) 500000))⟩,
    ⟨7, 2, false, ((mkRat (12551) 40000))⟩,
    ⟨7, 9, true, ((mkRat (133663) 200000))⟩,
    ⟨9, 9, false, ((mkRat (880691) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (273859) 500000))⟩,
    ⟨10, 1, true, ((mkRat (24763) 50000))⟩,
    ⟨12, 5, false, ((mkRat (51651) 100000))⟩,
    ⟨13, 6, false, ((mkRat (774393) 1000000))⟩,
    ⟨15, 11, true, ((mkRat (204887) 250000))⟩,
    ⟨16, 12, true, ((mkRat (6791) 20000))⟩,
    ⟨17, 0, false, ((mkRat (441353) 500000))⟩,
    ⟨18, 13, false, ((mkRat (86489) 100000))⟩,
    ⟨20, 7, true, ((mkRat (141073) 500000))⟩,
    ⟨22, 4, false, ((mkRat (220791) 500000))⟩,
    ⟨22, 5, true, ((mkRat (158839) 500000))⟩,
    ⟨23, 4, true, ((mkRat (116123) 500000))⟩,
    ⟨24, 13, true, ((mkRat (728371) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (223563) 500000))⟩,
    ⟨26, 12, false, ((mkRat (489481) 1000000))⟩,
    ⟨27, 7, false, ((mkRat (118211) 250000))⟩,
    ⟨28, 1, false, ((mkRat (441353) 500000))⟩,
    ⟨0, 2, true, ((mkRat (105357) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (113913) 500000))⟩,
    ⟨3, 10, true, ((mkRat (776959) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (105357) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (888081) 1000000))⟩,
    ⟨6, 10, false, ((mkRat (220013) 250000))⟩,
    ⟨7, 2, false, ((mkRat (38873) 125000))⟩,
    ⟨7, 9, true, ((mkRat (84383) 125000))⟩,
    ⟨9, 9, false, ((mkRat (879953) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (1794) 3125))⟩,
    ⟨10, 1, true, ((mkRat (65927) 125000))⟩,
    ⟨12, 5, false, ((mkRat (513519) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (30919) 40000))⟩,
    ⟨15, 11, true, ((mkRat (412779) 500000))⟩,
    ⟨16, 12, true, ((mkRat (344419) 1000000))⟩,
    ⟨17, 0, false, ((mkRat (881081) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (86397) 100000))⟩,
    ⟨20, 7, true, ((mkRat (36159) 125000))⟩,
    ⟨22, 4, false, ((mkRat (86953) 200000))⟩,
    ⟨22, 5, true, ((mkRat (16177) 50000))⟩,
    ⟨23, 4, true, ((mkRat (11831) 50000))⟩,
    ⟨24, 13, true, ((mkRat (365143) 500000))⟩,
    ⟨25, 6, true, ((mkRat (224521) 500000))⟩,
    ⟨26, 12, false, ((mkRat (484243) 1000000))⟩,
    ⟨26, 13, true, ((mkRat (183201) 250000))⟩,
    ⟨27, 7, false, ((mkRat (470421) 1000000))⟩,
    ⟨28, 1, false, ((mkRat (881081) 1000000))⟩],
    [((mkRat (1794) 3125), (mkRat (881081) 1000000)), ((mkRat (65927) 125000), (mkRat (881081) 1000000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (11831) 50000), (mkRat (86953) 200000)), ((mkRat (16177) 50000), (mkRat (513519) 1000000)), ((mkRat (224521) 500000), (mkRat (30919) 40000)), ((mkRat (36159) 125000), (mkRat (470421) 1000000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (484243) 1000000)), ((mkRat (183201) 250000), (mkRat (86397) 100000))]⟩⟩

def bittt_node_rmmppppmmmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-4708376031) 25000000000)),
    .box (0, 3, 6) true ((mkRat (-244445713) 5000000000)),
    .box (0, 3, 9) true ((mkRat (-72776521861) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-170933932627) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-7379208539) 50000000000)),
    .box (0, 6, 8) true ((mkRat (5410590807) 125000000000)),
    .box (0, 6, 9) true ((mkRat (-20252339493) 200000000000)),
    .box (0, 7, 9) true ((mkRat (-44935645709) 200000000000)),
    .box (0, 8, 9) true ((mkRat (-21278915759) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-86408494751) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-48075238643) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-77677907521) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-106558138359) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-58415631939) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-137403645707) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-193462977057) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-5364938493) 200000000000)),
    .box (2, 4, 9) false ((mkRat (2897706149) 50000000000)),
    .box (2, 5, 6) false ((mkRat (92753513289) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-44808727191) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-78612958239) 500000000000)),
    .box (2, 5, 9) false ((mkRat (26077413039) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (-17063792227) 62500000000)),
    .box (2, 8, 9) true ((mkRat (-109253962053) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-140524259939) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-49136325191) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-87071752923) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-81260174433) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-253959581751) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-1427006189) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-172518647181) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (83916427857) 1000000000000)),
    .box (5, 7, 9) true ((mkRat (-52118139003) 1000000000000)),
    .box (5, 8, 9) true ((mkRat (246955881) 125000000000)),
    .box (6, 7, 9) true ((mkRat (-44644420137) 500000000000)),
    .box (6, 8, 9) true ((mkRat (-8424766979) 125000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(0, 7, 9), [5], 6, ((0, 6, 7), true)⟩ true ((mkRat (78933141523) 125000000000))], ⟨[(.floor (0, 1, 3) false, ((mkRat (1794) 3125))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (10612407) 78125000))),
    (.floor (0, 1, 7) false, ((mkRat (796608657) 1562500000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (1066501079) 6250000000))),
    (.floor (0, 3, 4) true, ((mkRat (58071859951) 62500000000))),
    (.floor (0, 3, 7) true, ((mkRat (4551) 12500))),
    (.floor (0, 3, 8) true, ((mkRat (17246122151) 31250000000))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (7379208539) 50000000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [5], ((mkRat (279) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (161097070437) 1000000000000))),
    (.floor (1, 2, 4) true, ((mkRat (155547834221) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (8798283091) 15625000000))),
    (.floor (1, 2, 8) true, ((mkRat (36166883973) 62500000000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (37548797407) 200000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (3, 7, 9) true, ((mkRat (62943584213) 500000000000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (776303728561) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (881081) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (100366579953) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (34250261713) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (881081) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (988899902551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (786387450083) 1000000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (827683047417) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (116109660269) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (396536842897) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (101759242243) 250000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (238000332819) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (174168390097) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (64535702167) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (173246722307) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (138615091777) 200000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (7391388681) 12500000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (43191666609) 250000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (105173177557) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [22, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (199739) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 38, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (311887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [8, 15, 9, 14, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (30427) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 12, 14, 58], ⟨areaIndex (0, 4, 5), true, ((mkRat (82213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 68, 33, 6, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (211217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [67, 33, 31, 34, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (53219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 10, 42, 6, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (185429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 10, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (217829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [37, 11, 41, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (167177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [32, 18, 42, 9, 57], ⟨areaIndex (3, 7, 9), true, ((mkRat (222311) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 69, 27, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (137953) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [72, 14, 41, 68, 37, 69, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (104489) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [30, 16, 33, 10, 31, 77, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (63713) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 9), [32, 66, 73, 20, 9, 21, 52], ⟨areaIndex (1, 2, 9), true, ((mkRat (36443) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 7 9), [77, 79, 18, 22, 15, 23, 47], ⟨areaIndex (5, 7, 9), true, ((mkRat (62703) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 8 9), [14, 79, 19, 22, 15, 24, 47], ⟨areaIndex (5, 8, 9), true, ((mkRat (3893) 31250))⟩⟩,
    ⟨.relation (.six 6 7 0 4 8 9), [43, 16, 19, 39, 73, 45, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (673) 5000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 72, 19, 7, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (240871) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 70], ⟨areaIndex (0, 4, 6), false, ((mkRat (684683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [71, 70, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (82131) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [77, 15, 80], ⟨areaIndex (0, 7, 9), true, ((mkRat (64579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 81], ⟨areaIndex (0, 8, 9), true, ((mkRat (19411) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (156713) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 75, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (408311) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 83, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (426871) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [33, 71, 44], ⟨areaIndex (3, 5, 7), true, ((mkRat (146219) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 82], ⟨areaIndex (4, 6, 7), true, ((mkRat (1603) 5000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [17, 58], ⟨areaIndex (0, 6, 8), true, ((mkRat (149181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 76, 68, 2, 73, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (3517) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [54, 35, 15, 68, 6, 73], ⟨areaIndex (0, 4, 5), true, ((mkRat (168463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 4, 8, true⟩, [54, 35, 15, 68, 11, 90, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (166551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 9, false⟩, [54, 35, 15, 68, 86, 75], ⟨areaIndex (5, 7, 9), true, ((mkRat (66911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 8, 9, false⟩, [54, 35, 15, 68, 87, 83], ⟨areaIndex (5, 8, 9), true, ((mkRat (26351) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 17, 70, 74, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (50667) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [84, 78, 13, 95, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (105869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [56, 96, 14, 95, 10, 74], ⟨areaIndex (0, 5, 7), true, ((mkRat (116893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 96, 14, 95, 16, 92, 99], ⟨areaIndex (5, 6, 7), true, ((mkRat (121459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 87, 73, 85, 89, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (253729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 87, 73, 16, 92, 99], ⟨areaIndex (6, 7, 9), true, ((mkRat (184419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [58, 98, 15, 14, 11, 73], ⟨areaIndex (0, 4, 5), true, ((mkRat (178151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [58, 98, 15, 14, 52, 90, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (500911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [58, 98, 15, 14, 55, 41, 65], ⟨areaIndex (4, 5, 7), false, ((mkRat (588841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [106, 78, 33, 31, 6, 68], ⟨areaIndex (0, 3, 6), true, ((mkRat (2177) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [106, 78, 33, 31, 89, 91], ⟨areaIndex (3, 6, 7), true, ((mkRat (65051) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [106, 78, 33, 31, 61, 107], ⟨areaIndex (4, 6, 7), false, ((mkRat (54499) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 42, 103, 32, 0, 1, 3], ⟨areaIndex (0, 1, 9), true, ((mkRat (427) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [61, 42, 103, 32, 62, 37], ⟨areaIndex (3, 8, 9), false, ((mkRat (494571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [110, 104, 42, 40, 56, 93, 74], ⟨areaIndex (0, 8, 9), false, ((mkRat (468421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [109, 108, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (220401) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [101, 15, 97], ⟨areaIndex (0, 7, 9), true, ((mkRat (68743) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [14, 15, 98], ⟨areaIndex (0, 8, 9), true, ((mkRat (63551) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 103, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (439729) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [33, 109, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (344561) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (370419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [8, 15, 9, 14, 113], ⟨areaIndex (0, 3, 5), true, ((mkRat (49471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 14, 105, 74, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (23787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 73, 14, 113], ⟨areaIndex (0, 4, 5), true, ((mkRat (181033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 120, 33, 6, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (218431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 6, 7⟩), [117, 33, 31, 118, 106], ⟨areaIndex (3, 6, 7), true, ((mkRat (36403) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 122, 100, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (35587) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [88, 16, 33, 10, 31, 121, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (66603) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [117, 116, 42, 8, 32, 74, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (130251) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [121, 32, 115, 88, 15, 117, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (161477) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 116, 88, 15, 90, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (149601) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 4 8 9), [43, 16, 116, 119, 73, 99, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (187151) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 117, 116, 114, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (57517) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 123], ⟨areaIndex (0, 4, 6), false, ((mkRat (677469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [90, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (562947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [124, 123, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (457043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [56, 122, 14], ⟨areaIndex (4, 5, 8), false, ((mkRat (519041) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 129], ⟨areaIndex (0, 8, 9), true, ((mkRat (335601) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (159603) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 127, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (223251) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 131, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (94717) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [33, 124, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (360071) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 94, 129], ⟨areaIndex (4, 5, 8), true, ((mkRat (71029) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [42, 40, 130], ⟨areaIndex (4, 6, 7), true, ((mkRat (373151) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [17, 113], ⟨areaIndex (0, 6, 8), true, ((mkRat (9453) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 125, 120, 2, 73, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (113167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [132, 126, 13, 122, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (53003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [56, 141, 14, 122, 10, 74], ⟨areaIndex (0, 5, 7), true, ((mkRat (119543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 141, 14, 122, 16, 142, 99], ⟨areaIndex (5, 6, 7), true, ((mkRat (63877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 43, 136, 73, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (364473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 136, 73, 134, 138, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (285279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 136, 73, 16, 142, 99], ⟨areaIndex (6, 7, 9), true, ((mkRat (213839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [113, 129, 15, 14, 133, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (249553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [113, 129, 15, 14, 52, 139, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (24187) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [113, 129, 15, 14, 55, 41, 65], ⟨areaIndex (4, 5, 7), false, ((mkRat (291669) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [152, 126, 33, 31, 6, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (14163) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [152, 126, 33, 31, 138, 140], ⟨areaIndex (3, 6, 7), true, ((mkRat (31013) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [152, 126, 33, 31, 152], ⟨areaIndex (4, 5, 6), false, ((mkRat (14887) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [152, 126, 33, 31, 61, 153], ⟨areaIndex (4, 6, 7), false, ((mkRat (538679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [152, 126, 33, 31, 62, 135], ⟨areaIndex (4, 6, 8), false, ((mkRat (131593) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [157, 150, 42, 40, 56, 143, 74], ⟨areaIndex (0, 8, 9), false, ((mkRat (23213) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [155, 154, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (474673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 5), [146, 15, 128], ⟨areaIndex (0, 7, 9), true, ((mkRat (18701) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 149, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (471279) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 150], ⟨areaIndex (4, 6, 7), true, ((mkRat (399839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [133, 15, 9, 14, 159], ⟨areaIndex (0, 3, 5), true, ((mkRat (25179) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 73, 14, 159], ⟨areaIndex (0, 4, 5), true, ((mkRat (2854) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 164, 33, 6, 152], ⟨areaIndex (0, 3, 6), true, ((mkRat (113519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 148], ⟨areaIndex (1, 3, 4), true, ((mkRat (130407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 148, 32, 10, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (50593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 148, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (101203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 147, 33, 163, 156], ⟨areaIndex (3, 6, 7), true, ((mkRat (32959) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 136, 133, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (42241) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 165, 145, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (142659) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [163, 14, 99, 165, 41, 13, 158], ⟨areaIndex (0, 5, 7), true, ((mkRat (122239) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [137, 16, 33, 10, 31, 173, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (3357) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [173, 32, 161, 137, 15, 162, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (88273) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 136, 137, 15, 139, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (40403) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 162, 136, 160, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (310823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 166], ⟨areaIndex (0, 4, 6), false, ((mkRat (334431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [139, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (609661) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [170, 166, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (484833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [173, 15, 175], ⟨areaIndex (0, 7, 9), true, ((mkRat (78357) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 176], ⟨areaIndex (0, 8, 9), true, ((mkRat (86903) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 174], ⟨areaIndex (3, 4, 5), true, ((mkRat (8007) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 177, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (496823) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [33, 170, 147], ⟨areaIndex (3, 5, 7), true, ((mkRat (385549) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 144, 176], ⟨areaIndex (4, 5, 8), true, ((mkRat (367779) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 8, 9) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 8, 9), areaIndex (0, 6, 8), (mkRat (1023) 1000)⟩, [17, 159], ⟨areaIndex (0, 6, 8), true, ((mkRat (152383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 172, 164, 2, 73, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (113211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 35, 15, 164, 1, 167, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (22371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 17, 166, 171, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (20307) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [178, 174, 13, 165, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (106173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 186, 14, 165, 16, 163, 190], ⟨areaIndex (5, 6, 7), true, ((mkRat (130947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 43, 182, 73, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (176231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 182, 73, 180, 162, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (304751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 182, 73, 16, 163, 190], ⟨areaIndex (6, 7, 9), true, ((mkRat (114917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [159, 176, 15, 14, 179, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (261147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [159, 176, 15, 14, 52, 184, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (474557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [159, 176, 15, 14, 55, 41, 168], ⟨areaIndex (4, 5, 7), false, ((mkRat (144661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [159, 176, 15, 14, 56, 169], ⟨areaIndex (4, 5, 8), false, ((mkRat (103177) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [197, 174, 33, 31, 6, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (46653) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [197, 174, 33, 31, 162, 185], ⟨areaIndex (3, 6, 7), true, ((mkRat (83957) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [197, 174, 33, 31, 197], ⟨areaIndex (4, 5, 6), false, ((mkRat (288557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [197, 174, 33, 31, 61, 198], ⟨areaIndex (4, 6, 7), false, ((mkRat (534773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [197, 174, 33, 31, 62, 199], ⟨areaIndex (4, 6, 8), false, ((mkRat (16329) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 192, 201, 33, 6, 165, 10], ⟨areaIndex (0, 4, 6), true, ((mkRat (428391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 192, 201, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (73473) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [203, 195, 42, 40, 56, 187, 171], ⟨areaIndex (0, 8, 9), false, ((mkRat (9227) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [201, 200, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (494179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 73, 181], ⟨areaIndex (0, 4, 7), true, ((mkRat (351307) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 194, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (490751) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 195], ⟨areaIndex (4, 6, 7), true, ((mkRat (207917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [179, 15, 9, 14, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (131397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 73, 14, 207], ⟨areaIndex (0, 4, 5), true, ((mkRat (2872) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 212, 33, 6, 197], ⟨areaIndex (0, 3, 6), true, ((mkRat (233587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 193], ⟨areaIndex (1, 3, 4), true, ((mkRat (134851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 209, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (43797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 193, 32, 209, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (192551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 193, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (193447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 192, 33, 211, 202], ⟨areaIndex (3, 6, 7), true, ((mkRat (176223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 192, 33, 211, 206], ⟨areaIndex (4, 5, 6), true, ((mkRat (138419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 182, 179, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (180007) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 213, 191, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (17861) 125000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [211, 14, 190, 213, 41, 13, 204], ⟨areaIndex (0, 5, 7), true, ((mkRat (126279) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 214, 37, 205, 184, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (155513) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 5 6 9), [33, 181, 36, 223, 35, 16, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (47131) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [210, 182, 42, 179, 32, 221, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (307701) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [184, 2, 11, 222, 179, 189, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (237481) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [223, 32, 181, 183, 15, 210, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (184917) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 182, 183, 15, 184, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (42013) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [221, 32, 46, 6, 182, 210, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (394967) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 210, 182, 208, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (326157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [227, 2, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (466319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 214], ⟨areaIndex (0, 4, 6), false, ((mkRat (662313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [184, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (632899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [219, 214, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (50281) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 216, 230], ⟨areaIndex (0, 4, 7), true, ((mkRat (88369) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 225], ⟨areaIndex (0, 6, 9), true, ((mkRat (140131) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [223, 15, 228], ⟨areaIndex (0, 7, 9), true, ((mkRat (101049) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 229], ⟨areaIndex (0, 8, 9), true, ((mkRat (88513) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 220], ⟨areaIndex (3, 4, 5), true, ((mkRat (324419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 226, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (493701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 231, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (512157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [33, 219, 192], ⟨areaIndex (3, 5, 7), true, ((mkRat (40017) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 225], ⟨areaIndex (3, 5, 9), true, ((mkRat (140131) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 188, 229], ⟨areaIndex (4, 5, 8), true, ((mkRat (374263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 222, 212, 2, 216, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (113431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 244, 15, 212, 1, 215, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (56427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 237, 214, 221, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (12847) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [233, 220, 13, 213, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (106303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 245, 14, 213, 16, 211, 248], ⟨areaIndex (5, 6, 7), true, ((mkRat (66561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 43, 239, 216, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (173011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 239, 216, 235, 241, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (319941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 239, 216, 16, 211, 248], ⟨areaIndex (6, 7, 9), true, ((mkRat (119911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [207, 229, 15, 14, 232, 111], ⟨areaIndex (0, 1, 5), true, ((mkRat (137039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [207, 229, 15, 14, 234, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (267479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [207, 229, 15, 14, 11, 216], ⟨areaIndex (0, 4, 5), true, ((mkRat (184041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [207, 229, 15, 14, 52, 242, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (234111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [207, 229, 15, 14, 55, 41, 217], ⟨areaIndex (4, 5, 7), false, ((mkRat (114891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [207, 229, 15, 14, 56, 218], ⟨areaIndex (4, 5, 8), false, ((mkRat (51233) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [257, 220, 33, 31, 6, 255], ⟨areaIndex (0, 3, 6), true, ((mkRat (118839) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [257, 220, 33, 31, 241, 243], ⟨areaIndex (3, 6, 7), true, ((mkRat (177543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [257, 220, 33, 31, 257], ⟨areaIndex (4, 5, 6), false, ((mkRat (141111) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [257, 220, 33, 31, 61, 258], ⟨areaIndex (4, 6, 7), false, ((mkRat (531801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [257, 220, 33, 31, 62, 259], ⟨areaIndex (4, 6, 8), false, ((mkRat (259757) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 252, 32, 6, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (219567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 250, 261, 33, 6, 256, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (434029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 250, 261, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (36519) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [263, 253, 42, 40, 56, 224, 221], ⟨areaIndex (0, 8, 9), false, ((mkRat (228509) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [227, 254, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (1461) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [261, 260, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (508221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 265, 238], ⟨areaIndex (0, 4, 7), true, ((mkRat (716763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 252, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (505941) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 253], ⟨areaIndex (4, 6, 7), true, ((mkRat (212911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [269, 15, 111, 14, 268], ⟨areaIndex (0, 1, 5), true, ((mkRat (69291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [234, 15, 9, 14, 268], ⟨areaIndex (0, 3, 5), true, ((mkRat (135007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 265, 14, 268], ⟨areaIndex (0, 4, 5), true, ((mkRat (11619) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 275, 33, 6, 257], ⟨areaIndex (0, 3, 6), true, ((mkRat (119091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 251], ⟨areaIndex (1, 3, 4), true, ((mkRat (137361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 271, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (55221) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 251, 32, 271, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (46583) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 251, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (188643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 250, 33, 273, 262], ⟨areaIndex (3, 6, 7), true, ((mkRat (184187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 250, 33, 273, 267], ⟨areaIndex (4, 5, 6), true, ((mkRat (142341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 239, 234, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (46397) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 276, 249, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (28657) 200000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [273, 14, 248, 276, 41, 13, 264], ⟨areaIndex (0, 5, 7), true, ((mkRat (129653) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 277, 37, 266, 242, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (4967) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [272, 239, 42, 234, 32, 284, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (321847) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [283, 239, 40, 14, 246, 287, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (3037) 31250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [242, 274, 11, 285, 234, 247, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (48911) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [286, 32, 238, 240, 15, 272, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (96187) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 239, 240, 15, 242, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (173061) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [284, 32, 46, 6, 239, 272, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (102009) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 272, 239, 270, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (67351) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [290, 274, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (476137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [31, 52, 277], ⟨areaIndex (0, 4, 6), false, ((mkRat (328859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [242, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (648233) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [282, 277, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (515369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 279, 293], ⟨areaIndex (0, 4, 7), true, ((mkRat (2256) 3125))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 289], ⟨areaIndex (0, 6, 9), true, ((mkRat (17699) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [286, 15, 291], ⟨areaIndex (0, 7, 9), true, ((mkRat (415027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 292], ⟨areaIndex (0, 8, 9), true, ((mkRat (359061) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 283], ⟨areaIndex (3, 4, 5), true, ((mkRat (328341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 288, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (507847) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 294, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (104551) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [33, 282, 250], ⟨areaIndex (3, 5, 7), true, ((mkRat (410309) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 289], ⟨areaIndex (3, 5, 9), true, ((mkRat (17699) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 246, 292], ⟨areaIndex (4, 5, 8), true, ((mkRat (94873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 285, 275, 274, 279, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (113797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 307, 15, 275, 1, 278, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (56709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 300, 277, 284, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (103403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [296, 283, 13, 276, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (26599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 308, 14, 276, 16, 273, 311], ⟨areaIndex (5, 6, 7), true, ((mkRat (134467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 43, 302, 279, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (341013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 302, 279, 298, 304, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (330349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 302, 279, 16, 273, 311], ⟨areaIndex (6, 7, 9), true, ((mkRat (246581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [268, 292, 15, 14, 295, 111], ⟨areaIndex (0, 1, 5), true, ((mkRat (8771) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [268, 292, 15, 14, 297, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (54627) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [268, 292, 15, 14, 11, 279], ⟨areaIndex (0, 4, 5), true, ((mkRat (46543) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [268, 292, 15, 14, 52, 305, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (46113) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [268, 292, 15, 14, 55, 41, 280], ⟨areaIndex (4, 5, 7), false, ((mkRat (56983) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [268, 292, 15, 14, 56, 281], ⟨areaIndex (4, 5, 8), false, ((mkRat (127173) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [320, 283, 33, 31, 6, 318], ⟨areaIndex (0, 3, 6), true, ((mkRat (121237) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [320, 283, 33, 31, 304, 306], ⟨areaIndex (3, 6, 7), true, ((mkRat (46293) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [320, 283, 33, 31, 320], ⟨areaIndex (4, 5, 6), false, ((mkRat (27513) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [320, 283, 33, 31, 61, 321], ⟨areaIndex (4, 6, 7), false, ((mkRat (528389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [320, 283, 33, 31, 62, 322], ⟨areaIndex (4, 6, 8), false, ((mkRat (516111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 315, 32, 6, 299], ⟨areaIndex (0, 4, 9), true, ((mkRat (27697) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 313, 324, 33, 6, 319, 299], ⟨areaIndex (0, 4, 6), true, ((mkRat (439389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 313, 324, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (72769) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [326, 316, 42, 40, 56, 287, 284], ⟨areaIndex (0, 8, 9), false, ((mkRat (226631) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [290, 317, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (477891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [324, 323, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (260323) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 328, 301], ⟨areaIndex (0, 4, 7), true, ((mkRat (729603) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 315, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (516349) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 316], ⟨areaIndex (4, 6, 7), true, ((mkRat (432581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [332, 15, 111, 14, 331], ⟨areaIndex (0, 1, 5), true, ((mkRat (141859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [297, 15, 9, 14, 331], ⟨areaIndex (0, 3, 5), true, ((mkRat (137699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 328, 14, 331], ⟨areaIndex (0, 4, 5), true, ((mkRat (187857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 338, 33, 6, 320], ⟨areaIndex (0, 3, 6), true, ((mkRat (242931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 314], ⟨areaIndex (1, 3, 4), true, ((mkRat (278757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 334, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (222607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 314, 32, 334, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (181311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 314, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (184907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 313, 33, 336, 325], ⟨areaIndex (3, 6, 7), true, ((mkRat (95837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 313, 33, 336, 330], ⟨areaIndex (4, 5, 6), true, ((mkRat (144939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 302, 297, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (189413) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 339, 312, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (143651) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [336, 14, 311, 339, 41, 13, 327], ⟨areaIndex (0, 5, 7), true, ((mkRat (132343) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 340, 37, 329, 305, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (161723) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [335, 302, 42, 297, 32, 347, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (332001) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [346, 302, 40, 14, 309, 350, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (99731) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [335, 337, 334, 348, 333, 310, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (239769) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [305, 337, 11, 348, 297, 310, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (250149) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [349, 32, 301, 303, 15, 335, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (39761) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 302, 303, 15, 305, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (1417) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [347, 32, 46, 6, 302, 335, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (208799) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 335, 302, 333, 43, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (344751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [353, 337, 349], ⟨areaIndex (0, 1, 7), true, ((mkRat (513971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [354, 337, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (30313) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [305, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (658831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [345, 340, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (105521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 342, 357], ⟨areaIndex (0, 4, 7), true, ((mkRat (146641) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 352], ⟨areaIndex (0, 6, 9), true, ((mkRat (285731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [349, 15, 355], ⟨areaIndex (0, 7, 9), true, ((mkRat (106037) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 356], ⟨areaIndex (0, 8, 9), true, ((mkRat (581) 1600))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 346], ⟨areaIndex (3, 4, 5), true, ((mkRat (330939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 351, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (518001) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 358, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (530751) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 352], ⟨areaIndex (3, 5, 9), true, ((mkRat (285731) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [42, 309, 355], ⟨areaIndex (4, 5, 7), true, ((mkRat (202801) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [43, 309, 356], ⟨areaIndex (4, 5, 8), true, ((mkRat (191961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 348, 338, 337, 342, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (114131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 370, 15, 338, 1, 341, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (7117) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 364, 340, 347, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (103833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [55, 371, 349, 339, 4, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (53249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 372, 14, 339, 16, 336, 375], ⟨areaIndex (5, 6, 7), true, ((mkRat (135387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 43, 366, 342, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (336949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 43, 366, 342, 362, 368, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (338559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 43, 366, 342, 16, 336, 375], ⟨areaIndex (6, 7, 9), true, ((mkRat (62881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [331, 356, 15, 14, 360, 111], ⟨areaIndex (0, 1, 5), true, ((mkRat (143319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [331, 356, 15, 14, 361, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (69393) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [331, 356, 15, 14, 11, 342], ⟨areaIndex (0, 4, 5), true, ((mkRat (47017) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [331, 356, 15, 14, 52, 369, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (113779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [331, 356, 15, 14, 55, 41, 343], ⟨areaIndex (4, 5, 7), false, ((mkRat (22633) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [331, 356, 15, 14, 56, 344], ⟨areaIndex (4, 5, 8), false, ((mkRat (505569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [384, 346, 33, 31, 6, 382], ⟨areaIndex (0, 3, 6), true, ((mkRat (49317) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [384, 346, 33, 31, 384], ⟨areaIndex (4, 5, 6), false, ((mkRat (67279) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [384, 346, 33, 31, 61, 385], ⟨areaIndex (4, 6, 7), false, ((mkRat (105079) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [384, 346, 33, 31, 62, 386], ⟨areaIndex (4, 6, 8), false, ((mkRat (102627) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 42, 379, 32, 0, 1, 359], ⟨areaIndex (0, 1, 9), true, ((mkRat (26757) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 379, 32, 6, 363], ⟨areaIndex (0, 4, 9), true, ((mkRat (22309) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 377, 345, 33, 6, 383, 363], ⟨areaIndex (0, 4, 6), true, ((mkRat (110871) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 377, 345, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (14517) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [389, 380, 42, 40, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (23343) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [389, 380, 42, 40, 56, 350, 347], ⟨areaIndex (0, 8, 9), false, ((mkRat (112539) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [354, 381, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (121617) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [345, 387, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (531259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 392, 365], ⟨areaIndex (0, 4, 7), true, ((mkRat (370119) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 379, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (524559) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 380], ⟨areaIndex (4, 6, 7), true, ((mkRat (109381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [397, 15, 391, 14, 396], ⟨areaIndex (0, 1, 5), true, ((mkRat (36181) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [361, 15, 9, 14, 396], ⟨areaIndex (0, 3, 5), true, ((mkRat (4367) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 392, 14, 396], ⟨areaIndex (0, 4, 5), true, ((mkRat (94733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 403, 33, 6, 384], ⟨areaIndex (0, 3, 6), true, ((mkRat (246977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 378], ⟨areaIndex (1, 3, 4), true, ((mkRat (282119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 399, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (112017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 378, 32, 399, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (35443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 378, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (291) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 377, 33, 401, 388], ⟨areaIndex (3, 6, 7), true, ((mkRat (6187) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 377, 33, 401, 394], ⟨areaIndex (4, 5, 6), true, ((mkRat (146809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 366, 361, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (19217) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [42, 366, 407, 46, 395], ⟨areaIndex (4, 8, 9), true, ((mkRat (93571) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 404, 376, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (35989) 250000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [401, 14, 375, 404, 41, 13, 390], ⟨areaIndex (0, 5, 7), true, ((mkRat (13449) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 405, 37, 393, 369, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (10243) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [400, 366, 42, 361, 32, 412, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (84993) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [411, 366, 40, 14, 373, 416, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (10171) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [400, 402, 399, 414, 398, 374, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (2457) 10000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [369, 402, 11, 414, 361, 374, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (50913) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [415, 32, 365, 367, 15, 400, 52], ⟨areaIndex (5, 7, 9), true, ((mkRat (101961) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 366, 367, 15, 369, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (180181) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [412, 32, 46, 6, 366, 400, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (425297) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 400, 366, 398, 413, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (351609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [419, 402, 415], ⟨areaIndex (0, 1, 7), true, ((mkRat (262457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [420, 402, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (492289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [369, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [410, 405, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (537961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 407, 423], ⟨areaIndex (0, 4, 7), true, ((mkRat (742331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 13, 418], ⟨areaIndex (0, 6, 9), true, ((mkRat (28771) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [415, 15, 421], ⟨areaIndex (0, 7, 9), true, ((mkRat (107853) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 422], ⟨areaIndex (0, 8, 9), true, ((mkRat (366181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 411], ⟨areaIndex (3, 4, 5), true, ((mkRat (332809) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 417, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (131493) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 424, 413], ⟨areaIndex (3, 4, 8), true, ((mkRat (26909) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 418], ⟨areaIndex (3, 5, 9), true, ((mkRat (28771) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [42, 373, 421], ⟨areaIndex (4, 5, 7), true, ((mkRat (411053) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [413, 373, 422], ⟨areaIndex (4, 5, 8), true, ((mkRat (387883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 414, 403, 402, 407, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (114409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [54, 436, 15, 403, 1, 406, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (114249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [54, 436, 15, 403, 412, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (7967) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 430, 405, 412, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [55, 437, 415, 404, 4, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (106717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 438, 14, 404, 16, 401, 442], ⟨areaIndex (5, 6, 7), true, ((mkRat (68031) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 413, 432, 407, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (166661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 413, 432, 407, 428, 434, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (86353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 413, 432, 407, 16, 401, 442], ⟨areaIndex (6, 7, 9), true, ((mkRat (127611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [396, 422, 15, 14, 426, 391], ⟨areaIndex (0, 1, 5), true, ((mkRat (145927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [396, 422, 15, 14, 427, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (14057) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [396, 422, 15, 14, 11, 407], ⟨areaIndex (0, 4, 5), true, ((mkRat (189661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 6, false⟩, [396, 422, 15, 14, 416, 430], ⟨areaIndex (0, 5, 6), true, ((mkRat (93297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [396, 422, 15, 14, 52, 435, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (224949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [396, 422, 15, 14, 55, 41, 408], ⟨areaIndex (4, 5, 7), false, ((mkRat (562473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [396, 422, 15, 14, 56, 409], ⟨areaIndex (4, 5, 8), false, ((mkRat (251479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [452, 411, 33, 31, 6, 449], ⟨areaIndex (0, 3, 6), true, ((mkRat (250183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [452, 411, 33, 31, 452], ⟨areaIndex (4, 5, 6), false, ((mkRat (131949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [452, 411, 33, 31, 61, 453], ⟨areaIndex (4, 6, 7), false, ((mkRat (522759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [452, 411, 33, 31, 62, 454], ⟨areaIndex (4, 6, 8), false, ((mkRat (127627) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 42, 446, 32, 0, 1, 425], ⟨areaIndex (0, 1, 9), true, ((mkRat (8621) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 446, 32, 6, 429], ⟨areaIndex (0, 4, 9), true, ((mkRat (44863) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 444, 410, 33, 6, 450, 429], ⟨areaIndex (0, 4, 6), true, ((mkRat (446741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 444, 410, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (1449) 4000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [457, 447, 42, 40, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (290917) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [457, 447, 42, 40, 56, 416, 412], ⟨areaIndex (0, 8, 9), false, ((mkRat (447551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [420, 448, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (123373) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [410, 455, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (541167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 460, 431], ⟨areaIndex (0, 4, 7), true, ((mkRat (748727) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 451, 418], ⟨areaIndex (0, 6, 9), true, ((mkRat (288007) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 446, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (132853) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 447], ⟨areaIndex (4, 6, 7), true, ((mkRat (220611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [465, 15, 459, 14, 464], ⟨areaIndex (0, 1, 5), true, ((mkRat (147331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [427, 15, 9, 14, 464], ⟨areaIndex (0, 3, 5), true, ((mkRat (35347) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 460, 14, 464], ⟨areaIndex (0, 4, 5), true, ((mkRat (190823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 8, 9⟩), [14, 468, 15, 416, 464], ⟨areaIndex (0, 5, 6), true, ((mkRat (46951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 472, 33, 6, 452], ⟨areaIndex (0, 3, 6), true, ((mkRat (250521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 467, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (225173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 445, 32, 467, 6], ⟨areaIndex (4, 7, 9), false, ((mkRat (173661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [62, 445, 32, 11, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (17917) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 444, 33, 470, 456], ⟨areaIndex (3, 6, 7), true, ((mkRat (2543) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 444, 33, 470, 462], ⟨areaIndex (4, 5, 6), true, ((mkRat (29641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 432, 427, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (24281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [42, 432, 476, 46, 463], ⟨areaIndex (4, 8, 9), true, ((mkRat (94521) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 473, 443, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (36057) 250000))⟩⟩,
    ⟨.relation (.six 0 5 4 6 7 8), [470, 14, 442, 473, 41, 474, 458], ⟨areaIndex (0, 5, 7), true, ((mkRat (136411) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 475, 37, 461, 435, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (82899) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [469, 432, 42, 427, 32, 481, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (346339) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [480, 432, 40, 14, 439, 485, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (103253) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [469, 471, 467, 483, 466, 440, 52], ⟨areaIndex (1, 5, 7), true, ((mkRat (250893) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [435, 471, 11, 483, 427, 440, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (258437) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 432, 433, 15, 435, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (91297) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 7 8 9), [481, 40, 46, 461, 432, 470, 458], ⟨areaIndex (0, 7, 9), true, ((mkRat (108313) 250000))⟩⟩,
    ⟨.relation (.six 4 6 5 7 8 9), [441, 40, 46, 480, 490, 470, 458], ⟨areaIndex (5, 7, 9), true, ((mkRat (6501) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 469, 432, 466, 482, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (89397) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [483, 472, 471], ⟨areaIndex (0, 1, 3), true, ((mkRat (114867) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [488, 471, 484], ⟨areaIndex (0, 1, 7), true, ((mkRat (106927) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [489, 471, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (31173) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [435, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (42141) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [479, 475, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (546961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 476, 491], ⟨areaIndex (0, 4, 7), true, ((mkRat (30057) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 474, 487], ⟨areaIndex (0, 6, 9), true, ((mkRat (58031) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [484, 15, 492], ⟨areaIndex (0, 7, 9), true, ((mkRat (437443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 490], ⟨areaIndex (0, 8, 9), true, ((mkRat (184297) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 480], ⟨areaIndex (3, 4, 5), true, ((mkRat (66841) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 486, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (532339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 493, 482], ⟨areaIndex (3, 4, 8), true, ((mkRat (545109) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 487], ⟨areaIndex (3, 5, 9), true, ((mkRat (289253) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 7, 9)), [42, 439, 492], ⟨areaIndex (4, 5, 7), true, ((mkRat (415441) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [482, 439, 490], ⟨areaIndex (4, 5, 8), true, ((mkRat (97881) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 483, 472, 471, 476, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (22927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 7, 8, false⟩, [54, 506, 15, 472, 481, 37, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (128383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 500, 475, 481, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (13047) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 2, 3, false⟩, [55, 507, 484, 473, 4, 26, 29], ⟨areaIndex (2, 3, 5), true, ((mkRat (106913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [56, 508, 14, 473, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (6171) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 508, 14, 473, 16, 470, 511], ⟨areaIndex (5, 6, 7), true, ((mkRat (136571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [56, 482, 502, 476, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (329959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 482, 502, 476, 498, 504, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (175647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 482, 502, 476, 16, 470, 511], ⟨areaIndex (6, 7, 9), true, ((mkRat (258071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 1, true⟩, [464, 490, 15, 14, 496, 459], ⟨areaIndex (0, 1, 5), true, ((mkRat (37107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [464, 490, 15, 14, 497, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (1777) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [464, 490, 15, 14, 11, 476], ⟨areaIndex (0, 4, 5), true, ((mkRat (191001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 6, false⟩, [464, 490, 15, 14, 485, 500], ⟨areaIndex (0, 5, 6), true, ((mkRat (18949) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [464, 490, 15, 14, 52, 505, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (445321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [464, 490, 15, 14, 55, 41, 477], ⟨areaIndex (4, 5, 7), false, ((mkRat (279801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 8, false⟩, [464, 490, 15, 14, 56, 478], ⟨areaIndex (4, 5, 8), false, ((mkRat (125177) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [522, 480, 33, 31, 6, 519], ⟨areaIndex (0, 3, 6), true, ((mkRat (126709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, false⟩, [522, 480, 33, 31, 52, 513], ⟨areaIndex (0, 4, 6), false, ((mkRat (640297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [522, 480, 33, 31, 522], ⟨areaIndex (4, 5, 6), false, ((mkRat (259321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [522, 480, 33, 31, 61, 523], ⟨areaIndex (4, 6, 7), false, ((mkRat (520409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [522, 480, 33, 31, 62, 524], ⟨areaIndex (4, 6, 8), false, ((mkRat (254081) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [61, 42, 516, 32, 494, 1, 495], ⟨areaIndex (0, 1, 9), true, ((mkRat (6777) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 516, 32, 6, 499], ⟨areaIndex (0, 4, 9), true, ((mkRat (45107) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 514, 479, 33, 6, 520, 499], ⟨areaIndex (0, 4, 6), true, ((mkRat (112407) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 514, 479, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (361741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [528, 517, 42, 40, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (580267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [528, 517, 42, 40, 56, 485, 481], ⟨areaIndex (0, 8, 9), false, ((mkRat (445279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 7, false⟩, [528, 517, 42, 40, 528], ⟨areaIndex (4, 7, 9), false, ((mkRat (84669) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 6, 8, true⟩, [528, 517, 42, 40, 529, 511], ⟨areaIndex (6, 8, 9), false, ((mkRat (307887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [489, 518, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (99973) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [479, 525, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (274929) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 531, 501], ⟨areaIndex (0, 4, 7), true, ((mkRat (377989) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 521, 487], ⟨areaIndex (0, 6, 9), true, ((mkRat (145499) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 516, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (268647) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 517], ⟨areaIndex (4, 6, 7), true, ((mkRat (444071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [538, 15, 530, 14, 535], ⟨areaIndex (0, 1, 5), true, ((mkRat (74847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [497, 15, 9, 14, 535], ⟨areaIndex (0, 3, 5), true, ((mkRat (28577) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 531, 14, 535], ⟨areaIndex (0, 4, 5), true, ((mkRat (48013) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 8, 9⟩), [14, 541, 15, 485, 535], ⟨areaIndex (0, 5, 6), true, ((mkRat (19081) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 545, 33, 6, 522], ⟨areaIndex (0, 3, 6), true, ((mkRat (253721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 1, 25, 6, 515], ⟨areaIndex (1, 3, 4), true, ((mkRat (9003) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 540, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (113073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 514, 33, 543, 527], ⟨areaIndex (3, 6, 7), true, ((mkRat (104117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 514, 33, 543, 533], ⟨areaIndex (4, 5, 6), true, ((mkRat (149277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 502, 497, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (196099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [42, 502, 550, 46, 534], ⟨areaIndex (4, 8, 9), true, ((mkRat (95319) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 546, 512, 1, 22, 6, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (144473) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 6 7 8 9), [511, 15, 46, 547, 517, 14, 537], ⟨areaIndex (0, 5, 7), true, ((mkRat (69149) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 548, 37, 532, 505, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (33509) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [542, 502, 42, 497, 32, 553, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (175889) 500000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [552, 502, 40, 14, 509, 557, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (52251) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 502, 503, 15, 505, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (92289) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 7 8 9), [553, 40, 46, 532, 502, 543, 529], ⟨areaIndex (0, 7, 9), true, ((mkRat (440281) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 5 7 8 9), [510, 40, 46, 552, 560, 543, 529], ⟨areaIndex (5, 7, 9), true, ((mkRat (212113) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 542, 502, 539, 554, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (362659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [505, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (136237) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [551, 548, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (110991) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [42, 550, 561], ⟨areaIndex (0, 4, 7), true, ((mkRat (759427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 547, 559], ⟨areaIndex (0, 6, 9), true, ((mkRat (292907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [556, 15, 562], ⟨areaIndex (0, 7, 9), true, ((mkRat (443411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 560], ⟨areaIndex (0, 8, 9), true, ((mkRat (185289) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 33, 552], ⟨areaIndex (3, 4, 5), true, ((mkRat (335277) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [32, 558, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (268889) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 563, 554], ⟨areaIndex (3, 4, 8), true, ((mkRat (275489) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [554, 509, 560], ⟨areaIndex (4, 5, 8), true, ((mkRat (98633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [48, 555, 545, 544, 550, 25, 32], ⟨areaIndex (4, 5, 9), true, ((mkRat (7177) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 567, 548, 553, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (13073) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [526, 552, 547, 546, 4, 26, 28], ⟨areaIndex (2, 3, 5), true, ((mkRat (26779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 6, 7, false⟩, [56, 573, 14, 546, 16, 543, 575], ⟨areaIndex (5, 6, 7), true, ((mkRat (136973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [56, 554, 569, 550, 565, 571, 37], ⟨areaIndex (3, 7, 9), true, ((mkRat (5568) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 554, 569, 550, 16, 543, 575], ⟨areaIndex (6, 7, 9), true, ((mkRat (260347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 3, false⟩, [535, 560, 15, 14, 564, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (143609) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 4, true⟩, [535, 560, 15, 14, 11, 550], ⟨areaIndex (0, 4, 5), true, ((mkRat (192179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 0, 6, false⟩, [535, 560, 15, 14, 557, 567], ⟨areaIndex (0, 5, 6), true, ((mkRat (12021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [535, 560, 15, 14, 52, 572, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (220661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [535, 560, 15, 14, 55, 41, 536], ⟨areaIndex (4, 5, 7), false, ((mkRat (111363) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [583, 552, 33, 31, 6, 580], ⟨areaIndex (0, 3, 6), true, ((mkRat (10253) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [583, 552, 33, 31, 61, 584], ⟨areaIndex (4, 6, 7), false, ((mkRat (259129) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [61, 42, 578, 32, 6, 566], ⟨areaIndex (0, 4, 9), true, ((mkRat (226609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [63, 577, 551, 33, 6, 581, 566], ⟨areaIndex (0, 4, 6), true, ((mkRat (113027) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 3, 7, true⟩, [63, 577, 551, 33, 63], ⟨areaIndex (3, 6, 7), false, ((mkRat (361339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 7, true⟩, [586, 579, 42, 40, 55, 16], ⟨areaIndex (0, 7, 9), false, ((mkRat (28941) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [586, 579, 42, 40, 56, 557, 553], ⟨areaIndex (0, 8, 9), false, ((mkRat (443189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 7, false⟩, [586, 579, 42, 40, 586], ⟨areaIndex (4, 7, 9), false, ((mkRat (164911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [551, 585, 16], ⟨areaIndex (0, 3, 7), true, ((mkRat (557559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 587, 568], ⟨areaIndex (0, 4, 7), true, ((mkRat (38151) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [15, 582, 559], ⟨areaIndex (0, 6, 9), true, ((mkRat (29367) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [32, 578, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (33897) 62500))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [42, 40, 579], ⟨areaIndex (4, 6, 7), true, ((mkRat (446347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [564, 15, 9, 14, 591], ⟨areaIndex (0, 3, 5), true, ((mkRat (72143) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [11, 15, 587, 14, 591], ⟨areaIndex (0, 4, 5), true, ((mkRat (193183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 8, 9⟩), [14, 595, 15, 557, 591], ⟨areaIndex (0, 5, 6), true, ((mkRat (48391) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [583, 48, 549, 598, 6], ⟨areaIndex (1, 3, 5), false, ((mkRat (65803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [31, 598, 33, 6, 583], ⟨areaIndex (0, 3, 6), true, ((mkRat (256611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [32, 594, 42, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (56773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [31, 577, 33, 597, 589], ⟨areaIndex (4, 5, 6), true, ((mkRat (37533) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [37, 569, 564, 46, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (7911) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [42, 569, 603, 46, 590], ⟨areaIndex (4, 8, 9), true, ((mkRat (24007) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [601, 51, 20, 599, 576, 1, 6], ⟨areaIndex (1, 2, 5), false, ((mkRat (133889) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [41, 602, 37, 588, 572, 16, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (169053) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 9), [604, 569, 40, 14, 574, 608, 56], ⟨areaIndex (5, 6, 9), true, ((mkRat (21107) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [14, 32, 569, 570, 15, 572, 52], ⟨areaIndex (5, 8, 9), true, ((mkRat (186203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [590, 62, 605, 32, 569, 596, 6], ⟨areaIndex (7, 8, 9), false, ((mkRat (48913) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 46, 596, 569, 593, 606, 55], ⟨areaIndex (3, 8, 9), true, ((mkRat (1147) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [572, 6, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (343527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 600, 609], ⟨areaIndex (0, 6, 9), true, ((mkRat (295317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [14, 15, 610], ⟨areaIndex (0, 8, 9), true, ((mkRat (372203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [32, 612, 606], ⟨areaIndex (3, 4, 8), true, ((mkRat (139017) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [33, 36, 609], ⟨areaIndex (3, 5, 9), true, ((mkRat (58307) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [606, 574, 610], ⟨areaIndex (4, 5, 8), true, ((mkRat (397063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [54, 617, 15, 598, 613, 591], ⟨areaIndex (0, 5, 8), false, ((mkRat (160089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [54, 36, 614, 602, 605, 37, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (26193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [56, 618, 14, 599, 603, 591], ⟨areaIndex (0, 5, 9), false, ((mkRat (1427) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 4, false⟩, [56, 606, 615, 603, 49, 59], ⟨areaIndex (1, 4, 9), false, ((mkRat (33397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [56, 606, 615, 603, 6, 62], ⟨areaIndex (3, 4, 9), false, ((mkRat (171379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [56, 606, 615, 603, 16, 597, 620], ⟨areaIndex (6, 7, 9), true, ((mkRat (131101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 3, 4, true⟩, [591, 610, 15, 14, 52, 616, 32], ⟨areaIndex (3, 4, 5), false, ((mkRat (437671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 5, 4, 7, false⟩, [591, 610, 15, 14, 55, 41, 592], ⟨areaIndex (4, 5, 7), false, ((mkRat (554131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 7, false⟩, [625, 604, 33, 31, 61, 626], ⟨areaIndex (4, 6, 7), false, ((mkRat (51623) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 8, true⟩, [627, 624, 42, 40, 56, 608, 605], ⟨areaIndex (0, 8, 9), false, ((mkRat (441241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 7, false⟩, [627, 624, 42, 40, 627], ⟨areaIndex (4, 7, 9), false, ((mkRat (40257) 250000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 2 3 true false,
    .rectangle 2 8 false false,
    .rectangle 2 10 true false,
    .rectangle 2 12 true true,
    .rectangle 1 5 false false,
    .rectangle 3 9 true true,
    .rectangle 3 13 true true,
    .rectangle 3 13 false false,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false false,
    .rectangle 9 12 false true,
    .rectangle 10 13 false true,
    .rectangle 11 12 true true,
    .rectangle 4 11 true true,
    .rectangle 5 10 true false,
    .rectangle 4 13 true false,
    .rectangle 5 12 true true,
    .rectangle 0 1 true false,
    .rectangle 0 3 false true,
    .rectangle 0 12 true true,
    .rectangle 0 4 true true,
    .relation (.contact 0),
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 12]), (-1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 12]), (1, [.coordinate 13]), (-1, [.area (3, 4, 9) false])],
    .identity [(-1, [.coordinate 2, .coordinate 8]), (1, [.coordinate 2, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (1, [.coordinate 9]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.coordinate 11]), (-1, [.area (3, 7, 8) true])],
    .identity [(-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 8]), (-1, [.coordinate 8, .coordinate 13]), (1, [.coordinate 9, .coordinate 12]), (-1, [.coordinate 12]), (-1, [.area (4, 7, 9) false])],
    .identity [(1, [.coordinate 0, .coordinate 1]), (-1, [.coordinate 0, .coordinate 4]), (-1, [.coordinate 1, .coordinate 5]), (-1, [.area (1, 2, 5) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 12]), (-1, [.area (1, 4, 9) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(-1, [.coordinate 1]), (1, [.area (0, 2, 4) true])],
    .identity [(1, [.coordinate 0]), (-1, [.area (0, 1, 3) false])],
    .identity [(1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) true])],
    .identity [(-1, [.coordinate 4, .coordinate 11]), (1, [.coordinate 5, .coordinate 10]), (-1, [.area (0, 5, 8) false])],
    .identity [(1, [.coordinate 4, .coordinate 13]), (-1, [.coordinate 5, .coordinate 12]), (-1, [.area (0, 5, 9) true])],
    .identity [(1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (7, 8, 9) true])]], [99, 240, 493, 493, 240, 272, 615, 393, 78, 878, 878, 1000, 1000, 741, 741, 548, 548, 704, 704, 272, 845, 845, 272, 27, 240, 493, 615, 272, 845, 99, 27, 27, 356, 548, 704, 385], [((mkRat (98108580497637) 500000000000), []), ((mkRat (143001) 500000), [0]), ((mkRat (-19413) 200000), [1]), ((mkRat (22067) 200000), [2]), ((mkRat (-746867) 1000000), [3]), (1, [3, 13]), ((mkRat (-40083) 125000), [4]), ((mkRat (2242) 15625), [5]), ((mkRat (80638703) 250000), [8]), ((mkRat (-61211) 1000000), [9]), ((mkRat (-350049) 1000000), [10]), ((mkRat (117761) 1000000), [11]), ((mkRat (29541) 500000), [12]), ((mkRat (-476717) 1000000), [13]), (-99, [37]), (-548, [72]), (-704, [73]), (-356, [103]), (-272, [139]), (-845, [163]), (-240, [363]), (-493, [392]), (-615, [493]), (-385, [803])], [4, 14, 15, 22, 25, 32, 37, 42, 46, 50, 64, 607, 611, 615, 619, 621, 622, 623, 628, 629]⟩⟩

def bittt_node_rmmppppmmmpStage0Input : Box := [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmmmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmpStage0Facts1 : List SFact := bittt_node_rmmppppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage0Facts0
theorem bittt_node_rmmppppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts0 bittt_node_rmmppppmmmpStage0SignData1 = some bittt_node_rmmppppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmpStage0Facts2 : List SFact := bittt_node_rmmppppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage0Facts1
theorem bittt_node_rmmppppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts1 bittt_node_rmmppppmmmpStage0SignData2 = some bittt_node_rmmppppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmpStage0Facts3 : List SFact := bittt_node_rmmppppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage0Facts2
theorem bittt_node_rmmppppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts2 bittt_node_rmmppppmmmpStage0SignData3 = some bittt_node_rmmppppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmpStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmpStage0Facts4 : List SFact := bittt_node_rmmppppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage0Facts3
theorem bittt_node_rmmppppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts3 bittt_node_rmmppppmmmpStage0SignData4 = some bittt_node_rmmppppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmpStage0.signs.drop 32).take 8
def bittt_node_rmmppppmmmpStage0Facts5 : List SFact := bittt_node_rmmppppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage0Facts4
theorem bittt_node_rmmppppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts4 bittt_node_rmmppppmmmpStage0SignData5 = some bittt_node_rmmppppmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts0 bittt_node_rmmppppmmmpStage0.signs = some bittt_node_rmmppppmmmpStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmpStage0SignData1 ++ (bittt_node_rmmppppmmmpStage0SignData2 ++ (bittt_node_rmmppppmmmpStage0SignData3 ++ (bittt_node_rmmppppmmmpStage0SignData4 ++ (bittt_node_rmmppppmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts0 steps = some bittt_node_rmmppppmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmpStage0Signs4_checked (bittt_node_rmmppppmmmpStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Seeds_checked : bittt_node_rmmppppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage0Seeds0_checked, bittt_node_rmmppppmmmpStage0Seeds1_checked, bittt_node_rmmppppmmmpStage0Seeds2_checked, bittt_node_rmmppppmmmpStage0Seeds3_checked, bittt_node_rmmppppmmmpStage0Seeds4_checked, bittt_node_rmmppppmmmpStage0Seeds5_checked, bittt_node_rmmppppmmmpStage0Seeds6_checked, bittt_node_rmmppppmmmpStage0Seeds7_checked]

def bittt_node_rmmppppmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (11568029729) 100000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨16, false, ((mkRat (907) 1000))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨39, false, ((mkRat (426504237) 500000000))⟩,
    ⟨47, false, ((mkRat (481102307) 500000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨89, false, ((mkRat (9204968149) 15625000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (160011) 250000))⟩,
    ⟨49, false, ((mkRat (113511) 250000))⟩,
    ⟨379, false, ((mkRat (529769) 1000000))⟩,
    ⟨389, false, ((mkRat (529763) 1000000))⟩,
    ⟨35, true, ((mkRat (96) 625))⟩,
    ⟨45, true, ((mkRat (62119) 500000))⟩,
    ⟨134, true, ((mkRat (11919) 62500))⟩,
    ⟨347, true, ((mkRat (62761) 200000))⟩,
    ⟨348, true, ((mkRat (62761) 200000))⟩,
    ⟨49, true, ((mkRat (99531) 500000))⟩,
    ⟨78, true, ((mkRat (126423) 1000000))⟩,
    ⟨379, true, ((mkRat (39859) 200000))⟩,
    ⟨479, false, ((mkRat (30921) 100000))⟩,
    ⟨389, true, ((mkRat (39859) 200000))⟩,
    ⟨489, false, ((mkRat (154603) 500000))⟩,
    ⟨456, true, ((mkRat (51487) 500000))⟩,
    ⟨679, true, ((mkRat (118937) 1000000))⟩,
    ⟨245, true, ((mkRat (104323) 1000000))⟩,
    ⟨279, true, ((mkRat (32417) 250000))⟩,
    ⟨579, true, ((mkRat (116683) 1000000))⟩,
    ⟨589, true, ((mkRat (116683) 1000000))⟩,
    ⟨36, true, ((mkRat (26481) 200000))⟩,
    ⟨37, true, ((mkRat (189657) 1000000))⟩,
    ⟨89, false, ((mkRat (266991) 500000))⟩,
    ⟨79, true, ((mkRat (302683) 1000000))⟩,
    ⟨89, true, ((mkRat (302683) 1000000))⟩,
    ⟨247, true, ((mkRat (78917) 250000))⟩,
    ⟨345, true, ((mkRat (144487) 500000))⟩,
    ⟨347, true, ((mkRat (77059) 200000))⟩,
    ⟨348, true, ((mkRat (77059) 200000))⟩,
    ⟨467, true, ((mkRat (304937) 1000000))⟩,
    ⟨38, true, ((mkRat (82937) 250000))⟩,
    ⟨459, true, ((mkRat (831) 8000))⟩,
    ⟨45, true, ((mkRat (63607) 500000))⟩,
    ⟨145, true, ((mkRat (25913) 250000))⟩,
    ⟨458, true, ((mkRat (321441) 1000000))⟩,
    ⟨579, true, ((mkRat (120729) 1000000))⟩,
    ⟨589, true, ((mkRat (120729) 1000000))⟩,
    ⟨678, true, ((mkRat (96643) 1000000))⟩,
    ⟨29, false, ((mkRat (878969) 1000000))⟩,
    ⟨15, false, ((mkRat (121217) 250000))⟩,
    ⟨57, true, ((mkRat (97603) 1000000))⟩,
    ⟨49, false, ((mkRat (430361) 1000000))⟩,
    ⟨279, true, ((mkRat (22143) 125000))⟩,
    ⟨379, true, ((mkRat (105493) 500000))⟩,
    ⟨35, true, ((mkRat (178647) 1000000))⟩,
    ⟨45, true, ((mkRat (77769) 500000))⟩,
    ⟨345, false, ((mkRat (35171) 62500))⟩,
    ⟨457, false, ((mkRat (6647) 10000))⟩,
    ⟨458, false, ((mkRat (592163) 1000000))⟩,
    ⟨16, false, ((mkRat (816109) 1000000))⟩,
    ⟨36, true, ((mkRat (21003) 125000))⟩,
    ⟨367, true, ((mkRat (13723) 125000))⟩,
    ⟨368, true, ((mkRat (13723) 125000))⟩,
    ⟨467, false, ((mkRat (294519) 500000))⟩,
    ⟨39, false, ((mkRat (841067) 1000000))⟩,
    ⟨679, true, ((mkRat (8553) 62500))⟩,
    ⟨89, false, ((mkRat (530561) 1000000))⟩,
    ⟨24, true, ((mkRat (352861) 1000000))⟩,
    ⟨38, true, ((mkRat (46351) 125000))⟩,
    ⟨79, true, ((mkRat (77833) 250000))⟩,
    ⟨89, true, ((mkRat (306729) 1000000))⟩,
    ⟨247, true, ((mkRat (45393) 125000))⟩,
    ⟨347, true, ((mkRat (198493) 500000))⟩,
    ⟨357, true, ((mkRat (36973) 125000))⟩,
    ⟨467, true, ((mkRat (10089) 31250))⟩,
    ⟨27, true, ((mkRat (132611) 1000000))⟩,
    ⟨28, true, ((mkRat (19709) 100000))⟩,
    ⟨35, true, ((mkRat (93323) 500000))⟩,
    ⟨57, true, ((mkRat (50969) 500000))⟩,
    ⟨45, true, ((mkRat (156541) 1000000))⟩,
    ⟨36, true, ((mkRat (84673) 500000))⟩,
    ⟨367, true, ((mkRat (114489) 1000000))⟩,
    ⟨124, true, ((mkRat (96349) 1000000))⟩,
    ⟨134, true, ((mkRat (201199) 1000000))⟩,
    ⟨78, true, ((mkRat (138351) 1000000))⟩,
    ⟨379, true, ((mkRat (217249) 1000000))⟩,
    ⟨245, true, ((mkRat (106479) 1000000))⟩,
    ⟨456, true, ((mkRat (103937) 1000000))⟩,
    ⟨679, true, ((mkRat (145927) 1000000))⟩,
    ⟨579, true, ((mkRat (34389) 250000))⟩,
    ⟨589, true, ((mkRat (134279) 1000000))⟩,
    ⟨389, true, ((mkRat (229467) 1000000))⟩,
    ⟨24, true, ((mkRat (17801) 50000))⟩,
    ⟨37, true, ((mkRat (136419) 500000))⟩,
    ⟨38, true, ((mkRat (397309) 1000000))⟩,
    ⟨46, true, ((mkRat (176739) 500000))⟩,
    ⟨458, false, ((mkRat (576503) 1000000))⟩,
    ⟨89, true, ((mkRat (320279) 1000000))⟩,
    ⟨345, true, ((mkRat (289937) 1000000))⟩,
    ⟨347, true, ((mkRat (403249) 1000000))⟩,
    ⟨348, true, ((mkRat (415467) 1000000))⟩,
    ⟨357, true, ((mkRat (300489) 1000000))⟩,
    ⟨458, true, ((mkRat (165577) 500000))⟩,
    ⟨467, true, ((mkRat (331927) 1000000))⟩,
    ⟨459, true, ((mkRat (52543) 500000))⟩,
    ⟨16, false, ((mkRat (804109) 1000000))⟩,
    ⟨145, true, ((mkRat (104963) 1000000))⟩,
    ⟨678, true, ((mkRat (49007) 500000))⟩,
    ⟨57, true, ((mkRat (3261) 31250))⟩,
    ⟨457, false, ((mkRat (653907) 1000000))⟩,
    ⟨49, false, ((mkRat (82553) 200000))⟩,
    ⟨279, true, ((mkRat (202201) 1000000))⟩,
    ⟨379, true, ((mkRat (116769) 500000))⟩,
    ⟨345, false, ((mkRat (138671) 250000))⟩,
    ⟨367, true, ((mkRat (11799) 100000))⟩,
    ⟨467, false, ((mkRat (585389) 1000000))⟩,
    ⟨679, true, ((mkRat (37391) 250000))⟩,
    ⟨89, false, ((mkRat (65853) 125000))⟩,
    ⟨79, true, ((mkRat (83727) 250000))⟩,
    ⟨247, true, ((mkRat (388201) 1000000))⟩,
    ⟨347, true, ((mkRat (209769) 500000))⟩,
    ⟨357, true, ((mkRat (30399) 100000))⟩,
    ⟨467, true, ((mkRat (83891) 250000))⟩,
    ⟨27, true, ((mkRat (10193) 62500))⟩,
    ⟨28, true, ((mkRat (207789) 1000000))⟩,
    ⟨35, true, ((mkRat (24081) 125000))⟩,
    ⟨45, true, ((mkRat (157651) 1000000))⟩,
    ⟨36, true, ((mkRat (172811) 1000000))⟩,
    ⟨367, true, ((mkRat (30327) 250000))⟩,
    ⟨124, true, ((mkRat (6323) 62500))⟩,
    ⟨134, true, ((mkRat (13111) 62500))⟩,
    ⟨78, true, ((mkRat (28359) 200000))⟩,
    ⟨245, true, ((mkRat (108553) 1000000))⟩,
    ⟨456, true, ((mkRat (10403) 100000))⟩,
    ⟨679, true, ((mkRat (156541) 1000000))⟩,
    ⟨579, true, ((mkRat (18387) 125000))⟩,
    ⟨589, true, ((mkRat (14137) 100000))⟩,
    ⟨389, true, ((mkRat (123509) 500000))⟩,
    ⟨24, true, ((mkRat (89801) 250000))⟩,
    ⟨37, true, ((mkRat (29539) 100000))⟩,
    ⟨38, true, ((mkRat (427481) 1000000))⟩,
    ⟨46, true, ((mkRat (354681) 1000000))⟩,
    ⟨89, true, ((mkRat (32737) 100000))⟩,
    ⟨345, true, ((mkRat (29003) 100000))⟩,
    ⟨348, true, ((mkRat (216509) 500000))⟩,
    ⟨357, true, ((mkRat (76827) 250000))⟩,
    ⟨458, true, ((mkRat (5304) 15625))⟩,
    ⟨467, true, ((mkRat (342541) 1000000))⟩,
    ⟨459, true, ((mkRat (52633) 500000))⟩,
    ⟨16, false, ((mkRat (40101) 50000))⟩,
    ⟨145, true, ((mkRat (13239) 125000))⟩,
    ⟨45, false, ((mkRat (98397) 250000))⟩,
    ⟨57, true, ((mkRat (21039) 200000))⟩,
    ⟨457, false, ((mkRat (652489) 1000000))⟩,
    ⟨49, false, ((mkRat (202837) 500000))⟩,
    ⟨279, true, ((mkRat (108941) 500000))⟩,
    ⟨379, true, ((mkRat (61299) 250000))⟩,
    ⟨345, false, ((mkRat (68561) 125000))⟩,
    ⟨46, false, ((mkRat (360953) 500000))⟩,
    ⟨367, true, ((mkRat (123241) 1000000))⟩,
    ⟨467, false, ((mkRat (145919) 250000))⟩,
    ⟨89, false, ((mkRat (525397) 1000000))⟩,
    ⟨79, true, ((mkRat (345291) 1000000))⟩,
    ⟨247, true, ((mkRat (201941) 500000))⟩,
    ⟨347, true, ((mkRat (107799) 250000))⟩,
    ⟨357, true, ((mkRat (309241) 1000000))⟩,
    ⟨27, true, ((mkRat (21517) 125000))⟩,
    ⟨28, true, ((mkRat (219997) 1000000))⟩,
    ⟨35, true, ((mkRat (12407) 62500))⟩,
    ⟨45, true, ((mkRat (494) 3125))⟩,
    ⟨234, true, ((mkRat (142897) 1000000))⟩,
    ⟨36, true, ((mkRat (175757) 1000000))⟩,
    ⟨367, true, ((mkRat (62773) 500000))⟩,
    ⟨124, true, ((mkRat (51833) 500000))⟩,
    ⟨134, true, ((mkRat (213443) 1000000))⟩,
    ⟨78, true, ((mkRat (29143) 200000))⟩,
    ⟨479, false, ((mkRat (263403) 1000000))⟩,
    ⟨245, true, ((mkRat (22101) 200000))⟩,
    ⟨456, true, ((mkRat (104039) 1000000))⟩,
    ⟨679, true, ((mkRat (40657) 250000))⟩,
    ⟨579, true, ((mkRat (75669) 500000))⟩,
    ⟨589, true, ((mkRat (145121) 1000000))⟩,
    ⟨389, true, ((mkRat (4004) 15625))⟩,
    ⟨24, true, ((mkRat (72317) 200000))⟩,
    ⟨37, true, ((mkRat (38381) 125000))⟩,
    ⟨38, true, ((mkRat (55629) 125000))⟩,
    ⟨46, true, ((mkRat (355119) 1000000))⟩,
    ⟨89, true, ((mkRat (331121) 1000000))⟩,
    ⟨345, true, ((mkRat (290039) 1000000))⟩,
    ⟨348, true, ((mkRat (27641) 62500))⟩,
    ⟨357, true, ((mkRat (155773) 500000))⟩,
    ⟨458, true, ((mkRat (343387) 1000000))⟩,
    ⟨467, true, ((mkRat (87157) 250000))⟩,
    ⟨459, true, ((mkRat (52649) 500000))⟩,
    ⟨16, false, ((mkRat (200061) 250000))⟩,
    ⟨145, true, ((mkRat (106317) 1000000))⟩,
    ⟨235, true, ((mkRat (24857) 250000))⟩,
    ⟨45, false, ((mkRat (389657) 1000000))⟩,
    ⟨57, true, ((mkRat (106019) 1000000))⟩,
    ⟨257, true, ((mkRat (160897) 1000000))⟩,
    ⟨49, false, ((mkRat (401923) 1000000))⟩,
    ⟨279, true, ((mkRat (226527) 1000000))⟩,
    ⟨379, true, ((mkRat (50533) 200000))⟩,
    ⟨345, false, ((mkRat (10913) 20000))⟩,
    ⟨457, false, ((mkRat (65173) 100000))⟩,
    ⟨46, false, ((mkRat (143967) 200000))⟩,
    ⟨367, true, ((mkRat (1978) 15625))⟩,
    ⟨467, false, ((mkRat (582859) 1000000))⟩,
    ⟨259, true, ((mkRat (27831) 250000))⟩,
    ⟨89, false, ((mkRat (524351) 1000000))⟩,
    ⟨29, true, ((mkRat (74331) 250000))⟩,
    ⟨79, true, ((mkRat (350357) 1000000))⟩,
    ⟨247, true, ((mkRat (412527) 1000000))⟩,
    ⟨347, true, ((mkRat (87733) 200000))⟩,
    ⟨357, true, ((mkRat (19537) 62500))⟩,
    ⟨27, true, ((mkRat (177097) 1000000))⟩,
    ⟨28, true, ((mkRat (9097) 40000))⟩,
    ⟨25, true, ((mkRat (9307) 100000))⟩,
    ⟨35, true, ((mkRat (202021) 1000000))⟩,
    ⟨45, true, ((mkRat (31679) 200000))⟩,
    ⟨234, true, ((mkRat (71869) 500000))⟩,
    ⟨36, true, ((mkRat (177269) 1000000))⟩,
    ⟨367, true, ((mkRat (128043) 1000000))⟩,
    ⟨124, true, ((mkRat (21037) 200000))⟩,
    ⟨134, true, ((mkRat (43087) 200000))⟩,
    ⟨78, true, ((mkRat (29599) 200000))⟩,
    ⟨479, false, ((mkRat (259861) 1000000))⟩,
    ⟨135, true, ((mkRat (25479) 250000))⟩,
    ⟨245, true, ((mkRat (55831) 500000))⟩,
    ⟨456, true, ((mkRat (2601) 25000))⟩,
    ⟨679, true, ((mkRat (1043) 6250))⟩,
    ⟨158, true, ((mkRat (80281) 500000))⟩,
    ⟨579, true, ((mkRat (153601) 1000000))⟩,
    ⟨589, true, ((mkRat (9193) 62500))⟩,
    ⟨389, true, ((mkRat (130817) 500000))⟩,
    ⟨13, true, ((mkRat (396937) 1000000))⟩,
    ⟨18, true, ((mkRat (173281) 500000))⟩,
    ⟨29, true, ((mkRat (148697) 500000))⟩,
    ⟨37, true, ((mkRat (314517) 1000000))⟩,
    ⟨38, true, ((mkRat (45427) 100000))⟩,
    ⟨46, true, ((mkRat (71087) 200000))⟩,
    ⟨89, true, ((mkRat (10409) 31250))⟩,
    ⟨345, true, ((mkRat (7251) 25000))⟩,
    ⟨348, true, ((mkRat (223817) 500000))⟩,
    ⟨357, true, ((mkRat (314043) 1000000))⟩,
    ⟨458, true, ((mkRat (172693) 500000))⟩,
    ⟨467, true, ((mkRat (4411) 12500))⟩,
    ⟨459, true, ((mkRat (4213) 40000))⟩,
    ⟨16, false, ((mkRat (799333) 1000000))⟩,
    ⟨145, true, ((mkRat (53269) 500000))⟩,
    ⟨235, true, ((mkRat (19911) 200000))⟩,
    ⟨45, false, ((mkRat (193829) 500000))⟩,
    ⟨57, true, ((mkRat (6657) 62500))⟩,
    ⟨257, true, ((mkRat (20517) 125000))⟩,
    ⟨49, false, ((mkRat (99989) 250000))⟩,
    ⟨279, true, ((mkRat (231311) 1000000))⟩,
    ⟨379, true, ((mkRat (257323) 1000000))⟩,
    ⟨25, true, ((mkRat (93083) 1000000))⟩,
    ⟨345, false, ((mkRat (543807) 1000000))⟩,
    ⟨457, false, ((mkRat (650483) 1000000))⟩,
    ⟨46, false, ((mkRat (718573) 1000000))⟩,
    ⟨367, true, ((mkRat (5149) 40000))⟩,
    ⟨467, false, ((mkRat (145549) 250000))⟩,
    ⟨259, true, ((mkRat (56149) 500000))⟩,
    ⟨19, true, ((mkRat (41359) 250000))⟩,
    ⟨89, false, ((mkRat (523643) 1000000))⟩,
    ⟨24, true, ((mkRat (18157) 50000))⟩,
    ⟨29, true, ((mkRat (298381) 1000000))⟩,
    ⟨79, true, ((mkRat (353113) 1000000))⟩,
    ⟨247, true, ((mkRat (417311) 1000000))⟩,
    ⟨347, true, ((mkRat (443323) 1000000))⟩,
    ⟨357, true, ((mkRat (12589) 40000))⟩,
    ⟨27, true, ((mkRat (36063) 200000))⟩,
    ⟨28, true, ((mkRat (231507) 1000000))⟩,
    ⟨25, true, ((mkRat (94109) 1000000))⟩,
    ⟨35, true, ((mkRat (101967) 500000))⟩,
    ⟨45, true, ((mkRat (158609) 1000000))⟩,
    ⟨234, true, ((mkRat (144263) 1000000))⟩,
    ⟨36, true, ((mkRat (178197) 1000000))⟩,
    ⟨367, true, ((mkRat (64819) 500000))⟩,
    ⟨124, true, ((mkRat (6629) 62500))⟩,
    ⟨134, true, ((mkRat (108247) 500000))⟩,
    ⟨78, true, ((mkRat (37299) 250000))⟩,
    ⟨479, false, ((mkRat (25799) 100000))⟩,
    ⟨245, true, ((mkRat (7019) 62500))⟩,
    ⟨679, true, ((mkRat (4239) 25000))⟩,
    ⟨135, true, ((mkRat (51003) 500000))⟩,
    ⟨158, true, ((mkRat (81111) 500000))⟩,
    ⟨579, true, ((mkRat (154891) 1000000))⟩,
    ⟨589, true, ((mkRat (148169) 1000000))⟩,
    ⟨389, true, ((mkRat (52973) 200000))⟩,
    ⟨13, true, ((mkRat (19947) 50000))⟩,
    ⟨18, true, ((mkRat (174111) 500000))⟩,
    ⟨29, true, ((mkRat (299407) 1000000))⟩,
    ⟨37, true, ((mkRat (12767) 40000))⟩,
    ⟨38, true, ((mkRat (7182) 15625))⟩,
    ⟨46, true, ((mkRat (355649) 1000000))⟩,
    ⟨89, true, ((mkRat (334169) 1000000))⟩,
    ⟨348, true, ((mkRat (90173) 200000))⟩,
    ⟨357, true, ((mkRat (157819) 500000))⟩,
    ⟨458, true, ((mkRat (173247) 500000))⟩,
    ⟨467, true, ((mkRat (8889) 25000))⟩,
    ⟨459, true, ((mkRat (105339) 1000000))⟩,
    ⟨16, false, ((mkRat (798773) 1000000))⟩,
    ⟨145, true, ((mkRat (21331) 200000))⟩,
    ⟨235, true, ((mkRat (49817) 500000))⟩,
    ⟨45, false, ((mkRat (7731) 20000))⟩,
    ⟨57, true, ((mkRat (106781) 1000000))⟩,
    ⟨257, true, ((mkRat (166137) 1000000))⟩,
    ⟨49, false, ((mkRat (3191) 8000))⟩,
    ⟨279, true, ((mkRat (234027) 1000000))⟩,
    ⟨379, true, ((mkRat (32523) 125000))⟩,
    ⟨25, true, ((mkRat (94291) 1000000))⟩,
    ⟨345, false, ((mkRat (135657) 250000))⟩,
    ⟨457, false, ((mkRat (649729) 1000000))⟩,
    ⟨46, false, ((mkRat (71779) 100000))⟩,
    ⟨367, true, ((mkRat (32519) 250000))⟩,
    ⟨467, false, ((mkRat (36361) 62500))⟩,
    ⟨259, true, ((mkRat (1411) 12500))⟩,
    ⟨19, true, ((mkRat (20739) 125000))⟩,
    ⟨89, false, ((mkRat (16351) 31250))⟩,
    ⟨24, true, ((mkRat (91301) 250000))⟩,
    ⟨29, true, ((mkRat (300171) 1000000))⟩,
    ⟨79, true, ((mkRat (22167) 62500))⟩,
    ⟨247, true, ((mkRat (420027) 1000000))⟩,
    ⟨347, true, ((mkRat (55773) 125000))⟩,
    ⟨357, true, ((mkRat (79019) 250000))⟩,
    ⟨27, true, ((mkRat (91343) 500000))⟩,
    ⟨28, true, ((mkRat (117217) 500000))⟩,
    ⟨25, true, ((mkRat (95021) 1000000))⟩,
    ⟨35, true, ((mkRat (205051) 1000000))⟩,
    ⟨45, true, ((mkRat (79367) 500000))⟩,
    ⟨234, true, ((mkRat (28917) 200000))⟩,
    ⟨36, true, ((mkRat (22347) 125000))⟩,
    ⟨367, true, ((mkRat (65321) 500000))⟩,
    ⟨124, true, ((mkRat (6677) 62500))⟩,
    ⟨134, true, ((mkRat (217081) 1000000))⟩,
    ⟨78, true, ((mkRat (29979) 200000))⟩,
    ⟨479, false, ((mkRat (64239) 250000))⟩,
    ⟨245, true, ((mkRat (11277) 100000))⟩,
    ⟨679, true, ((mkRat (34237) 200000))⟩,
    ⟨135, true, ((mkRat (4083) 40000))⟩,
    ⟨158, true, ((mkRat (32641) 200000))⟩,
    ⟨579, true, ((mkRat (3891) 25000))⟩,
    ⟨589, true, ((mkRat (37197) 250000))⟩,
    ⟨389, true, ((mkRat (266807) 1000000))⟩,
    ⟨13, true, ((mkRat (200063) 500000))⟩,
    ⟨18, true, ((mkRat (69841) 200000))⟩,
    ⟨29, true, ((mkRat (300901) 1000000))⟩,
    ⟨37, true, ((mkRat (80509) 250000))⟩,
    ⟨38, true, ((mkRat (462879) 1000000))⟩,
    ⟨46, true, ((mkRat (177887) 500000))⟩,
    ⟨89, true, ((mkRat (83697) 250000))⟩,
    ⟨348, true, ((mkRat (452807) 1000000))⟩,
    ⟨357, true, ((mkRat (158321) 500000))⟩,
    ⟨458, true, ((mkRat (347127) 1000000))⟩,
    ⟨467, true, ((mkRat (71437) 200000))⟩,
    ⟨459, true, ((mkRat (26337) 250000))⟩,
    ⟨16, false, ((mkRat (99803) 125000))⟩,
    ⟨145, true, ((mkRat (667) 6250))⟩,
    ⟨235, true, ((mkRat (99683) 1000000))⟩,
    ⟨45, false, ((mkRat (385917) 1000000))⟩,
    ⟨57, true, ((mkRat (53469) 500000))⟩,
    ⟨257, true, ((mkRat (83753) 500000))⟩,
    ⟨49, false, ((mkRat (24891) 62500))⟩,
    ⟨279, true, ((mkRat (117819) 500000))⟩,
    ⟨379, true, ((mkRat (32741) 125000))⟩,
    ⟨25, true, ((mkRat (95151) 1000000))⟩,
    ⟨345, false, ((mkRat (541931) 1000000))⟩,
    ⟨457, false, ((mkRat (6493) 10000))⟩,
    ⟨46, false, ((mkRat (71733) 100000))⟩,
    ⟨367, true, ((mkRat (130907) 1000000))⟩,
    ⟨467, false, ((mkRat (58153) 100000))⟩,
    ⟨259, true, ((mkRat (28321) 250000))⟩,
    ⟨19, true, ((mkRat (83097) 500000))⟩,
    ⟨89, false, ((mkRat (522993) 1000000))⟩,
    ⟨24, true, ((mkRat (73331) 200000))⟩,
    ⟨29, true, ((mkRat (60287) 200000))⟩,
    ⟨79, true, ((mkRat (177789) 500000))⟩,
    ⟨247, true, ((mkRat (210819) 500000))⟩,
    ⟨347, true, ((mkRat (55991) 125000))⟩,
    ⟨357, true, ((mkRat (316907) 1000000))⟩,
    ⟨27, true, ((mkRat (184211) 1000000))⟩,
    ⟨28, true, ((mkRat (118151) 500000))⟩,
    ⟨25, true, ((mkRat (95621) 1000000))⟩,
    ⟨35, true, ((mkRat (205719) 1000000))⟩,
    ⟨45, true, ((mkRat (79403) 500000))⟩,
    ⟨234, true, ((mkRat (144781) 1000000))⟩,
    ⟨36, true, ((mkRat (2239) 12500))⟩,
    ⟨367, true, ((mkRat (32813) 250000))⟩,
    ⟨124, true, ((mkRat (107337) 1000000))⟩,
    ⟨134, true, ((mkRat (108709) 500000))⟩,
    ⟨78, true, ((mkRat (75157) 500000))⟩,
    ⟨479, false, ((mkRat (128181) 500000))⟩,
    ⟨245, true, ((mkRat (56533) 500000))⟩,
    ⟨679, true, ((mkRat (172157) 1000000))⟩,
    ⟨135, true, ((mkRat (102117) 1000000))⟩,
    ⟨158, true, ((mkRat (32759) 200000))⟩,
    ⟨579, true, ((mkRat (39021) 250000))⟩,
    ⟨589, true, ((mkRat (149151) 1000000))⟩,
    ⟨389, true, ((mkRat (267977) 1000000))⟩,
    ⟨13, true, ((mkRat (100209) 250000))⟩,
    ⟨18, true, ((mkRat (69959) 200000))⟩,
    ⟨29, true, ((mkRat (60381) 200000))⟩,
    ⟨37, true, ((mkRat (16189) 50000))⟩,
    ⟨38, true, ((mkRat (464821) 1000000))⟩,
    ⟨46, true, ((mkRat (177923) 500000))⟩,
    ⟨89, true, ((mkRat (335151) 1000000))⟩,
    ⟨348, true, ((mkRat (453977) 1000000))⟩,
    ⟨357, true, ((mkRat (79313) 250000))⟩,
    ⟨458, true, ((mkRat (347499) 1000000))⟩,
    ⟨467, true, ((mkRat (358157) 1000000))⟩,
    ⟨459, true, ((mkRat (52677) 500000))⟩,
    ⟨16, false, ((mkRat (798217) 1000000))⟩,
    ⟨145, true, ((mkRat (106757) 1000000))⟩,
    ⟨235, true, ((mkRat (99713) 1000000))⟩,
    ⟨45, false, ((mkRat (77109) 200000))⟩,
    ⟨57, true, ((mkRat (107031) 1000000))⟩,
    ⟨257, true, ((mkRat (16837) 100000))⟩,
    ⟨49, false, ((mkRat (397893) 1000000))⟩,
    ⟨279, true, ((mkRat (236607) 1000000))⟩,
    ⟨379, true, ((mkRat (262987) 1000000))⟩,
    ⟨25, true, ((mkRat (19141) 200000))⟩,
    ⟨345, false, ((mkRat (541517) 1000000))⟩,
    ⟨457, false, ((mkRat (649051) 1000000))⟩,
    ⟨46, false, ((mkRat (11204) 15625))⟩,
    ⟨367, true, ((mkRat (131411) 1000000))⟩,
    ⟨467, false, ((mkRat (116277) 200000))⟩,
    ⟨259, true, ((mkRat (113539) 1000000))⟩,
    ⟨19, true, ((mkRat (166363) 1000000))⟩,
    ⟨89, false, ((mkRat (10457) 20000))⟩,
    ⟨24, true, ((mkRat (367577) 1000000))⟩,
    ⟨29, true, ((mkRat (75561) 250000))⟩,
    ⟨79, true, ((mkRat (71223) 200000))⟩,
    ⟨247, true, ((mkRat (422607) 1000000))⟩,
    ⟨347, true, ((mkRat (448987) 1000000))⟩,
    ⟨357, true, ((mkRat (317411) 1000000))⟩,
    ⟨27, true, ((mkRat (185157) 1000000))⟩,
    ⟨28, true, ((mkRat (237453) 1000000))⟩,
    ⟨25, true, ((mkRat (23999) 250000))⟩,
    ⟨35, true, ((mkRat (5153) 25000))⟩,
    ⟨45, true, ((mkRat (3177) 20000))⟩,
    ⟨234, true, ((mkRat (1449) 10000))⟩,
    ⟨367, true, ((mkRat (131621) 1000000))⟩,
    ⟨124, true, ((mkRat (107651) 1000000))⟩,
    ⟨134, true, ((mkRat (217617) 1000000))⟩,
    ⟨78, true, ((mkRat (150567) 1000000))⟩,
    ⟨479, false, ((mkRat (256013) 1000000))⟩,
    ⟨245, true, ((mkRat (113249) 1000000))⟩,
    ⟨679, true, ((mkRat (172737) 1000000))⟩,
    ⟨135, true, ((mkRat (102141) 1000000))⟩,
    ⟨158, true, ((mkRat (41037) 250000))⟩,
    ⟨589, true, ((mkRat (149367) 1000000))⟩,
    ⟨389, true, ((mkRat (67171) 250000))⟩,
    ⟨13, true, ((mkRat (401261) 1000000))⟩,
    ⟨18, true, ((mkRat (87537) 250000))⟩,
    ⟨29, true, ((mkRat (60507) 200000))⟩,
    ⟨37, true, ((mkRat (324839) 1000000))⟩,
    ⟨38, true, ((mkRat (465991) 1000000))⟩,
    ⟨89, true, ((mkRat (335367) 1000000))⟩,
    ⟨348, true, ((mkRat (113671) 250000))⟩,
    ⟨357, true, ((mkRat (317621) 1000000))⟩,
    ⟨458, true, ((mkRat (347721) 1000000))⟩,
    ⟨467, true, ((mkRat (358737) 1000000))⟩,
    ⟨459, true, ((mkRat (105357) 1000000))⟩,
    ⟨145, true, ((mkRat (106779) 1000000))⟩,
    ⟨235, true, ((mkRat (99731) 1000000))⟩,
    ⟨257, true, ((mkRat (84451) 500000))⟩,
    ⟨49, false, ((mkRat (397677) 1000000))⟩,
    ⟨379, true, ((mkRat (263629) 1000000))⟩,
    ⟨25, true, ((mkRat (6003) 62500))⟩,
    ⟨345, false, ((mkRat (135317) 250000))⟩,
    ⟨457, false, ((mkRat (648903) 1000000))⟩,
    ⟨367, true, ((mkRat (131717) 1000000))⟩,
    ⟨467, false, ((mkRat (290649) 500000))⟩,
    ⟨259, true, ((mkRat (113697) 1000000))⟩,
    ⟨19, true, ((mkRat (2601) 15625))⟩,
    ⟨89, false, ((mkRat (130691) 250000))⟩,
    ⟨24, true, ((mkRat (368147) 1000000))⟩,
    ⟨29, true, ((mkRat (60549) 200000))⟩,
    ⟨347, true, ((mkRat (449629) 1000000))⟩,
    ⟨357, true, ((mkRat (317717) 1000000))⟩,
    ⟨28, true, ((mkRat (119077) 500000))⟩,
    ⟨25, true, ((mkRat (48113) 500000))⟩,
    ⟨35, true, ((mkRat (206363) 1000000))⟩,
    ⟨45, true, ((mkRat (39719) 250000))⟩,
    ⟨367, true, ((mkRat (32961) 250000))⟩,
    ⟨124, true, ((mkRat (53921) 500000))⟩,
    ⟨78, true, ((mkRat (150719) 1000000))⟩,
    ⟨245, true, ((mkRat (1417) 12500))⟩,
    ⟨135, true, ((mkRat (25539) 250000))⟩,
    ⟨589, true, ((mkRat (149497) 1000000))⟩,
    ⟨689, true, ((mkRat (160989) 1000000))⟩,
    ⟨389, true, ((mkRat (269111) 1000000))⟩,
    ⟨13, true, ((mkRat (401519) 1000000))⟩,
    ⟨24, true, ((mkRat (184231) 500000))⟩,
    ⟨37, true, ((mkRat (325481) 1000000))⟩,
    ⟨38, true, ((mkRat (233349) 500000))⟩,
    ⟨46, true, ((mkRat (88979) 250000))⟩,
    ⟨89, true, ((mkRat (335497) 1000000))⟩,
    ⟨348, true, ((mkRat (455111) 1000000))⟩,
    ⟨357, true, ((mkRat (79461) 250000))⟩,
    ⟨458, true, ((mkRat (173927) 500000))⟩,
    ⟨468, true, ((mkRat (346989) 1000000))⟩,
    ⟨45, false, ((mkRat (38519) 100000))⟩,
    ⟨57, true, ((mkRat (53561) 500000))⟩,
    ⟨379, true, ((mkRat (132009) 500000))⟩,
    ⟨35, true, ((mkRat (25811) 125000))⟩,
    ⟨345, false, ((mkRat (270559) 500000))⟩,
    ⟨36, true, ((mkRat (89761) 500000))⟩,
    ⟨367, true, ((mkRat (65951) 500000))⟩,
    ⟨79, false, ((mkRat (167469) 250000))⟩]
theorem bittt_node_rmmppppmmmpStage0Records_eq : bittt_node_rmmppppmmmpStage0Records = bittt_node_rmmppppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmpStage0Area0_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area1_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area2_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area3_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area4_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area5_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area6_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area7_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area8_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area9_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area10_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area11_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area12_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area13_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area14_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area15_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area16_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area17_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area18_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area19_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area20_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area21_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area22_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area23_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area24_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area25_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area26_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area27_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area28_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area29_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area30_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area31_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area32_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area33_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area34_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area35_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area36_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area37_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area38_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area39_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area40_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area41_checked :
    bittt_node_rmmppppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records (492,11) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Area_checked :
    bittt_node_rmmppppmmmpStage0.area.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 11)] bittt_node_rmmppppmmmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage0Area0_checked, bittt_node_rmmppppmmmpStage0Area1_checked, bittt_node_rmmppppmmmpStage0Area2_checked, bittt_node_rmmppppmmmpStage0Area3_checked, bittt_node_rmmppppmmmpStage0Area4_checked, bittt_node_rmmppppmmmpStage0Area5_checked, bittt_node_rmmppppmmmpStage0Area6_checked, bittt_node_rmmppppmmmpStage0Area7_checked, bittt_node_rmmppppmmmpStage0Area8_checked, bittt_node_rmmppppmmmpStage0Area9_checked, bittt_node_rmmppppmmmpStage0Area10_checked, bittt_node_rmmppppmmmpStage0Area11_checked, bittt_node_rmmppppmmmpStage0Area12_checked, bittt_node_rmmppppmmmpStage0Area13_checked, bittt_node_rmmppppmmmpStage0Area14_checked, bittt_node_rmmppppmmmpStage0Area15_checked, bittt_node_rmmppppmmmpStage0Area16_checked, bittt_node_rmmppppmmmpStage0Area17_checked, bittt_node_rmmppppmmmpStage0Area18_checked, bittt_node_rmmppppmmmpStage0Area19_checked, bittt_node_rmmppppmmmpStage0Area20_checked, bittt_node_rmmppppmmmpStage0Area21_checked, bittt_node_rmmppppmmmpStage0Area22_checked, bittt_node_rmmppppmmmpStage0Area23_checked, bittt_node_rmmppppmmmpStage0Area24_checked, bittt_node_rmmppppmmmpStage0Area25_checked, bittt_node_rmmppppmmmpStage0Area26_checked, bittt_node_rmmppppmmmpStage0Area27_checked, bittt_node_rmmppppmmmpStage0Area28_checked, bittt_node_rmmppppmmmpStage0Area29_checked, bittt_node_rmmppppmmmpStage0Area30_checked, bittt_node_rmmppppmmmpStage0Area31_checked, bittt_node_rmmppppmmmpStage0Area32_checked, bittt_node_rmmppppmmmpStage0Area33_checked, bittt_node_rmmppppmmmpStage0Area34_checked, bittt_node_rmmppppmmmpStage0Area35_checked, bittt_node_rmmppppmmmpStage0Area36_checked, bittt_node_rmmppppmmmpStage0Area37_checked, bittt_node_rmmppppmmmpStage0Area38_checked, bittt_node_rmmppppmmmpStage0Area39_checked, bittt_node_rmmppppmmmpStage0Area40_checked, bittt_node_rmmppppmmmpStage0Area41_checked]

theorem bittt_node_rmmppppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmpStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Factors_checked : bittt_node_rmmppppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage0Factors0_checked, bittt_node_rmmppppmmmpStage0Factors1_checked, bittt_node_rmmppppmmmpStage0Factors2_checked, bittt_node_rmmppppmmmpStage0Factors3_checked, bittt_node_rmmppppmmmpStage0Factors4_checked]

def bittt_node_rmmppppmmmpStage0CutData1 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmpStage0CutBox1 : Box := [((mkRat (401519) 1000000), 1), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (146359) 200000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0CutData1 = some bittt_node_rmmppppmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData2 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmpStage0CutBox2 : Box := [((mkRat (401519) 1000000), 1), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox1 bittt_node_rmmppppmmmpStage0CutData2 = some bittt_node_rmmppppmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData3 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmpStage0CutBox3 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (54893) 500000), (mkRat (298619) 500000)), ((mkRat (180511) 1000000), (mkRat (559207) 1000000)), ((mkRat (298209) 1000000), (mkRat (416429) 500000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox2 bittt_node_rmmppppmmmpStage0CutData3 = some bittt_node_rmmppppmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData4 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmpStage0CutBox4 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (54893) 500000), (mkRat (298619) 500000)), ((mkRat (180511) 1000000), (mkRat (559207) 1000000)), ((mkRat (298209) 1000000), (mkRat (416429) 500000)), ((mkRat (12913) 62500), (mkRat (560303) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (129301) 200000)), ((mkRat (53009) 100000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox3 bittt_node_rmmppppmmmpStage0CutData4 = some bittt_node_rmmppppmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData5 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmpStage0CutBox5 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (175663) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (559207) 1000000)), ((mkRat (298209) 1000000), (mkRat (416429) 500000)), ((mkRat (213899) 1000000), (mkRat (560303) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (129301) 200000)), ((mkRat (53009) 100000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox4 bittt_node_rmmppppmmmpStage0CutData5 = some bittt_node_rmmppppmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData6 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmpStage0CutBox6 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), 1), ((mkRat (93) 1000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (559207) 1000000)), ((mkRat (398479) 1000000), (mkRat (416429) 500000)), ((mkRat (26809) 125000), (mkRat (560303) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (129301) 200000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox5 bittt_node_rmmppppmmmpStage0CutData6 = some bittt_node_rmmppppmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData7 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmpStage0CutBox7 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), (mkRat (994073) 1000000)), ((mkRat (46777) 500000), (mkRat (96607) 250000)), ((mkRat (93) 1000), (mkRat (264031) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (559207) 1000000)), ((mkRat (398479) 1000000), (mkRat (416429) 500000)), ((mkRat (26809) 125000), (mkRat (560303) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (11699) 20000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox6 bittt_node_rmmppppmmmpStage0CutData7 = some bittt_node_rmmppppmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData8 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmpStage0CutBox8 : Box := [((mkRat (401519) 1000000), (mkRat (994073) 1000000)), ((mkRat (184231) 500000), (mkRat (485781) 500000)), ((mkRat (46777) 500000), (mkRat (96607) 250000)), ((mkRat (46777) 500000), (mkRat (264031) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (559207) 1000000)), ((mkRat (398479) 1000000), (mkRat (416429) 500000)), ((mkRat (26809) 125000), (mkRat (560303) 1000000)), ((mkRat (844847) 1000000), 1), ((mkRat (147183) 250000), (mkRat (11027) 12500)), ((mkRat (760273) 1000000), (mkRat (882071) 1000000)), ((mkRat (356311) 500000), 1), ((mkRat (156691) 500000), (mkRat (11699) 20000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox7 bittt_node_rmmppppmmmpStage0CutData8 = some bittt_node_rmmppppmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData9 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmpStage0CutBox9 : Box := [((mkRat (401519) 1000000), (mkRat (242973) 250000)), ((mkRat (184231) 500000), (mkRat (485781) 500000)), ((mkRat (46777) 500000), (mkRat (3089) 8000)), ((mkRat (46777) 500000), (mkRat (264031) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (559207) 1000000)), ((mkRat (398479) 1000000), (mkRat (416429) 500000)), ((mkRat (26809) 125000), (mkRat (560303) 1000000)), ((mkRat (844847) 1000000), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (760273) 1000000), (mkRat (882071) 1000000)), ((mkRat (142713) 200000), 1), ((mkRat (156691) 500000), (mkRat (11699) 20000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox8 bittt_node_rmmppppmmmpStage0CutData9 = some bittt_node_rmmppppmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData10 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmpStage0CutBox10 : Box := [((mkRat (214941) 500000), (mkRat (242973) 250000)), ((mkRat (39159) 100000), (mkRat (485781) 500000)), ((mkRat (46777) 500000), (mkRat (3089) 8000)), ((mkRat (46777) 500000), (mkRat (264031) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (558851) 1000000)), ((mkRat (398479) 1000000), (mkRat (832719) 1000000)), ((mkRat (26809) 125000), (mkRat (139987) 250000)), ((mkRat (844847) 1000000), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (760273) 1000000), (mkRat (882071) 1000000)), ((mkRat (142713) 200000), 1), ((mkRat (156691) 500000), (mkRat (11699) 20000)), ((mkRat (90393) 125000), (mkRat (27151) 31250))]
theorem bittt_node_rmmppppmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox9 bittt_node_rmmppppmmmpStage0CutData10 = some bittt_node_rmmppppmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData11 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmpStage0CutBox11 : Box := [((mkRat (214941) 500000), (mkRat (937987) 1000000)), ((mkRat (39159) 100000), (mkRat (485781) 500000)), ((mkRat (46777) 500000), (mkRat (3089) 8000)), ((mkRat (46777) 500000), (mkRat (264031) 1000000)), ((mkRat (196249) 1000000), (mkRat (559581) 1000000)), ((mkRat (247327) 1000000), (mkRat (558851) 1000000)), ((mkRat (398479) 1000000), (mkRat (832719) 1000000)), ((mkRat (48253) 200000), (mkRat (139987) 250000)), ((mkRat (844847) 1000000), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (760273) 1000000), (mkRat (882071) 1000000)), ((mkRat (372509) 500000), 1), ((mkRat (8183) 25000), (mkRat (11699) 20000)), ((mkRat (90393) 125000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox10 bittt_node_rmmppppmmmpStage0CutData11 = some bittt_node_rmmppppmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData12 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmpStage0CutBox12 : Box := [((mkRat (214941) 500000), (mkRat (937987) 1000000)), ((mkRat (39159) 100000), (mkRat (485781) 500000)), ((mkRat (46777) 500000), (mkRat (3089) 8000)), ((mkRat (46777) 500000), (mkRat (264031) 1000000)), ((mkRat (52413) 250000), (mkRat (66593) 125000)), ((mkRat (27119) 100000), (mkRat (558851) 1000000)), ((mkRat (412891) 1000000), (mkRat (832719) 1000000)), ((mkRat (48253) 200000), (mkRat (139987) 250000)), ((mkRat (844847) 1000000), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (760273) 1000000), (mkRat (882071) 1000000)), ((mkRat (372509) 500000), 1), ((mkRat (8183) 25000), (mkRat (11699) 20000)), ((mkRat (362311) 500000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox11 bittt_node_rmmppppmmmpStage0CutData12 = some bittt_node_rmmppppmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData13 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmpStage0CutBox13 : Box := [((mkRat (214941) 500000), (mkRat (937987) 1000000)), ((mkRat (39159) 100000), (mkRat (937987) 1000000)), ((mkRat (24787) 250000), (mkRat (3089) 8000)), ((mkRat (46777) 500000), (mkRat (252439) 1000000)), ((mkRat (52413) 250000), (mkRat (66593) 125000)), ((mkRat (27119) 100000), (mkRat (558851) 1000000)), ((mkRat (412891) 1000000), (mkRat (832719) 1000000)), ((mkRat (48253) 200000), (mkRat (139987) 250000)), ((mkRat (844847) 1000000), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (763699) 1000000), (mkRat (882071) 1000000)), ((mkRat (372509) 500000), 1), ((mkRat (8183) 25000), (mkRat (144039) 250000)), ((mkRat (362311) 500000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox12 bittt_node_rmmppppmmmpStage0CutData13 = some bittt_node_rmmppppmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData14 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmpStage0CutBox14 : Box := [((mkRat (214941) 500000), (mkRat (937987) 1000000)), ((mkRat (39159) 100000), (mkRat (37331) 40000)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (52413) 250000), (mkRat (66593) 125000)), ((mkRat (27119) 100000), (mkRat (558851) 1000000)), ((mkRat (412891) 1000000), (mkRat (832719) 1000000)), ((mkRat (48253) 200000), (mkRat (139987) 250000)), ((mkRat (53597) 62500), 1), ((mkRat (589589) 1000000), (mkRat (441029) 500000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (372509) 500000), 1), ((mkRat (8183) 25000), (mkRat (144039) 250000)), ((mkRat (362311) 500000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox13 bittt_node_rmmppppmmmpStage0CutData14 = some bittt_node_rmmppppmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData15 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmpStage0CutBox15 : Box := [((mkRat (11957) 25000), (mkRat (937987) 1000000)), ((mkRat (434391) 1000000), (mkRat (37331) 40000)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (52413) 250000), (mkRat (66593) 125000)), ((mkRat (27119) 100000), (mkRat (555211) 1000000)), ((mkRat (412891) 1000000), (mkRat (832719) 1000000)), ((mkRat (48253) 200000), (mkRat (139987) 250000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (372509) 500000), 1), ((mkRat (8183) 25000), (mkRat (144039) 250000)), ((mkRat (362311) 500000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox14 bittt_node_rmmppppmmmpStage0CutData15 = some bittt_node_rmmppppmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData16 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmpStage0CutBox16 : Box := [((mkRat (11957) 25000), (mkRat (28983) 31250)), ((mkRat (434391) 1000000), (mkRat (37331) 40000)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (52413) 250000), (mkRat (66593) 125000)), ((mkRat (27119) 100000), (mkRat (555211) 1000000)), ((mkRat (412891) 1000000), (mkRat (415657) 500000)), ((mkRat (48253) 200000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (144039) 250000)), ((mkRat (362311) 500000), (mkRat (433493) 500000))]
theorem bittt_node_rmmppppmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox15 bittt_node_rmmppppmmmpStage0CutData16 = some bittt_node_rmmppppmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData17 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmpStage0CutBox17 : Box := [((mkRat (11957) 25000), (mkRat (28983) 31250)), ((mkRat (434391) 1000000), (mkRat (37331) 40000)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (52413) 250000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (412891) 1000000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (144039) 250000)), ((mkRat (362311) 500000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox16 bittt_node_rmmppppmmmpStage0CutData17 = some bittt_node_rmmppppmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage0CutData18 : List Cut := (bittt_node_rmmppppmmmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmppppmmmpStage0CutBox18 : Box := [((mkRat (11957) 25000), (mkRat (28983) 31250)), ((mkRat (434391) 1000000), (mkRat (28983) 31250)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (21829) 100000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0CutBox17 bittt_node_rmmppppmmmpStage0CutData18 = some bittt_node_rmmppppmmmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0.coordinate.updates = some bittt_node_rmmppppmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmpStage0CutData1 ++ (bittt_node_rmmppppmmmpStage0CutData2 ++ (bittt_node_rmmppppmmmpStage0CutData3 ++ (bittt_node_rmmppppmmmpStage0CutData4 ++ (bittt_node_rmmppppmmmpStage0CutData5 ++ (bittt_node_rmmppppmmmpStage0CutData6 ++ (bittt_node_rmmppppmmmpStage0CutData7 ++ (bittt_node_rmmppppmmmpStage0CutData8 ++ (bittt_node_rmmppppmmmpStage0CutData9 ++ (bittt_node_rmmppppmmmpStage0CutData10 ++ (bittt_node_rmmppppmmmpStage0CutData11 ++ (bittt_node_rmmppppmmmpStage0CutData12 ++ (bittt_node_rmmppppmmmpStage0CutData13 ++ (bittt_node_rmmppppmmmpStage0CutData14 ++ (bittt_node_rmmppppmmmpStage0CutData15 ++ (bittt_node_rmmppppmmmpStage0CutData16 ++ (bittt_node_rmmppppmmmpStage0CutData17 ++ (bittt_node_rmmppppmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmpStage0CutBox18 = bittt_node_rmmppppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0Input updates = some bittt_node_rmmppppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage0Cut17_checked (bittt_node_rmmppppmmmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmmppppmmmpStage0Coordinate_checked :
    bittt_node_rmmppppmmmpStage0.coordinate.check .bittt bittt_node_rmmppppmmmpStage0Input bittt_node_rmmppppmmmpStage0Facts5 bittt_node_rmmppppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmpStage0Factors_checked bittt_node_rmmppppmmmpStage0Cuts_checked

theorem bittt_node_rmmppppmmmpStage0_checked : bittt_node_rmmppppmmmpStage0.check .bittt bittt_node_rmmppppmmmpStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmpStage0Signs_checked bittt_node_rmmppppmmmpStage0Area_checked (bittt_node_rmmppppmmmpStage0Records_eq ▸ bittt_node_rmmppppmmmpStage0Coordinate_checked)

def bittt_node_rmmppppmmmpStage1Input : Box := [((mkRat (11957) 25000), (mkRat (28983) 31250)), ((mkRat (434391) 1000000), (mkRat (28983) 31250)), ((mkRat (24787) 250000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (252439) 1000000)), ((mkRat (21829) 100000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (763699) 1000000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]

def bittt_node_rmmppppmmmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmpStage1Facts1 : List SFact := bittt_node_rmmppppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts0
theorem bittt_node_rmmppppmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts0 bittt_node_rmmppppmmmpStage1SignData1 = some bittt_node_rmmppppmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmpStage1Facts2 : List SFact := bittt_node_rmmppppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts1
theorem bittt_node_rmmppppmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts1 bittt_node_rmmppppmmmpStage1SignData2 = some bittt_node_rmmppppmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmpStage1Facts3 : List SFact := bittt_node_rmmppppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts2
theorem bittt_node_rmmppppmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts2 bittt_node_rmmppppmmmpStage1SignData3 = some bittt_node_rmmppppmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmpStage1Facts4 : List SFact := bittt_node_rmmppppmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts3
theorem bittt_node_rmmppppmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts3 bittt_node_rmmppppmmmpStage1SignData4 = some bittt_node_rmmppppmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 32).take 8
def bittt_node_rmmppppmmmpStage1Facts5 : List SFact := bittt_node_rmmppppmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts4
theorem bittt_node_rmmppppmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts4 bittt_node_rmmppppmmmpStage1SignData5 = some bittt_node_rmmppppmmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1SignData6 : List SignStep := (bittt_node_rmmppppmmmpStage1.signs.drop 40).take 1
def bittt_node_rmmppppmmmpStage1Facts6 : List SFact := bittt_node_rmmppppmmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpStage1Facts5
theorem bittt_node_rmmppppmmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts5 bittt_node_rmmppppmmmpStage1SignData6 = some bittt_node_rmmppppmmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts0 bittt_node_rmmppppmmmpStage1.signs = some bittt_node_rmmppppmmmpStage1Facts6 := by
  let chunks := bittt_node_rmmppppmmmpStage1SignData1 ++ (bittt_node_rmmppppmmmpStage1SignData2 ++ (bittt_node_rmmppppmmmpStage1SignData3 ++ (bittt_node_rmmppppmmmpStage1SignData4 ++ (bittt_node_rmmppppmmmpStage1SignData5 ++ (bittt_node_rmmppppmmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts0 steps = some bittt_node_rmmppppmmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmmppppmmmpStage1Signs5_checked (bittt_node_rmmppppmmmpStage1Signs6_checked))))))

theorem bittt_node_rmmppppmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.area.seeds (64,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Seeds_checked : bittt_node_rmmppppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage1Seeds0_checked, bittt_node_rmmppppmmmpStage1Seeds1_checked, bittt_node_rmmppppmmmpStage1Seeds2_checked, bittt_node_rmmppppmmmpStage1Seeds3_checked, bittt_node_rmmppppmmmpStage1Seeds4_checked, bittt_node_rmmppppmmmpStage1Seeds5_checked, bittt_node_rmmppppmmmpStage1Seeds6_checked, bittt_node_rmmppppmmmpStage1Seeds7_checked, bittt_node_rmmppppmmmpStage1Seeds8_checked]

def bittt_node_rmmppppmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (11957) 25000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (261009353) 2500000000))⟩,
    ⟨17, true, ((mkRat (640859329) 1562500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (434391) 1000000))⟩,
    ⟨25, true, ((mkRat (124266667761) 1000000000000))⟩,
    ⟨28, true, ((mkRat (329628488139) 1000000000000))⟩,
    ⟨34, true, ((mkRat (903330252023) 1000000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (421374650141) 1000000000000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (116891102819) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (989466811) 7812500000))⟩,
    ⟨124, true, ((mkRat (3858370881) 31250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (34867646379) 250000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (28983) 31250))⟩,
    ⟨14, false, ((mkRat (7316439537) 31250000000))⟩,
    ⟨18, false, ((mkRat (25540196379) 31250000000))⟩,
    ⟨24, false, ((mkRat (28983) 31250))⟩,
    ⟨34, false, ((mkRat (61885604631) 62500000000))⟩,
    ⟨37, false, ((mkRat (6219222143) 7812500000))⟩,
    ⟨39, false, ((mkRat (208081264561) 250000000000))⟩,
    ⟨47, false, ((mkRat (235170855019) 250000000000))⟩,
    ⟨48, false, ((mkRat (201494155577) 250000000000))⟩,
    ⟨89, false, ((mkRat (254125248607) 500000000000))⟩,
    ⟨345, false, ((mkRat (284813481207) 500000000000))⟩,
    ⟨347, false, ((mkRat (176102377581) 250000000000))⟩,
    ⟨348, false, ((mkRat (35226240969) 50000000000))⟩,
    ⟨357, false, ((mkRat (61124797227) 100000000000))⟩,
    ⟨479, false, ((mkRat (217611130609) 1000000000000))⟩,
    ⟨489, false, ((mkRat (42661176511) 200000000000))⟩,
    ⟨49, false, ((mkRat (433977) 1000000))⟩,
    ⟨35, true, ((mkRat (76427) 500000))⟩,
    ⟨45, true, ((mkRat (153) 1250))⟩,
    ⟨35, true, ((mkRat (204091) 1000000))⟩,
    ⟨57, true, ((mkRat (47101) 500000))⟩,
    ⟨45, true, ((mkRat (148377) 1000000))⟩,
    ⟨36, true, ((mkRat (90401) 500000))⟩,
    ⟨134, true, ((mkRat (21351) 100000))⟩,
    ⟨347, true, ((mkRat (342303) 1000000))⟩,
    ⟨49, true, ((mkRat (26361) 125000))⟩,
    ⟨348, true, ((mkRat (342303) 1000000))⟩,
    ⟨78, true, ((mkRat (147233) 1000000))⟩,
    ⟨379, true, ((mkRat (208511) 1000000))⟩,
    ⟨135, true, ((mkRat (15021) 125000))⟩,
    ⟨456, true, ((mkRat (31169) 250000))⟩,
    ⟨245, true, ((mkRat (130529) 1000000))⟩,
    ⟨259, true, ((mkRat (24593) 200000))⟩,
    ⟨579, true, ((mkRat (119611) 1000000))⟩,
    ⟨589, true, ((mkRat (59749) 500000))⟩,
    ⟨368, true, ((mkRat (50521) 500000))⟩,
    ⟨568, true, ((mkRat (2433) 25000))⟩,
    ⟨679, true, ((mkRat (32911) 250000))⟩,
    ⟨389, true, ((mkRat (109207) 500000))⟩,
    ⟨29, true, ((mkRat (340231) 1000000))⟩,
    ⟨46, false, ((mkRat (44773) 62500))⟩,
    ⟨38, true, ((mkRat (54957) 125000))⟩,
    ⟨37, true, ((mkRat (183401) 500000))⟩,
    ⟨46, true, ((mkRat (366053) 1000000))⟩,
    ⟨89, false, ((mkRat (502089) 1000000))⟩,
    ⟨79, true, ((mkRat (306813) 1000000))⟩,
    ⟨89, true, ((mkRat (152749) 500000))⟩,
    ⟨345, true, ((mkRat (77669) 250000))⟩,
    ⟨347, true, ((mkRat (394511) 1000000))⟩,
    ⟨348, true, ((mkRat (202207) 500000))⟩,
    ⟨358, true, ((mkRat (145681) 500000))⟩,
    ⟨467, true, ((mkRat (79411) 250000))⟩,
    ⟨68, true, ((mkRat (71033) 500000))⟩,
    ⟨459, true, ((mkRat (54137) 500000))⟩,
    ⟨578, true, ((mkRat (1719) 15625))⟩,
    ⟨367, true, ((mkRat (106487) 1000000))⟩,
    ⟨568, true, ((mkRat (60019) 500000))⟩,
    ⟨45, true, ((mkRat (38161) 250000))⟩,
    ⟨145, true, ((mkRat (21293) 200000))⟩,
    ⟨458, true, ((mkRat (164627) 500000))⟩,
    ⟨579, true, ((mkRat (126143) 1000000))⟩,
    ⟨589, true, ((mkRat (126809) 1000000))⟩,
    ⟨678, true, ((mkRat (99059) 1000000))⟩,
    ⟨235, true, ((mkRat (12379) 125000))⟩,
    ⟨57, true, ((mkRat (107963) 1000000))⟩,
    ⟨567, true, ((mkRat (30017) 250000))⟩,
    ⟨49, false, ((mkRat (407479) 1000000))⟩,
    ⟨379, true, ((mkRat (119439) 500000))⟩,
    ⟨679, true, ((mkRat (89867) 500000))⟩,
    ⟨35, true, ((mkRat (104991) 500000))⟩,
    ⟨45, true, ((mkRat (20951) 125000))⟩,
    ⟨345, false, ((mkRat (265613) 500000))⟩,
    ⟨457, false, ((mkRat (615287) 1000000))⟩,
    ⟨36, true, ((mkRat (194903) 1000000))⟩,
    ⟨367, true, ((mkRat (117909) 1000000))⟩,
    ⟨368, true, ((mkRat (121807) 1000000))⟩,
    ⟨467, false, ((mkRat (565489) 1000000))⟩,
    ⟨19, true, ((mkRat (92869) 500000))⟩,
    ⟨389, false, ((mkRat (506217) 1000000))⟩,
    ⟨89, false, ((mkRat (246649) 500000))⟩,
    ⟨37, true, ((mkRat (101453) 250000))⟩,
    ⟨38, true, ((mkRat (57347) 125000))⟩,
    ⟨79, true, ((mkRat (163553) 500000))⟩,
    ⟨89, true, ((mkRat (312809) 1000000))⟩,
    ⟨347, true, ((mkRat (212439) 500000))⟩,
    ⟨357, true, ((mkRat (330977) 1000000))⟩,
    ⟨467, true, ((mkRat (182867) 500000))⟩,
    ⟨18, true, ((mkRat (378311) 1000000))⟩,
    ⟨15, true, ((mkRat (53169) 500000))⟩,
    ⟨25, true, ((mkRat (63143) 500000))⟩,
    ⟨35, true, ((mkRat (217329) 1000000))⟩,
    ⟨57, true, ((mkRat (110697) 1000000))⟩,
    ⟨45, true, ((mkRat (34119) 200000))⟩,
    ⟨234, true, ((mkRat (4849) 31250))⟩,
    ⟨36, true, ((mkRat (19619) 100000))⟩,
    ⟨367, true, ((mkRat (5293) 40000))⟩,
    ⟨134, true, ((mkRat (45479) 200000))⟩,
    ⟨78, true, ((mkRat (15217) 100000))⟩,
    ⟨135, true, ((mkRat (123807) 1000000))⟩,
    ⟨456, true, ((mkRat (130303) 1000000))⟩,
    ⟨245, true, ((mkRat (3399) 25000))⟩,
    ⟨259, true, ((mkRat (64123) 500000))⟩,
    ⟨579, true, ((mkRat (30587) 200000))⟩,
    ⟨589, true, ((mkRat (28973) 200000))⟩,
    ⟨368, true, ((mkRat (4127) 31250))⟩,
    ⟨389, true, ((mkRat (270713) 1000000))⟩,
    ⟨29, true, ((mkRat (86883) 250000))⟩,
    ⟨46, false, ((mkRat (35049) 50000))⟩,
    ⟨38, true, ((mkRat (501767) 1000000))⟩,
    ⟨37, true, ((mkRat (84303) 200000))⟩,
    ⟨89, true, ((mkRat (66173) 200000))⟩,
    ⟨345, true, ((mkRat (316303) 1000000))⟩,
    ⟨348, true, ((mkRat (456713) 1000000))⟩,
    ⟨357, true, ((mkRat (345393) 1000000))⟩,
    ⟨358, true, ((mkRat (172551) 500000))⟩,
    ⟨458, true, ((mkRat (346139) 1000000))⟩,
    ⟨68, true, ((mkRat (9029) 62500))⟩,
    ⟨459, true, ((mkRat (1699) 15625))⟩,
    ⟨578, true, ((mkRat (111901) 1000000))⟩,
    ⟨568, true, ((mkRat (12711) 100000))⟩,
    ⟨145, true, ((mkRat (6751) 62500))⟩,
    ⟨678, true, ((mkRat (99611) 1000000))⟩,
    ⟨235, true, ((mkRat (101247) 1000000))⟩,
    ⟨57, true, ((mkRat (112287) 1000000))⟩,
    ⟨567, true, ((mkRat (125869) 1000000))⟩,
    ⟨49, false, ((mkRat (11941) 31250))⟩,
    ⟨379, true, ((mkRat (267147) 1000000))⟩,
    ⟨679, true, ((mkRat (206691) 1000000))⟩,
    ⟨25, true, ((mkRat (127663) 1000000))⟩,
    ⟨35, true, ((mkRat (112717) 500000))⟩,
    ⟨345, false, ((mkRat (513187) 1000000))⟩,
    ⟨457, false, ((mkRat (38093) 62500))⟩,
    ⟨458, false, ((mkRat (271147) 500000))⟩,
    ⟨36, true, ((mkRat (40911) 200000))⟩,
    ⟨367, true, ((mkRat (34897) 250000))⟩,
    ⟨368, true, ((mkRat (29061) 200000))⟩,
    ⟨456, false, ((mkRat (327187) 1000000))⟩,
    ⟨467, false, ((mkRat (111911) 200000))⟩,
    ⟨468, false, ((mkRat (547451) 1000000))⟩,
    ⟨89, false, ((mkRat (488763) 1000000))⟩,
    ⟨29, true, ((mkRat (348909) 1000000))⟩,
    ⟨37, true, ((mkRat (437143) 1000000))⟩,
    ⟨79, true, ((mkRat (179111) 500000))⟩,
    ⟨347, true, ((mkRat (453147) 1000000))⟩,
    ⟨358, true, ((mkRat (73083) 200000))⟩,
    ⟨458, true, ((mkRat (346601) 1000000))⟩,
    ⟨467, true, ((mkRat (392691) 1000000))⟩,
    ⟨18, true, ((mkRat (382349) 1000000))⟩,
    ⟨15, true, ((mkRat (108093) 1000000))⟩,
    ⟨25, true, ((mkRat (129109) 1000000))⟩,
    ⟨35, true, ((mkRat (113763) 500000))⟩,
    ⟨45, true, ((mkRat (86089) 500000))⟩,
    ⟨234, true, ((mkRat (15847) 100000))⟩,
    ⟨36, true, ((mkRat (102467) 500000))⟩,
    ⟨124, true, ((mkRat (64179) 500000))⟩,
    ⟨134, true, ((mkRat (24249) 100000))⟩,
    ⟨367, true, ((mkRat (36849) 250000))⟩,
    ⟨78, true, ((mkRat (31569) 200000))⟩,
    ⟨135, true, ((mkRat (24849) 200000))⟩,
    ⟨57, true, ((mkRat (28459) 250000))⟩,
    ⟨456, true, ((mkRat (131327) 1000000))⟩,
    ⟨245, true, ((mkRat (68571) 500000))⟩,
    ⟨158, true, ((mkRat (47919) 250000))⟩,
    ⟨259, true, ((mkRat (129811) 1000000))⟩,
    ⟨579, true, ((mkRat (41921) 250000))⟩,
    ⟨589, true, ((mkRat (157323) 1000000))⟩,
    ⟨258, true, ((mkRat (103873) 500000))⟩,
    ⟨389, true, ((mkRat (291909) 1000000))⟩,
    ⟨18, true, ((mkRat (392769) 1000000))⟩,
    ⟨29, true, ((mkRat (4399) 12500))⟩,
    ⟨46, false, ((mkRat (173059) 250000))⟩,
    ⟨38, true, ((mkRat (277033) 500000))⟩,
    ⟨37, true, ((mkRat (44533) 100000))⟩,
    ⟨79, true, ((mkRat (9363) 25000))⟩,
    ⟨89, true, ((mkRat (343323) 1000000))⟩,
    ⟨345, true, ((mkRat (317327) 1000000))⟩,
    ⟨348, true, ((mkRat (477909) 1000000))⟩,
    ⟨357, true, ((mkRat (73253) 200000))⟩,
    ⟨458, true, ((mkRat (359059) 1000000))⟩,
    ⟨68, true, ((mkRat (145701) 1000000))⟩,
    ⟨459, true, ((mkRat (13599) 125000))⟩,
    ⟨145, true, ((mkRat (109703) 1000000))⟩,
    ⟨678, true, ((mkRat (20049) 200000))⟩,
    ⟨235, true, ((mkRat (20359) 200000))⟩,
    ⟨567, true, ((mkRat (16141) 125000))⟩,
    ⟨49, false, ((mkRat (184827) 500000))⟩,
    ⟨379, true, ((mkRat (143533) 500000))⟩,
    ⟨679, true, ((mkRat (44511) 200000))⟩,
    ⟨15, true, ((mkRat (27519) 250000))⟩,
    ⟨25, true, ((mkRat (64841) 500000))⟩,
    ⟨35, true, ((mkRat (237477) 1000000))⟩,
    ⟨345, false, ((mkRat (63091) 125000))⟩,
    ⟨457, false, ((mkRat (121283) 200000))⟩,
    ⟨458, false, ((mkRat (67481) 125000))⟩,
    ⟨36, true, ((mkRat (105101) 500000))⟩,
    ⟨367, true, ((mkRat (75491) 500000))⟩,
    ⟨456, false, ((mkRat (39841) 125000))⟩,
    ⟨467, false, ((mkRat (556561) 1000000))⟩,
    ⟨468, false, ((mkRat (34023) 62500))⟩,
    ⟨259, true, ((mkRat (65213) 500000))⟩,
    ⟨89, false, ((mkRat (242951) 500000))⟩,
    ⟨18, true, ((mkRat (6168) 15625))⟩,
    ⟨24, true, ((mkRat (219501) 500000))⟩,
    ⟨29, true, ((mkRat (88277) 250000))⟩,
    ⟨37, true, ((mkRat (56773) 125000))⟩,
    ⟨347, true, ((mkRat (236533) 500000))⟩,
    ⟨357, true, ((mkRat (37311) 100000))⟩,
    ⟨457, true, ((mkRat (92369) 250000))⟩,
    ⟨467, true, ((mkRat (81711) 200000))⟩,
    ⟨15, true, ((mkRat (111103) 1000000))⟩,
    ⟨25, true, ((mkRat (130673) 1000000))⟩,
    ⟨35, true, ((mkRat (1911) 8000))⟩,
    ⟨45, true, ((mkRat (21649) 125000))⟩,
    ⟨234, true, ((mkRat (160797) 1000000))⟩,
    ⟨36, true, ((mkRat (10523) 50000))⟩,
    ⟨124, true, ((mkRat (33461) 250000))⟩,
    ⟨134, true, ((mkRat (250663) 1000000))⟩,
    ⟨479, false, ((mkRat (43361) 200000))⟩,
    ⟨367, true, ((mkRat (156887) 1000000))⟩,
    ⟨78, true, ((mkRat (2576) 15625))⟩,
    ⟨135, true, ((mkRat (124439) 1000000))⟩,
    ⟨57, true, ((mkRat (117579) 1000000))⟩,
    ⟨456, true, ((mkRat (32971) 250000))⟩,
    ⟨245, true, ((mkRat (69223) 500000))⟩,
    ⟨157, true, ((mkRat (95309) 500000))⟩,
    ⟨158, true, ((mkRat (50557) 250000))⟩,
    ⟨259, true, ((mkRat (130989) 1000000))⟩,
    ⟨579, true, ((mkRat (351) 2000))⟩,
    ⟨589, true, ((mkRat (2557) 15625))⟩,
    ⟨257, true, ((mkRat (109609) 500000))⟩,
    ⟨389, true, ((mkRat (61373) 200000))⟩,
    ⟨17, true, ((mkRat (4193) 10000))⟩,
    ⟨18, true, ((mkRat (406331) 1000000))⟩,
    ⟨29, true, ((mkRat (177331) 500000))⟩,
    ⟨46, false, ((mkRat (68671) 100000))⟩,
    ⟨38, true, ((mkRat (287631) 500000))⟩,
    ⟨37, true, ((mkRat (460347) 1000000))⟩,
    ⟨79, true, ((mkRat (386079) 1000000))⟩,
    ⟨89, true, ((mkRat (21853) 62500))⟩,
    ⟨345, true, ((mkRat (79471) 250000))⟩,
    ⟨348, true, ((mkRat (98573) 200000))⟩,
    ⟨357, true, ((mkRat (75803) 200000))⟩,
    ⟨458, true, ((mkRat (1142) 3125))⟩,
    ⟨68, true, ((mkRat (146481) 1000000))⟩,
    ⟨459, true, ((mkRat (108817) 1000000))⟩,
    ⟨145, true, ((mkRat (13827) 125000))⟩,
    ⟨678, true, ((mkRat (101029) 1000000))⟩,
    ⟨235, true, ((mkRat (102181) 1000000))⟩,
    ⟨567, true, ((mkRat (2049) 15625))⟩,
    ⟨49, false, ((mkRat (363329) 1000000))⟩,
    ⟨379, true, ((mkRat (300267) 1000000))⟩,
    ⟨679, true, ((mkRat (115997) 500000))⟩,
    ⟨15, true, ((mkRat (2833) 25000))⟩,
    ⟨25, true, ((mkRat (13097) 100000))⟩,
    ⟨35, true, ((mkRat (60733) 250000))⟩,
    ⟨345, false, ((mkRat (499007) 1000000))⟩,
    ⟨457, false, ((mkRat (604293) 1000000))⟩,
    ⟨458, false, ((mkRat (538281) 1000000))⟩,
    ⟨36, true, ((mkRat (213629) 1000000))⟩,
    ⟨367, true, ((mkRat (79401) 500000))⟩,
    ⟨456, false, ((mkRat (313007) 1000000))⟩,
    ⟨467, false, ((mkRat (55447) 100000))⟩,
    ⟨468, false, ((mkRat (3389) 6250))⟩,
    ⟨19, true, ((mkRat (93473) 500000))⟩,
    ⟨46, true, ((mkRat (204537) 500000))⟩,
    ⟨89, false, ((mkRat (483387) 1000000))⟩,
    ⟨259, true, ((mkRat (26637) 200000))⟩,
    ⟨18, true, ((mkRat (102137) 250000))⟩,
    ⟨24, true, ((mkRat (27663) 62500))⟩,
    ⟨29, true, ((mkRat (71431) 200000))⟩,
    ⟨37, true, ((mkRat (465431) 1000000))⟩,
    ⟨347, true, ((mkRat (486267) 1000000))⟩,
    ⟨357, true, ((mkRat (191469) 500000))⟩,
    ⟨457, true, ((mkRat (377317) 1000000))⟩,
    ⟨467, true, ((mkRat (208997) 500000))⟩,
    ⟨15, true, ((mkRat (14321) 125000))⟩,
    ⟨25, true, ((mkRat (132131) 1000000))⟩,
    ⟨35, true, ((mkRat (61049) 250000))⟩,
    ⟨45, true, ((mkRat (174093) 1000000))⟩,
    ⟨234, true, ((mkRat (8117) 50000))⟩,
    ⟨36, true, ((mkRat (26733) 125000))⟩,
    ⟨124, true, ((mkRat (137097) 1000000))⟩,
    ⟨134, true, ((mkRat (255027) 1000000))⟩,
    ⟨479, false, ((mkRat (211873) 1000000))⟩,
    ⟨489, false, ((mkRat (211919) 1000000))⟩,
    ⟨367, true, ((mkRat (40789) 250000))⟩,
    ⟨78, true, ((mkRat (531) 3125))⟩,
    ⟨135, true, ((mkRat (623) 5000))⟩,
    ⟨57, true, ((mkRat (120077) 1000000))⟩,
    ⟨68, true, ((mkRat (73657) 500000))⟩,
    ⟨456, true, ((mkRat (132241) 1000000))⟩,
    ⟨245, true, ((mkRat (27837) 200000))⟩,
    ⟨157, true, ((mkRat (195589) 1000000))⟩,
    ⟨158, true, ((mkRat (104311) 500000))⟩,
    ⟨579, true, ((mkRat (5653) 31250))⟩,
    ⟨589, true, ((mkRat (167277) 1000000))⟩,
    ⟨257, true, ((mkRat (226299) 1000000))⟩,
    ⟨389, true, ((mkRat (9877) 31250))⟩,
    ⟨13, true, ((mkRat (120841) 250000))⟩,
    ⟨17, true, ((mkRat (215117) 500000))⟩,
    ⟨18, true, ((mkRat (41619) 100000))⟩,
    ⟨29, true, ((mkRat (89579) 250000))⟩,
    ⟨46, false, ((mkRat (341653) 500000))⟩,
    ⟨38, true, ((mkRat (295109) 500000))⟩,
    ⟨37, true, ((mkRat (23501) 50000))⟩,
    ⟨79, true, ((mkRat (393973) 1000000))⟩,
    ⟨89, true, ((mkRat (353277) 1000000))⟩,
    ⟨345, true, ((mkRat (318241) 1000000))⟩,
    ⟨348, true, ((mkRat (31379) 62500))⟩,
    ⟨357, true, ((mkRat (96823) 250000))⟩,
    ⟨458, true, ((mkRat (184547) 500000))⟩,
    ⟨459, true, ((mkRat (108837) 1000000))⟩,
    ⟨16, false, ((mkRat (172649) 250000))⟩,
    ⟨145, true, ((mkRat (1736) 15625))⟩,
    ⟨678, true, ((mkRat (50797) 500000))⟩,
    ⟨235, true, ((mkRat (102437) 1000000))⟩,
    ⟨567, true, ((mkRat (33089) 250000))⟩,
    ⟨49, false, ((mkRat (3597) 10000))⟩,
    ⟨379, true, ((mkRat (308881) 1000000))⟩,
    ⟨679, true, ((mkRat (2377) 10000))⟩,
    ⟨15, true, ((mkRat (58019) 500000))⟩,
    ⟨25, true, ((mkRat (26471) 200000))⟩,
    ⟨35, true, ((mkRat (247073) 1000000))⟩,
    ⟨345, false, ((mkRat (247341) 500000))⟩,
    ⟨457, false, ((mkRat (601593) 1000000))⟩,
    ⟨458, false, ((mkRat (536621) 1000000))⟩,
    ⟨36, true, ((mkRat (8651) 40000))⟩,
    ⟨367, true, ((mkRat (41057) 250000))⟩,
    ⟨456, false, ((mkRat (154341) 500000))⟩,
    ⟨467, false, ((mkRat (138163) 250000))⟩,
    ⟨468, false, ((mkRat (540509) 1000000))⟩,
    ⟨19, true, ((mkRat (189061) 1000000))⟩,
    ⟨46, true, ((mkRat (4111) 10000))⟩,
    ⟨367, false, ((mkRat (96473) 250000))⟩,
    ⟨89, false, ((mkRat (240667) 500000))⟩,
    ⟨259, true, ((mkRat (2114) 15625))⟩,
    ⟨18, true, ((mkRat (20883) 50000))⟩,
    ⟨24, true, ((mkRat (445633) 1000000))⟩,
    ⟨29, true, ((mkRat (360651) 1000000))⟩,
    ⟨37, true, ((mkRat (473503) 1000000))⟩,
    ⟨47, true, ((mkRat (697861) 1000000))⟩,
    ⟨347, true, ((mkRat (494881) 1000000))⟩,
    ⟨357, true, ((mkRat (24349) 62500))⟩,
    ⟨457, true, ((mkRat (382733) 1000000))⟩,
    ⟨467, true, ((mkRat (4237) 10000))⟩,
    ⟨15, true, ((mkRat (58613) 500000))⟩,
    ⟨28, true, ((mkRat (165407) 500000))⟩,
    ⟨25, true, ((mkRat (167) 1250))⟩,
    ⟨35, true, ((mkRat (248127) 1000000))⟩,
    ⟨45, true, ((mkRat (43709) 250000))⟩,
    ⟨234, true, ((mkRat (81673) 500000))⟩,
    ⟨36, true, ((mkRat (216473) 1000000))⟩,
    ⟨124, true, ((mkRat (69631) 500000))⟩,
    ⟨134, true, ((mkRat (257599) 1000000))⟩,
    ⟨49, true, ((mkRat (105699) 500000))⟩,
    ⟨479, false, ((mkRat (41729) 200000))⟩,
    ⟨489, false, ((mkRat (209089) 1000000))⟩,
    ⟨367, true, ((mkRat (167529) 1000000))⟩,
    ⟨456, true, ((mkRat (134009) 1000000))⟩,
    ⟨78, true, ((mkRat (86667) 500000))⟩,
    ⟨135, true, ((mkRat (124727) 1000000))⟩,
    ⟨57, true, ((mkRat (24353) 200000))⟩,
    ⟨68, true, ((mkRat (7457) 50000))⟩,
    ⟨245, true, ((mkRat (139789) 1000000))⟩,
    ⟨157, true, ((mkRat (1597) 8000))⟩,
    ⟨158, true, ((mkRat (42617) 200000))⟩,
    ⟨579, true, ((mkRat (9227) 50000))⟩,
    ⟨589, true, ((mkRat (169433) 1000000))⟩,
    ⟨257, true, ((mkRat (231369) 1000000))⟩,
    ⟨389, true, ((mkRat (321973) 1000000))⟩,
    ⟨13, true, ((mkRat (3063) 6250))⟩,
    ⟨17, true, ((mkRat (54827) 125000))⟩,
    ⟨18, true, ((mkRat (423311) 1000000))⟩,
    ⟨29, true, ((mkRat (45237) 125000))⟩,
    ⟨46, false, ((mkRat (680697) 1000000))⟩,
    ⟨38, true, ((mkRat (599417) 1000000))⟩,
    ⟨37, true, ((mkRat (238501) 500000))⟩,
    ⟨47, true, ((mkRat (698371) 1000000))⟩,
    ⟨79, true, ((mkRat (79861) 200000))⟩,
    ⟨89, true, ((mkRat (355433) 1000000))⟩,
    ⟨345, true, ((mkRat (320009) 1000000))⟩,
    ⟨348, true, ((mkRat (507973) 1000000))⟩,
    ⟨357, true, ((mkRat (78577) 200000))⟩,
    ⟨458, true, ((mkRat (37127) 100000))⟩,
    ⟨459, true, ((mkRat (6809) 62500))⟩,
    ⟨16, false, ((mkRat (68877) 100000))⟩,
    ⟨145, true, ((mkRat (111391) 1000000))⟩,
    ⟨678, true, ((mkRat (12747) 125000))⟩,
    ⟨235, true, ((mkRat (10261) 100000))⟩,
    ⟨567, true, ((mkRat (26621) 200000))⟩,
    ⟨49, false, ((mkRat (44693) 125000))⟩,
    ⟨379, true, ((mkRat (314537) 1000000))⟩,
    ⟨679, true, ((mkRat (241191) 1000000))⟩,
    ⟨15, true, ((mkRat (59159) 500000))⟩,
    ⟨25, true, ((mkRat (1673) 12500))⟩,
    ⟨35, true, ((mkRat (49981) 200000))⟩,
    ⟨45, true, ((mkRat (87467) 500000))⟩,
    ⟨345, false, ((mkRat (491427) 1000000))⟩,
    ⟨457, false, ((mkRat (599523) 1000000))⟩,
    ⟨458, false, ((mkRat (21397) 40000))⟩,
    ⟨36, true, ((mkRat (218243) 1000000))⟩,
    ⟨367, true, ((mkRat (33601) 200000))⟩,
    ⟨456, false, ((mkRat (305427) 1000000))⟩,
    ⟨467, false, ((mkRat (110251) 200000))⟩,
    ⟨468, false, ((mkRat (269551) 500000))⟩,
    ⟨19, true, ((mkRat (95527) 500000))⟩,
    ⟨49, true, ((mkRat (42293) 200000))⟩,
    ⟨46, true, ((mkRat (103297) 250000))⟩,
    ⟨367, false, ((mkRat (385143) 1000000))⟩,
    ⟨89, false, ((mkRat (119907) 250000))⟩,
    ⟨259, true, ((mkRat (27363) 200000))⟩,
    ⟨18, true, ((mkRat (424403) 1000000))⟩,
    ⟨24, true, ((mkRat (448563) 1000000))⟩,
    ⟨29, true, ((mkRat (72731) 200000))⟩,
    ⟨37, true, ((mkRat (29953) 62500))⟩,
    ⟨47, true, ((mkRat (70377) 100000))⟩,
    ⟨347, true, ((mkRat (500537) 1000000))⟩,
    ⟨357, true, ((mkRat (39411) 100000))⟩,
    ⟨457, true, ((mkRat (96621) 250000))⟩,
    ⟨467, true, ((mkRat (427191) 1000000))⟩,
    ⟨15, true, ((mkRat (119337) 1000000))⟩,
    ⟨28, true, ((mkRat (42091) 125000))⟩,
    ⟨25, true, ((mkRat (33951) 250000))⟩,
    ⟨35, true, ((mkRat (250793) 1000000))⟩,
    ⟨45, true, ((mkRat (175569) 1000000))⟩,
    ⟨234, true, ((mkRat (164007) 1000000))⟩,
    ⟨36, true, ((mkRat (218411) 1000000))⟩,
    ⟨124, true, ((mkRat (2201) 15625))⟩,
    ⟨134, true, ((mkRat (259153) 1000000))⟩,
    ⟨49, true, ((mkRat (106089) 500000))⟩,
    ⟨479, false, ((mkRat (51589) 250000))⟩,
    ⟨489, false, ((mkRat (207407) 1000000))⟩,
    ⟨367, true, ((mkRat (34121) 200000))⟩,
    ⟨456, true, ((mkRat (135293) 1000000))⟩,
    ⟨78, true, ((mkRat (8771) 50000))⟩,
    ⟨135, true, ((mkRat (24969) 200000))⟩,
    ⟨57, true, ((mkRat (30737) 250000))⟩,
    ⟨68, true, ((mkRat (37613) 250000))⟩,
    ⟨569, true, ((mkRat (46803) 500000))⟩,
    ⟨245, true, ((mkRat (70447) 500000))⟩,
    ⟨157, true, ((mkRat (202973) 1000000))⟩,
    ⟨158, true, ((mkRat (54039) 250000))⟩,
    ⟨579, true, ((mkRat (187609) 1000000))⟩,
    ⟨589, true, ((mkRat (42829) 250000))⟩,
    ⟨257, true, ((mkRat (117601) 500000))⟩,
    ⟨389, true, ((mkRat (325813) 1000000))⟩,
    ⟨13, true, ((mkRat (19799) 40000))⟩,
    ⟨17, true, ((mkRat (222629) 500000))⟩,
    ⟨18, true, ((mkRat (428493) 1000000))⟩,
    ⟨29, true, ((mkRat (365619) 1000000))⟩,
    ⟨46, false, ((mkRat (678759) 1000000))⟩,
    ⟨38, true, ((mkRat (302663) 500000))⟩,
    ⟨37, true, ((mkRat (15063) 31250))⟩,
    ⟨47, true, ((mkRat (704483) 1000000))⟩,
    ⟨69, true, ((mkRat (139803) 500000))⟩,
    ⟨79, true, ((mkRat (403557) 1000000))⟩,
    ⟨89, true, ((mkRat (89329) 250000))⟩,
    ⟨345, true, ((mkRat (321293) 1000000))⟩,
    ⟨348, true, ((mkRat (511813) 1000000))⟩,
    ⟨357, true, ((mkRat (39671) 100000))⟩,
    ⟨359, true, ((mkRat (139803) 500000))⟩,
    ⟨458, true, ((mkRat (18663) 50000))⟩,
    ⟨459, true, ((mkRat (109091) 1000000))⟩,
    ⟨16, false, ((mkRat (171853) 250000))⟩,
    ⟨145, true, ((mkRat (22313) 200000))⟩,
    ⟨678, true, ((mkRat (102209) 1000000))⟩,
    ⟨235, true, ((mkRat (102729) 1000000))⟩,
    ⟨567, true, ((mkRat (133567) 1000000))⟩,
    ⟨49, false, ((mkRat (355661) 1000000))⟩,
    ⟨379, true, ((mkRat (159281) 500000))⟩,
    ⟨679, true, ((mkRat (121791) 500000))⟩,
    ⟨15, true, ((mkRat (12013) 100000))⟩,
    ⟨25, true, ((mkRat (27237) 200000))⟩,
    ⟨35, true, ((mkRat (251939) 1000000))⟩,
    ⟨45, true, ((mkRat (43927) 250000))⟩,
    ⟨345, false, ((mkRat (122227) 250000))⟩,
    ⟨457, false, ((mkRat (298933) 500000))⟩,
    ⟨458, false, ((mkRat (106727) 200000))⟩,
    ⟨36, true, ((mkRat (43951) 200000))⟩,
    ⟨367, true, ((mkRat (85337) 500000))⟩,
    ⟨456, false, ((mkRat (75727) 250000))⟩,
    ⟨467, false, ((mkRat (550151) 1000000))⟩,
    ⟨468, false, ((mkRat (134501) 250000))⟩,
    ⟨19, true, ((mkRat (192577) 1000000))⟩,
    ⟨49, true, ((mkRat (13267) 62500))⟩,
    ⟨46, true, ((mkRat (103789) 250000))⟩,
    ⟨367, false, ((mkRat (384681) 1000000))⟩,
    ⟨89, false, ((mkRat (239199) 500000))⟩,
    ⟨259, true, ((mkRat (138243) 1000000))⟩,
    ⟨18, true, ((mkRat (214643) 500000))⟩,
    ⟨24, true, ((mkRat (452787) 1000000))⟩,
    ⟨29, true, ((mkRat (91857) 250000))⟩,
    ⟨37, true, ((mkRat (483429) 1000000))⟩,
    ⟨47, true, ((mkRat (708829) 1000000))⟩,
    ⟨347, true, ((mkRat (252281) 500000))⟩,
    ⟨357, true, ((mkRat (397241) 1000000))⟩,
    ⟨457, true, ((mkRat (3897) 10000))⟩,
    ⟨467, true, ((mkRat (214791) 500000))⟩,
    ⟨15, true, ((mkRat (120889) 1000000))⟩,
    ⟨28, true, ((mkRat (341987) 1000000))⟩,
    ⟨25, true, ((mkRat (137909) 1000000))⟩,
    ⟨35, true, ((mkRat (252587) 1000000))⟩,
    ⟨45, true, ((mkRat (88089) 500000))⟩,
    ⟨234, true, ((mkRat (164477) 1000000))⟩,
    ⟨36, true, ((mkRat (109939) 500000))⟩,
    ⟨124, true, ((mkRat (28543) 200000))⟩,
    ⟨134, true, ((mkRat (10421) 40000))⟩,
    ⟨49, true, ((mkRat (106423) 500000))⟩,
    ⟨479, false, ((mkRat (102183) 500000))⟩,
    ⟨489, false, ((mkRat (102969) 500000))⟩,
    ⟨367, true, ((mkRat (1729) 10000))⟩,
    ⟨456, true, ((mkRat (68073) 500000))⟩,
    ⟨78, true, ((mkRat (44213) 250000))⟩,
    ⟨135, true, ((mkRat (6247) 50000))⟩,
    ⟨57, true, ((mkRat (30951) 250000))⟩,
    ⟨68, true, ((mkRat (151413) 1000000))⟩,
    ⟨569, true, ((mkRat (47137) 500000))⟩,
    ⟨245, true, ((mkRat (70947) 500000))⟩,
    ⟨157, true, ((mkRat (205511) 1000000))⟩,
    ⟨158, true, ((mkRat (218259) 1000000))⟩,
    ⟨579, true, ((mkRat (37993) 200000))⟩,
    ⟨589, true, ((mkRat (43187) 250000))⟩,
    ⟨257, true, ((mkRat (119409) 500000))⟩,
    ⟨389, true, ((mkRat (328757) 1000000))⟩,
    ⟨13, true, ((mkRat (31151) 62500))⟩,
    ⟨17, true, ((mkRat (112551) 250000))⟩,
    ⟨18, true, ((mkRat (108037) 250000))⟩,
    ⟨29, true, ((mkRat (5768) 15625))⟩,
    ⟨46, false, ((mkRat (169323) 250000))⟩,
    ⟨38, true, ((mkRat (304583) 500000))⟩,
    ⟨37, true, ((mkRat (242889) 500000))⟩,
    ⟨47, true, ((mkRat (709403) 1000000))⟩,
    ⟨69, true, ((mkRat (140137) 500000))⟩,
    ⟨79, true, ((mkRat (406769) 1000000))⟩,
    ⟨89, true, ((mkRat (89687) 250000))⟩,
    ⟨345, true, ((mkRat (161073) 500000))⟩,
    ⟨348, true, ((mkRat (514757) 1000000))⟩,
    ⟨359, true, ((mkRat (140137) 500000))⟩,
    ⟨458, true, ((mkRat (374839) 1000000))⟩,
    ⟨459, true, ((mkRat (109213) 1000000))⟩,
    ⟨16, false, ((mkRat (137277) 200000))⟩,
    ⟨145, true, ((mkRat (55859) 500000))⟩,
    ⟨678, true, ((mkRat (102369) 1000000))⟩,
    ⟨235, true, ((mkRat (51407) 500000))⟩,
    ⟨567, true, ((mkRat (26777) 200000))⟩,
    ⟨49, false, ((mkRat (354229) 1000000))⟩,
    ⟨379, true, ((mkRat (40189) 125000))⟩,
    ⟨679, true, ((mkRat (24529) 100000))⟩,
    ⟨15, true, ((mkRat (24289) 200000))⟩,
    ⟨25, true, ((mkRat (34561) 250000))⟩,
    ⟨35, true, ((mkRat (253333) 1000000))⟩,
    ⟨45, true, ((mkRat (176289) 1000000))⟩,
    ⟨345, false, ((mkRat (487047) 1000000))⟩,
    ⟨457, false, ((mkRat (298299) 500000))⟩,
    ⟨458, false, ((mkRat (532649) 1000000))⟩,
    ⟨36, true, ((mkRat (11043) 50000))⟩,
    ⟨456, false, ((mkRat (301047) 1000000))⟩,
    ⟨467, false, ((mkRat (549319) 1000000))⟩,
    ⟨468, false, ((mkRat (26859) 50000))⟩,
    ⟨19, true, ((mkRat (38737) 200000))⟩,
    ⟨49, true, ((mkRat (212921) 1000000))⟩,
    ⟨46, true, ((mkRat (52081) 125000))⟩,
    ⟨367, false, ((mkRat (384363) 1000000))⟩,
    ⟨89, false, ((mkRat (477497) 1000000))⟩,
    ⟨259, true, ((mkRat (139519) 1000000))⟩,
    ⟨18, true, ((mkRat (6761) 15625))⟩,
    ⟨24, true, ((mkRat (456427) 1000000))⟩,
    ⟨29, true, ((mkRat (370763) 1000000))⟩,
    ⟨37, true, ((mkRat (12169) 25000))⟩,
    ⟨47, true, ((mkRat (71269) 100000))⟩,
    ⟨347, true, ((mkRat (63439) 125000))⟩,
    ⟨357, true, ((mkRat (79957) 200000))⟩,
    ⟨457, true, ((mkRat (196089) 500000))⟩,
    ⟨467, true, ((mkRat (43129) 100000))⟩,
    ⟨15, true, ((mkRat (121999) 1000000))⟩,
    ⟨28, true, ((mkRat (172991) 500000))⟩,
    ⟨25, true, ((mkRat (139597) 1000000))⟩,
    ⟨35, true, ((mkRat (253811) 1000000))⟩,
    ⟨45, true, ((mkRat (176637) 1000000))⟩,
    ⟨234, true, ((mkRat (82411) 500000))⟩,
    ⟨36, true, ((mkRat (27619) 125000))⟩,
    ⟨124, true, ((mkRat (144247) 1000000))⟩,
    ⟨134, true, ((mkRat (130789) 500000))⟩,
    ⟨49, true, ((mkRat (42671) 200000))⟩,
    ⟨479, false, ((mkRat (50713) 250000))⟩,
    ⟨489, false, ((mkRat (102411) 500000))⟩,
    ⟨367, true, ((mkRat (87297) 500000))⟩,
    ⟨456, true, ((mkRat (136749) 1000000))⟩,
    ⟨78, true, ((mkRat (8891) 50000))⟩,
    ⟨135, true, ((mkRat (125011) 1000000))⟩,
    ⟨57, true, ((mkRat (124429) 1000000))⟩,
    ⟨68, true, ((mkRat (7607) 50000))⟩,
    ⟨569, true, ((mkRat (237) 2500))⟩,
    ⟨245, true, ((mkRat (71339) 500000))⟩,
    ⟨157, true, ((mkRat (51857) 250000))⟩,
    ⟨158, true, ((mkRat (54943) 250000))⟩,
    ⟨579, true, ((mkRat (191693) 1000000))⟩,
    ⟨589, true, ((mkRat (173799) 1000000))⟩,
    ⟨257, true, ((mkRat (241831) 1000000))⟩,
    ⟨389, true, ((mkRat (330979) 1000000))⟩,
    ⟨13, true, ((mkRat (500821) 1000000))⟩,
    ⟨17, true, ((mkRat (14183) 31250))⟩,
    ⟨18, true, ((mkRat (434771) 1000000))⟩,
    ⟨29, true, ((mkRat (93029) 250000))⟩,
    ⟨46, false, ((mkRat (338109) 500000))⟩,
    ⟨38, true, ((mkRat (61211) 100000))⟩,
    ⟨37, true, ((mkRat (244273) 500000))⟩,
    ⟨47, true, ((mkRat (178281) 250000))⟩,
    ⟨69, true, ((mkRat (351) 1250))⟩,
    ⟨79, true, ((mkRat (204561) 500000))⟩,
    ⟨89, true, ((mkRat (359799) 1000000))⟩,
    ⟨345, true, ((mkRat (322749) 1000000))⟩,
    ⟨348, true, ((mkRat (516979) 1000000))⟩,
    ⟨359, true, ((mkRat (351) 1250))⟩,
    ⟨458, true, ((mkRat (94003) 250000))⟩,
    ⟨459, true, ((mkRat (109307) 1000000))⟩,
    ⟨145, true, ((mkRat (27959) 250000))⟩,
    ⟨678, true, ((mkRat (102477) 1000000))⟩,
    ⟨235, true, ((mkRat (102877) 1000000))⟩,
    ⟨567, true, ((mkRat (134111) 1000000))⟩,
    ⟨49, false, ((mkRat (176589) 500000))⟩,
    ⟨379, true, ((mkRat (64737) 200000))⟩,
    ⟨679, true, ((mkRat (123263) 500000))⟩,
    ⟨15, true, ((mkRat (122401) 1000000))⟩,
    ⟨25, true, ((mkRat (6993) 50000))⟩,
    ⟨35, true, ((mkRat (50877) 200000))⟩,
    ⟨45, true, ((mkRat (176721) 1000000))⟩,
    ⟨345, false, ((mkRat (97133) 200000))⟩,
    ⟨457, false, ((mkRat (297827) 500000))⟩,
    ⟨458, false, ((mkRat (132979) 250000))⟩,
    ⟨36, true, ((mkRat (22169) 100000))⟩,
    ⟨456, false, ((mkRat (59933) 200000))⟩,
    ⟨467, false, ((mkRat (548697) 1000000))⟩,
    ⟨468, false, ((mkRat (536563) 1000000))⟩,
    ⟨19, true, ((mkRat (48621) 250000))⟩,
    ⟨49, true, ((mkRat (213413) 1000000))⟩,
    ⟨46, true, ((mkRat (83551) 200000))⟩,
    ⟨89, false, ((mkRat (476837) 1000000))⟩,
    ⟨259, true, ((mkRat (28109) 200000))⟩,
    ⟨18, true, ((mkRat (435173) 1000000))⟩,
    ⟨24, true, ((mkRat (459259) 1000000))⟩,
    ⟨29, true, ((mkRat (74681) 200000))⟩,
    ⟨37, true, ((mkRat (122321) 250000))⟩,
    ⟨47, true, ((mkRat (143107) 200000))⟩,
    ⟨347, true, ((mkRat (101937) 200000))⟩,
    ⟨467, true, ((mkRat (216263) 500000))⟩,
    ⟨15, true, ((mkRat (24561) 200000))⟩,
    ⟨28, true, ((mkRat (34909) 100000))⟩,
    ⟨25, true, ((mkRat (140911) 1000000))⟩,
    ⟨35, true, ((mkRat (254737) 1000000))⟩,
    ⟨45, true, ((mkRat (176977) 1000000))⟩,
    ⟨36, true, ((mkRat (110879) 500000))⟩,
    ⟨124, true, ((mkRat (72711) 500000))⟩,
    ⟨49, true, ((mkRat (213731) 1000000))⟩,
    ⟨367, true, ((mkRat (175853) 1000000))⟩,
    ⟨78, true, ((mkRat (89277) 500000))⟩,
    ⟨135, true, ((mkRat (15633) 125000))⟩,
    ⟨57, true, ((mkRat (124887) 1000000))⟩,
    ⟨569, true, ((mkRat (9519) 100000))⟩,
    ⟨245, true, ((mkRat (143287) 1000000))⟩,
    ⟨589, true, ((mkRat (21821) 125000))⟩,
    ⟨389, true, ((mkRat (332627) 1000000))⟩,
    ⟨689, true, ((mkRat (21593) 100000))⟩,
    ⟨13, true, ((mkRat (251303) 500000))⟩,
    ⟨24, true, ((mkRat (18447) 40000))⟩,
    ⟨47, true, ((mkRat (715853) 1000000))⟩,
    ⟨69, true, ((mkRat (28119) 100000))⟩,
    ⟨89, true, ((mkRat (45071) 125000))⟩,
    ⟨348, true, ((mkRat (518627) 1000000))⟩,
    ⟨357, true, ((mkRat (100741) 250000))⟩,
    ⟨458, true, ((mkRat (603) 1600))⟩,
    ⟨468, true, ((mkRat (40193) 100000))⟩,
    ⟨678, true, ((mkRat (102559) 1000000))⟩,
    ⟨45, false, ((mkRat (168051) 500000))⟩,
    ⟨567, true, ((mkRat (33569) 250000))⟩,
    ⟨45, true, ((mkRat (177039) 1000000))⟩,
    ⟨46, true, ((mkRat (209283) 500000))⟩]
theorem bittt_node_rmmppppmmmpStage1Records_eq : bittt_node_rmmppppmmmpStage1Records = bittt_node_rmmppppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmpStage1Area0_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area1_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area2_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area3_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area4_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area5_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area6_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area7_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area8_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area9_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area10_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area11_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area12_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area13_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area14_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area15_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area16_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area17_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area18_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area19_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area20_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area21_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area22_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area23_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area24_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area25_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area26_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area27_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area28_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area29_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area30_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area31_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area32_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area33_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area34_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area35_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area36_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area37_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area38_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area39_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area40_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area41_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area42_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area43_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area44_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area45_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area46_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area47_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area48_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area49_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area50_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area51_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area52_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area53_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area54_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area55_checked :
    bittt_node_rmmppppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records (660,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Area_checked :
    bittt_node_rmmppppmmmpStage1.area.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 1)] bittt_node_rmmppppmmmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage1Area0_checked, bittt_node_rmmppppmmmpStage1Area1_checked, bittt_node_rmmppppmmmpStage1Area2_checked, bittt_node_rmmppppmmmpStage1Area3_checked, bittt_node_rmmppppmmmpStage1Area4_checked, bittt_node_rmmppppmmmpStage1Area5_checked, bittt_node_rmmppppmmmpStage1Area6_checked, bittt_node_rmmppppmmmpStage1Area7_checked, bittt_node_rmmppppmmmpStage1Area8_checked, bittt_node_rmmppppmmmpStage1Area9_checked, bittt_node_rmmppppmmmpStage1Area10_checked, bittt_node_rmmppppmmmpStage1Area11_checked, bittt_node_rmmppppmmmpStage1Area12_checked, bittt_node_rmmppppmmmpStage1Area13_checked, bittt_node_rmmppppmmmpStage1Area14_checked, bittt_node_rmmppppmmmpStage1Area15_checked, bittt_node_rmmppppmmmpStage1Area16_checked, bittt_node_rmmppppmmmpStage1Area17_checked, bittt_node_rmmppppmmmpStage1Area18_checked, bittt_node_rmmppppmmmpStage1Area19_checked, bittt_node_rmmppppmmmpStage1Area20_checked, bittt_node_rmmppppmmmpStage1Area21_checked, bittt_node_rmmppppmmmpStage1Area22_checked, bittt_node_rmmppppmmmpStage1Area23_checked, bittt_node_rmmppppmmmpStage1Area24_checked, bittt_node_rmmppppmmmpStage1Area25_checked, bittt_node_rmmppppmmmpStage1Area26_checked, bittt_node_rmmppppmmmpStage1Area27_checked, bittt_node_rmmppppmmmpStage1Area28_checked, bittt_node_rmmppppmmmpStage1Area29_checked, bittt_node_rmmppppmmmpStage1Area30_checked, bittt_node_rmmppppmmmpStage1Area31_checked, bittt_node_rmmppppmmmpStage1Area32_checked, bittt_node_rmmppppmmmpStage1Area33_checked, bittt_node_rmmppppmmmpStage1Area34_checked, bittt_node_rmmppppmmmpStage1Area35_checked, bittt_node_rmmppppmmmpStage1Area36_checked, bittt_node_rmmppppmmmpStage1Area37_checked, bittt_node_rmmppppmmmpStage1Area38_checked, bittt_node_rmmppppmmmpStage1Area39_checked, bittt_node_rmmppppmmmpStage1Area40_checked, bittt_node_rmmppppmmmpStage1Area41_checked, bittt_node_rmmppppmmmpStage1Area42_checked, bittt_node_rmmppppmmmpStage1Area43_checked, bittt_node_rmmppppmmmpStage1Area44_checked, bittt_node_rmmppppmmmpStage1Area45_checked, bittt_node_rmmppppmmmpStage1Area46_checked, bittt_node_rmmppppmmmpStage1Area47_checked, bittt_node_rmmppppmmmpStage1Area48_checked, bittt_node_rmmppppmmmpStage1Area49_checked, bittt_node_rmmppppmmmpStage1Area50_checked, bittt_node_rmmppppmmmpStage1Area51_checked, bittt_node_rmmppppmmmpStage1Area52_checked, bittt_node_rmmppppmmmpStage1Area53_checked, bittt_node_rmmppppmmmpStage1Area54_checked, bittt_node_rmmppppmmmpStage1Area55_checked]

theorem bittt_node_rmmppppmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmpStage1.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Factors_checked : bittt_node_rmmppppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpStage1Factors0_checked, bittt_node_rmmppppmmmpStage1Factors1_checked, bittt_node_rmmppppmmmpStage1Factors2_checked, bittt_node_rmmppppmmmpStage1Factors3_checked]

def bittt_node_rmmppppmmmpStage1CutData1 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmpStage1CutBox1 : Box := [((mkRat (251303) 500000), (mkRat (28983) 31250)), ((mkRat (18447) 40000), (mkRat (28983) 31250)), ((mkRat (50137) 500000), (mkRat (382943) 1000000)), ((mkRat (24787) 250000), (mkRat (123357) 500000)), ((mkRat (21829) 100000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (53597) 62500), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (192309) 250000), (mkRat (881213) 1000000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1CutData1 = some bittt_node_rmmppppmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData2 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmpStage1CutBox2 : Box := [((mkRat (251303) 500000), (mkRat (28983) 31250)), ((mkRat (18447) 40000), (mkRat (922813) 1000000)), ((mkRat (50137) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (123357) 500000)), ((mkRat (21829) 100000), (mkRat (522199) 1000000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (433807) 500000), 1), ((mkRat (598263) 1000000), (mkRat (176217) 200000)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (758829) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox1 bittt_node_rmmppppmmmpStage1CutData2 = some bittt_node_rmmppppmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData3 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmpStage1CutBox3 : Box := [((mkRat (506711) 1000000), (mkRat (28983) 31250)), ((mkRat (18447) 40000), (mkRat (922813) 1000000)), ((mkRat (50137) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (123357) 500000)), ((mkRat (21829) 100000), (mkRat (48377) 100000)), ((mkRat (286071) 1000000), (mkRat (555211) 1000000)), ((mkRat (52571) 125000), (mkRat (415657) 500000)), ((mkRat (253537) 1000000), (mkRat (556317) 1000000)), ((mkRat (433807) 500000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (795807) 1000000), 1), ((mkRat (335397) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox2 bittt_node_rmmppppmmmpStage1CutData3 = some bittt_node_rmmppppmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData4 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmpStage1CutBox4 : Box := [((mkRat (506711) 1000000), (mkRat (28983) 31250)), ((mkRat (18447) 40000), (mkRat (922813) 1000000)), ((mkRat (50137) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (123357) 500000)), ((mkRat (21829) 100000), (mkRat (48377) 100000)), ((mkRat (286071) 1000000), (mkRat (517211) 1000000)), ((mkRat (52571) 125000), (mkRat (387359) 500000)), ((mkRat (253537) 1000000), (mkRat (97023) 200000)), ((mkRat (433807) 500000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (35191) 62500)), ((mkRat (727253) 1000000), (mkRat (865579) 1000000))]
theorem bittt_node_rmmppppmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox3 bittt_node_rmmppppmmmpStage1CutData4 = some bittt_node_rmmppppmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData5 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmpStage1CutBox5 : Box := [((mkRat (506711) 1000000), (mkRat (918729) 1000000)), ((mkRat (18447) 40000), (mkRat (922813) 1000000)), ((mkRat (50137) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (123357) 500000)), ((mkRat (21829) 100000), (mkRat (231853) 500000)), ((mkRat (286071) 1000000), (mkRat (517211) 1000000)), ((mkRat (52571) 125000), (mkRat (387359) 500000)), ((mkRat (272789) 1000000), (mkRat (97023) 200000)), ((mkRat (433807) 500000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (547303) 1000000)), ((mkRat (727253) 1000000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox4 bittt_node_rmmppppmmmpStage1CutData5 = some bittt_node_rmmppppmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData6 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmpStage1CutBox6 : Box := [((mkRat (506711) 1000000), (mkRat (918729) 1000000)), ((mkRat (18447) 40000), (mkRat (922813) 1000000)), ((mkRat (50137) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (123357) 500000)), ((mkRat (227911) 1000000), (mkRat (221769) 500000)), ((mkRat (77041) 250000), (mkRat (517211) 1000000)), ((mkRat (445919) 1000000), (mkRat (387359) 500000)), ((mkRat (272789) 1000000), (mkRat (97023) 200000)), ((mkRat (433807) 500000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (547303) 1000000)), ((mkRat (363949) 500000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox5 bittt_node_rmmppppmmmpStage1CutData6 = some bittt_node_rmmppppmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData7 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmpStage1CutBox7 : Box := [((mkRat (506711) 1000000), (mkRat (918729) 1000000)), ((mkRat (18447) 40000), (mkRat (918729) 1000000)), ((mkRat (50613) 500000), (mkRat (78649) 250000)), ((mkRat (50137) 500000), (mkRat (228607) 1000000)), ((mkRat (227911) 1000000), (mkRat (221769) 500000)), ((mkRat (77041) 250000), (mkRat (517211) 1000000)), ((mkRat (445919) 1000000), (mkRat (387359) 500000)), ((mkRat (272789) 1000000), (mkRat (236751) 500000)), ((mkRat (433807) 500000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (192309) 250000), (mkRat (440447) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (122789) 250000)), ((mkRat (363949) 500000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox6 bittt_node_rmmppppmmmpStage1CutData7 = some bittt_node_rmmppppmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData8 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmpStage1CutBox8 : Box := [((mkRat (506711) 1000000), (mkRat (918729) 1000000)), ((mkRat (18447) 40000), (mkRat (227329) 250000)), ((mkRat (50613) 500000), (mkRat (78649) 250000)), ((mkRat (50613) 500000), (mkRat (228607) 1000000)), ((mkRat (227911) 1000000), (mkRat (221769) 500000)), ((mkRat (77041) 250000), (mkRat (517211) 1000000)), ((mkRat (445919) 1000000), (mkRat (387359) 500000)), ((mkRat (272789) 1000000), (mkRat (236751) 500000)), ((mkRat (886003) 1000000), 1), ((mkRat (666763) 1000000), (mkRat (27527) 31250)), ((mkRat (775977) 1000000), (mkRat (440357) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (122789) 250000)), ((mkRat (363949) 500000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox7 bittt_node_rmmppppmmmpStage1CutData8 = some bittt_node_rmmppppmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData9 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmpStage1CutBox9 : Box := [((mkRat (273859) 500000), (mkRat (918729) 1000000)), ((mkRat (24763) 50000), (mkRat (227329) 250000)), ((mkRat (50613) 500000), (mkRat (12551) 40000)), ((mkRat (50613) 500000), (mkRat (228607) 1000000)), ((mkRat (227911) 1000000), (mkRat (221769) 500000)), ((mkRat (77041) 250000), (mkRat (517211) 1000000)), ((mkRat (445919) 1000000), (mkRat (387359) 500000)), ((mkRat (272789) 1000000), (mkRat (236751) 500000)), ((mkRat (886003) 1000000), 1), ((mkRat (133663) 200000), (mkRat (880691) 1000000)), ((mkRat (775977) 1000000), (mkRat (440357) 500000)), ((mkRat (12774) 15625), 1), ((mkRat (338059) 1000000), (mkRat (122789) 250000)), ((mkRat (363949) 500000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox8 bittt_node_rmmppppmmmpStage1CutData9 = some bittt_node_rmmppppmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData10 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmpStage1CutBox10 : Box := [((mkRat (273859) 500000), (mkRat (441353) 500000)), ((mkRat (24763) 50000), (mkRat (227329) 250000)), ((mkRat (50613) 500000), (mkRat (12551) 40000)), ((mkRat (50613) 500000), (mkRat (228607) 1000000)), ((mkRat (227911) 1000000), (mkRat (221769) 500000)), ((mkRat (77041) 250000), (mkRat (51651) 100000)), ((mkRat (445919) 1000000), (mkRat (774393) 1000000)), ((mkRat (272789) 1000000), (mkRat (236751) 500000)), ((mkRat (886003) 1000000), 1), ((mkRat (133663) 200000), (mkRat (880691) 1000000)), ((mkRat (775977) 1000000), (mkRat (440357) 500000)), ((mkRat (204887) 250000), 1), ((mkRat (6791) 20000), (mkRat (122789) 250000)), ((mkRat (363949) 500000), (mkRat (17303) 20000))]
theorem bittt_node_rmmppppmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox9 bittt_node_rmmppppmmmpStage1CutData10 = some bittt_node_rmmppppmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData11 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmpStage1CutBox11 : Box := [((mkRat (273859) 500000), (mkRat (441353) 500000)), ((mkRat (24763) 50000), (mkRat (227329) 250000)), ((mkRat (50613) 500000), (mkRat (12551) 40000)), ((mkRat (50613) 500000), (mkRat (228607) 1000000)), ((mkRat (116123) 500000), (mkRat (220791) 500000)), ((mkRat (158839) 500000), (mkRat (51651) 100000)), ((mkRat (445919) 1000000), (mkRat (774393) 1000000)), ((mkRat (141073) 500000), (mkRat (236751) 500000)), ((mkRat (886003) 1000000), 1), ((mkRat (133663) 200000), (mkRat (880691) 1000000)), ((mkRat (775977) 1000000), (mkRat (440357) 500000)), ((mkRat (204887) 250000), 1), ((mkRat (6791) 20000), (mkRat (122789) 250000)), ((mkRat (363949) 500000), (mkRat (86489) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox10 bittt_node_rmmppppmmmpStage1CutData11 = some bittt_node_rmmppppmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData12 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmpStage1CutBox12 : Box := [((mkRat (273859) 500000), (mkRat (441353) 500000)), ((mkRat (24763) 50000), (mkRat (441353) 500000)), ((mkRat (50613) 500000), (mkRat (12551) 40000)), ((mkRat (50613) 500000), (mkRat (228607) 1000000)), ((mkRat (116123) 500000), (mkRat (220791) 500000)), ((mkRat (158839) 500000), (mkRat (51651) 100000)), ((mkRat (223563) 500000), (mkRat (774393) 1000000)), ((mkRat (141073) 500000), (mkRat (118211) 250000)), ((mkRat (886003) 1000000), 1), ((mkRat (133663) 200000), (mkRat (880691) 1000000)), ((mkRat (775977) 1000000), (mkRat (440357) 500000)), ((mkRat (204887) 250000), 1), ((mkRat (6791) 20000), (mkRat (489481) 1000000)), ((mkRat (728371) 1000000), (mkRat (86489) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox11 bittt_node_rmmppppmmmpStage1CutData12 = some bittt_node_rmmppppmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData13 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmpStage1CutBox13 : Box := [((mkRat (273859) 500000), (mkRat (441353) 500000)), ((mkRat (24763) 50000), (mkRat (441353) 500000)), ((mkRat (105357) 1000000), (mkRat (12551) 40000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (116123) 500000), (mkRat (220791) 500000)), ((mkRat (158839) 500000), (mkRat (51651) 100000)), ((mkRat (223563) 500000), (mkRat (774393) 1000000)), ((mkRat (141073) 500000), (mkRat (118211) 250000)), ((mkRat (888081) 1000000), 1), ((mkRat (133663) 200000), (mkRat (880691) 1000000)), ((mkRat (776959) 1000000), (mkRat (440357) 500000)), ((mkRat (204887) 250000), 1), ((mkRat (6791) 20000), (mkRat (489481) 1000000)), ((mkRat (728371) 1000000), (mkRat (86489) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox12 bittt_node_rmmppppmmmpStage1CutData13 = some bittt_node_rmmppppmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData14 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmpStage1CutBox14 : Box := [((mkRat (1794) 3125), (mkRat (441353) 500000)), ((mkRat (24763) 50000), (mkRat (441353) 500000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (116123) 500000), (mkRat (220791) 500000)), ((mkRat (158839) 500000), (mkRat (51651) 100000)), ((mkRat (223563) 500000), (mkRat (774393) 1000000)), ((mkRat (141073) 500000), (mkRat (118211) 250000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (204887) 250000), 1), ((mkRat (6791) 20000), (mkRat (489481) 1000000)), ((mkRat (728371) 1000000), (mkRat (86489) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox13 bittt_node_rmmppppmmmpStage1CutData14 = some bittt_node_rmmppppmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData15 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmpStage1CutBox15 : Box := [((mkRat (1794) 3125), (mkRat (441353) 500000)), ((mkRat (65927) 125000), (mkRat (441353) 500000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (116123) 500000), (mkRat (220791) 500000)), ((mkRat (158839) 500000), (mkRat (513519) 1000000)), ((mkRat (223563) 500000), (mkRat (30919) 40000)), ((mkRat (141073) 500000), (mkRat (118211) 250000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (489481) 1000000)), ((mkRat (728371) 1000000), (mkRat (86489) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox14 bittt_node_rmmppppmmmpStage1CutData15 = some bittt_node_rmmppppmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData16 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmpStage1CutBox16 : Box := [((mkRat (1794) 3125), (mkRat (881081) 1000000)), ((mkRat (65927) 125000), (mkRat (441353) 500000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (116123) 500000), (mkRat (86953) 200000)), ((mkRat (16177) 50000), (mkRat (513519) 1000000)), ((mkRat (223563) 500000), (mkRat (30919) 40000)), ((mkRat (36159) 125000), (mkRat (118211) 250000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (489481) 1000000)), ((mkRat (728371) 1000000), (mkRat (86397) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox15 bittt_node_rmmppppmmmpStage1CutData16 = some bittt_node_rmmppppmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData17 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmpStage1CutBox17 : Box := [((mkRat (1794) 3125), (mkRat (881081) 1000000)), ((mkRat (65927) 125000), (mkRat (441353) 500000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (11831) 50000), (mkRat (86953) 200000)), ((mkRat (16177) 50000), (mkRat (513519) 1000000)), ((mkRat (224521) 500000), (mkRat (30919) 40000)), ((mkRat (36159) 125000), (mkRat (118211) 250000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (484243) 1000000)), ((mkRat (183201) 250000), (mkRat (86397) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox16 bittt_node_rmmppppmmmpStage1CutData17 = some bittt_node_rmmppppmmmpStage1CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmpStage1CutData18 : List Cut := (bittt_node_rmmppppmmmpStage1.coordinate.updates.drop 85).take 2
def bittt_node_rmmppppmmmpStage1CutBox18 : Box := [((mkRat (1794) 3125), (mkRat (881081) 1000000)), ((mkRat (65927) 125000), (mkRat (881081) 1000000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (11831) 50000), (mkRat (86953) 200000)), ((mkRat (16177) 50000), (mkRat (513519) 1000000)), ((mkRat (224521) 500000), (mkRat (30919) 40000)), ((mkRat (36159) 125000), (mkRat (470421) 1000000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (484243) 1000000)), ((mkRat (183201) 250000), (mkRat (86397) 100000))]
theorem bittt_node_rmmppppmmmpStage1Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1CutBox17 bittt_node_rmmppppmmmpStage1CutData18 = some bittt_node_rmmppppmmmpStage1CutBox18 := by
  decide +kernel

theorem bittt_node_rmmppppmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1.coordinate.updates = some bittt_node_rmmppppmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmpStage1CutData1 ++ (bittt_node_rmmppppmmmpStage1CutData2 ++ (bittt_node_rmmppppmmmpStage1CutData3 ++ (bittt_node_rmmppppmmmpStage1CutData4 ++ (bittt_node_rmmppppmmmpStage1CutData5 ++ (bittt_node_rmmppppmmmpStage1CutData6 ++ (bittt_node_rmmppppmmmpStage1CutData7 ++ (bittt_node_rmmppppmmmpStage1CutData8 ++ (bittt_node_rmmppppmmmpStage1CutData9 ++ (bittt_node_rmmppppmmmpStage1CutData10 ++ (bittt_node_rmmppppmmmpStage1CutData11 ++ (bittt_node_rmmppppmmmpStage1CutData12 ++ (bittt_node_rmmppppmmmpStage1CutData13 ++ (bittt_node_rmmppppmmmpStage1CutData14 ++ (bittt_node_rmmppppmmmpStage1CutData15 ++ (bittt_node_rmmppppmmmpStage1CutData16 ++ (bittt_node_rmmppppmmmpStage1CutData17 ++ (bittt_node_rmmppppmmmpStage1CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmpStage1CutBox18 = bittt_node_rmmppppmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1Input updates = some bittt_node_rmmppppmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmpStage1Cut17_checked (bittt_node_rmmppppmmmpStage1Cut18_checked)))))))))))))))))))

theorem bittt_node_rmmppppmmmpStage1Coordinate_checked :
    bittt_node_rmmppppmmmpStage1.coordinate.check .bittt bittt_node_rmmppppmmmpStage1Input bittt_node_rmmppppmmmpStage1Facts6 bittt_node_rmmppppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmpStage1Factors_checked bittt_node_rmmppppmmmpStage1Cuts_checked

theorem bittt_node_rmmppppmmmpStage1_checked : bittt_node_rmmppppmmmpStage1.check .bittt bittt_node_rmmppppmmmpStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmpStage1Signs_checked bittt_node_rmmppppmmmpStage1Area_checked (bittt_node_rmmppppmmmpStage1Records_eq ▸ bittt_node_rmmppppmmmpStage1Coordinate_checked)

def bittt_node_rmmppppmmmpEndInput : Box := [((mkRat (1794) 3125), (mkRat (881081) 1000000)), ((mkRat (65927) 125000), (mkRat (881081) 1000000)), ((mkRat (105357) 1000000), (mkRat (38873) 125000)), ((mkRat (105357) 1000000), (mkRat (113913) 500000)), ((mkRat (11831) 50000), (mkRat (86953) 200000)), ((mkRat (16177) 50000), (mkRat (513519) 1000000)), ((mkRat (224521) 500000), (mkRat (30919) 40000)), ((mkRat (36159) 125000), (mkRat (470421) 1000000)), ((mkRat (888081) 1000000), 1), ((mkRat (84383) 125000), (mkRat (879953) 1000000)), ((mkRat (776959) 1000000), (mkRat (220013) 250000)), ((mkRat (412779) 500000), 1), ((mkRat (344419) 1000000), (mkRat (484243) 1000000)), ((mkRat (183201) 250000), (mkRat (86397) 100000))]

def bittt_node_rmmppppmmmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmmppppmmmpEndSignData1 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmpEndFacts1 : List SFact := bittt_node_rmmppppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts0
theorem bittt_node_rmmppppmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts0 bittt_node_rmmppppmmmpEndSignData1 = some bittt_node_rmmppppmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmpEndSignData2 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmpEndFacts2 : List SFact := bittt_node_rmmppppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts1
theorem bittt_node_rmmppppmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts1 bittt_node_rmmppppmmmpEndSignData2 = some bittt_node_rmmppppmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmpEndSignData3 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmpEndFacts3 : List SFact := bittt_node_rmmppppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts2
theorem bittt_node_rmmppppmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts2 bittt_node_rmmppppmmmpEndSignData3 = some bittt_node_rmmppppmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmpEndSignData4 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmpEndFacts4 : List SFact := bittt_node_rmmppppmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts3
theorem bittt_node_rmmppppmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts3 bittt_node_rmmppppmmmpEndSignData4 = some bittt_node_rmmppppmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmpEndSignData5 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 32).take 8
def bittt_node_rmmppppmmmpEndFacts5 : List SFact := bittt_node_rmmppppmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts4
theorem bittt_node_rmmppppmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts4 bittt_node_rmmppppmmmpEndSignData5 = some bittt_node_rmmppppmmmpEndFacts5 := by
  decide +kernel

def bittt_node_rmmppppmmmpEndSignData6 : List SignStep := (bittt_node_rmmppppmmmpEnd.signs.drop 40).take 1
def bittt_node_rmmppppmmmpEndFacts6 : List SFact := bittt_node_rmmppppmmmpEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmpEndFacts5
theorem bittt_node_rmmppppmmmpEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts5 bittt_node_rmmppppmmmpEndSignData6 = some bittt_node_rmmppppmmmpEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts0 bittt_node_rmmppppmmmpEnd.signs = some bittt_node_rmmppppmmmpEndFacts6 := by
  let chunks := bittt_node_rmmppppmmmpEndSignData1 ++ (bittt_node_rmmppppmmmpEndSignData2 ++ (bittt_node_rmmppppmmmpEndSignData3 ++ (bittt_node_rmmppppmmmpEndSignData4 ++ (bittt_node_rmmppppmmmpEndSignData5 ++ (bittt_node_rmmppppmmmpEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts0 steps = some bittt_node_rmmppppmmmpEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmpEndSigns4_checked (replaySigns_compose bittt_node_rmmppppmmmpEndSigns5_checked (bittt_node_rmmppppmmmpEndSigns6_checked))))))

theorem bittt_node_rmmppppmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmmpEnd.area.seeds (64,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndSeeds_checked : bittt_node_rmmppppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpEndSeeds0_checked, bittt_node_rmmppppmmmpEndSeeds1_checked, bittt_node_rmmppppmmmpEndSeeds2_checked, bittt_node_rmmppppmmmpEndSeeds3_checked, bittt_node_rmmppppmmmpEndSeeds4_checked, bittt_node_rmmppppmmmpEndSeeds5_checked, bittt_node_rmmppppmmmpEndSeeds6_checked, bittt_node_rmmppppmmmpEndSeeds7_checked, bittt_node_rmmppppmmmpEndSeeds8_checked]

def bittt_node_rmmppppmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (1794) 3125))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (10612407) 78125000))⟩,
    ⟨17, true, ((mkRat (796608657) 1562500000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (1066501079) 6250000000))⟩,
    ⟨34, true, ((mkRat (58071859951) 62500000000))⟩,
    ⟨37, true, ((mkRat (4551) 12500))⟩,
    ⟨38, true, ((mkRat (17246122151) 31250000000))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (7379208539) 50000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (161097070437) 1000000000000))⟩,
    ⟨124, true, ((mkRat (155547834221) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (8798283091) 15625000000))⟩,
    ⟨128, true, ((mkRat (36166883973) 62500000000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (37548797407) 200000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (62943584213) 500000000000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (776303728561) 1000000000000))⟩,
    ⟨13, false, ((mkRat (881081) 1000000))⟩,
    ⟨14, false, ((mkRat (100366579953) 500000000000))⟩,
    ⟨23, false, ((mkRat (34250261713) 125000000000))⟩,
    ⟨24, false, ((mkRat (881081) 1000000))⟩,
    ⟨34, false, ((mkRat (988899902551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (786387450083) 1000000000000))⟩,
    ⟨39, false, ((mkRat (827683047417) 1000000000000))⟩,
    ⟨47, false, ((mkRat (116109660269) 125000000000))⟩,
    ⟨48, false, ((mkRat (396536842897) 500000000000))⟩,
    ⟨49, false, ((mkRat (101759242243) 250000000000))⟩,
    ⟨89, false, ((mkRat (238000332819) 500000000000))⟩,
    ⟨148, false, ((mkRat (174168390097) 500000000000))⟩,
    ⟨345, false, ((mkRat (64535702167) 125000000000))⟩,
    ⟨347, false, ((mkRat (173246722307) 250000000000))⟩,
    ⟨348, false, ((mkRat (138615091777) 200000000000))⟩,
    ⟨357, false, ((mkRat (7391388681) 12500000000))⟩,
    ⟨378, false, ((mkRat (43191666609) 250000000000))⟩,
    ⟨479, false, ((mkRat (105173177557) 500000000000))⟩,
    ⟨12, true, ((mkRat (199739) 500000))⟩,
    ⟨347, true, ((mkRat (311887) 1000000))⟩,
    ⟨35, true, ((mkRat (30427) 125000))⟩,
    ⟨45, true, ((mkRat (82213) 500000))⟩,
    ⟨36, true, ((mkRat (211217) 1000000))⟩,
    ⟨367, true, ((mkRat (53219) 500000))⟩,
    ⟨347, true, ((mkRat (185429) 500000))⟩,
    ⟨49, true, ((mkRat (217829) 1000000))⟩,
    ⟨78, true, ((mkRat (167177) 1000000))⟩,
    ⟨379, true, ((mkRat (222311) 1000000))⟩,
    ⟨135, true, ((mkRat (137953) 1000000))⟩,
    ⟨57, true, ((mkRat (104489) 1000000))⟩,
    ⟨456, true, ((mkRat (63713) 500000))⟩,
    ⟨129, true, ((mkRat (36443) 200000))⟩,
    ⟨579, true, ((mkRat (62703) 500000))⟩,
    ⟨589, true, ((mkRat (3893) 31250))⟩,
    ⟨679, true, ((mkRat (673) 5000))⟩,
    ⟨389, true, ((mkRat (240871) 1000000))⟩,
    ⟨46, false, ((mkRat (684683) 1000000))⟩,
    ⟨37, true, ((mkRat (82131) 200000))⟩,
    ⟨79, true, ((mkRat (64579) 200000))⟩,
    ⟨89, true, ((mkRat (19411) 62500))⟩,
    ⟨345, true, ((mkRat (156713) 500000))⟩,
    ⟨347, true, ((mkRat (408311) 1000000))⟩,
    ⟨348, true, ((mkRat (426871) 1000000))⟩,
    ⟨357, true, ((mkRat (146219) 500000))⟩,
    ⟨467, true, ((mkRat (1603) 5000))⟩,
    ⟨68, true, ((mkRat (149181) 1000000))⟩,
    ⟨459, true, ((mkRat (3517) 31250))⟩,
    ⟨45, true, ((mkRat (168463) 1000000))⟩,
    ⟨458, true, ((mkRat (166551) 500000))⟩,
    ⟨579, true, ((mkRat (66911) 500000))⟩,
    ⟨589, true, ((mkRat (26351) 200000))⟩,
    ⟨678, true, ((mkRat (50667) 500000))⟩,
    ⟨235, true, ((mkRat (105869) 1000000))⟩,
    ⟨57, true, ((mkRat (116893) 1000000))⟩,
    ⟨567, true, ((mkRat (121459) 1000000))⟩,
    ⟨379, true, ((mkRat (253729) 1000000))⟩,
    ⟨679, true, ((mkRat (184419) 1000000))⟩,
    ⟨45, true, ((mkRat (178151) 1000000))⟩,
    ⟨345, false, ((mkRat (500911) 1000000))⟩,
    ⟨457, false, ((mkRat (588841) 1000000))⟩,
    ⟨36, true, ((mkRat (2177) 10000))⟩,
    ⟨367, true, ((mkRat (65051) 500000))⟩,
    ⟨467, false, ((mkRat (54499) 100000))⟩,
    ⟨19, true, ((mkRat (427) 2000))⟩,
    ⟨389, false, ((mkRat (494571) 1000000))⟩,
    ⟨89, false, ((mkRat (468421) 1000000))⟩,
    ⟨37, true, ((mkRat (220401) 500000))⟩,
    ⟨79, true, ((mkRat (68743) 200000))⟩,
    ⟨89, true, ((mkRat (63551) 200000))⟩,
    ⟨347, true, ((mkRat (439729) 1000000))⟩,
    ⟨357, true, ((mkRat (344561) 1000000))⟩,
    ⟨467, true, ((mkRat (370419) 1000000))⟩,
    ⟨35, true, ((mkRat (49471) 200000))⟩,
    ⟨57, true, ((mkRat (23787) 200000))⟩,
    ⟨45, true, ((mkRat (181033) 1000000))⟩,
    ⟨36, true, ((mkRat (218431) 1000000))⟩,
    ⟨367, true, ((mkRat (36403) 250000))⟩,
    ⟨135, true, ((mkRat (35587) 250000))⟩,
    ⟨456, true, ((mkRat (66603) 500000))⟩,
    ⟨379, true, ((mkRat (130251) 500000))⟩,
    ⟨579, true, ((mkRat (161477) 1000000))⟩,
    ⟨589, true, ((mkRat (149601) 1000000))⟩,
    ⟨679, true, ((mkRat (187151) 1000000))⟩,
    ⟨389, true, ((mkRat (57517) 200000))⟩,
    ⟨46, false, ((mkRat (677469) 1000000))⟩,
    ⟨38, true, ((mkRat (562947) 1000000))⟩,
    ⟨37, true, ((mkRat (457043) 1000000))⟩,
    ⟨458, false, ((mkRat (519041) 1000000))⟩,
    ⟨89, true, ((mkRat (335601) 1000000))⟩,
    ⟨345, true, ((mkRat (159603) 500000))⟩,
    ⟨347, true, ((mkRat (223251) 500000))⟩,
    ⟨348, true, ((mkRat (94717) 200000))⟩,
    ⟨357, true, ((mkRat (360071) 1000000))⟩,
    ⟨458, true, ((mkRat (71029) 200000))⟩,
    ⟨467, true, ((mkRat (373151) 1000000))⟩,
    ⟨68, true, ((mkRat (9453) 62500))⟩,
    ⟨459, true, ((mkRat (113167) 1000000))⟩,
    ⟨235, true, ((mkRat (53003) 500000))⟩,
    ⟨57, true, ((mkRat (119543) 1000000))⟩,
    ⟨567, true, ((mkRat (63877) 500000))⟩,
    ⟨49, false, ((mkRat (364473) 1000000))⟩,
    ⟨379, true, ((mkRat (285279) 1000000))⟩,
    ⟨679, true, ((mkRat (213839) 1000000))⟩,
    ⟨35, true, ((mkRat (249553) 1000000))⟩,
    ⟨345, false, ((mkRat (24187) 50000))⟩,
    ⟨457, false, ((mkRat (291669) 500000))⟩,
    ⟨36, true, ((mkRat (14163) 62500))⟩,
    ⟨367, true, ((mkRat (31013) 200000))⟩,
    ⟨456, false, ((mkRat (14887) 50000))⟩,
    ⟨467, false, ((mkRat (538679) 1000000))⟩,
    ⟨468, false, ((mkRat (131593) 250000))⟩,
    ⟨89, false, ((mkRat (23213) 50000))⟩,
    ⟨37, true, ((mkRat (474673) 1000000))⟩,
    ⟨79, true, ((mkRat (18701) 50000))⟩,
    ⟨347, true, ((mkRat (471279) 1000000))⟩,
    ⟨467, true, ((mkRat (399839) 1000000))⟩,
    ⟨35, true, ((mkRat (25179) 100000))⟩,
    ⟨45, true, ((mkRat (2854) 15625))⟩,
    ⟨36, true, ((mkRat (113519) 500000))⟩,
    ⟨134, true, ((mkRat (130407) 500000))⟩,
    ⟨479, false, ((mkRat (50593) 250000))⟩,
    ⟨489, false, ((mkRat (101203) 500000))⟩,
    ⟨367, true, ((mkRat (32959) 200000))⟩,
    ⟨78, true, ((mkRat (42241) 250000))⟩,
    ⟨135, true, ((mkRat (142659) 1000000))⟩,
    ⟨57, true, ((mkRat (122239) 1000000))⟩,
    ⟨456, true, ((mkRat (3357) 25000))⟩,
    ⟨579, true, ((mkRat (88273) 500000))⟩,
    ⟨589, true, ((mkRat (40403) 250000))⟩,
    ⟨389, true, ((mkRat (310823) 1000000))⟩,
    ⟨46, false, ((mkRat (334431) 500000))⟩,
    ⟨38, true, ((mkRat (609661) 1000000))⟩,
    ⟨37, true, ((mkRat (484833) 1000000))⟩,
    ⟨79, true, ((mkRat (78357) 200000))⟩,
    ⟨89, true, ((mkRat (86903) 250000))⟩,
    ⟨345, true, ((mkRat (8007) 25000))⟩,
    ⟨348, true, ((mkRat (496823) 1000000))⟩,
    ⟨357, true, ((mkRat (385549) 1000000))⟩,
    ⟨458, true, ((mkRat (367779) 1000000))⟩,
    ⟨68, true, ((mkRat (152383) 1000000))⟩,
    ⟨459, true, ((mkRat (113211) 1000000))⟩,
    ⟨145, true, ((mkRat (22371) 200000))⟩,
    ⟨678, true, ((mkRat (20307) 200000))⟩,
    ⟨235, true, ((mkRat (106173) 1000000))⟩,
    ⟨567, true, ((mkRat (130947) 1000000))⟩,
    ⟨49, false, ((mkRat (176231) 500000))⟩,
    ⟨379, true, ((mkRat (304751) 1000000))⟩,
    ⟨679, true, ((mkRat (114917) 500000))⟩,
    ⟨35, true, ((mkRat (261147) 1000000))⟩,
    ⟨345, false, ((mkRat (474557) 1000000))⟩,
    ⟨457, false, ((mkRat (144661) 250000))⟩,
    ⟨458, false, ((mkRat (103177) 200000))⟩,
    ⟨36, true, ((mkRat (46653) 200000))⟩,
    ⟨367, true, ((mkRat (83957) 500000))⟩,
    ⟨456, false, ((mkRat (288557) 1000000))⟩,
    ⟨467, false, ((mkRat (534773) 1000000))⟩,
    ⟨468, false, ((mkRat (16329) 31250))⟩,
    ⟨46, true, ((mkRat (428391) 1000000))⟩,
    ⟨367, false, ((mkRat (73473) 200000))⟩,
    ⟨89, false, ((mkRat (9227) 20000))⟩,
    ⟨37, true, ((mkRat (494179) 1000000))⟩,
    ⟨47, true, ((mkRat (351307) 500000))⟩,
    ⟨347, true, ((mkRat (490751) 1000000))⟩,
    ⟨467, true, ((mkRat (207917) 500000))⟩,
    ⟨35, true, ((mkRat (131397) 500000))⟩,
    ⟨45, true, ((mkRat (2872) 15625))⟩,
    ⟨36, true, ((mkRat (233587) 1000000))⟩,
    ⟨134, true, ((mkRat (134851) 500000))⟩,
    ⟨49, true, ((mkRat (43797) 200000))⟩,
    ⟨479, false, ((mkRat (192551) 1000000))⟩,
    ⟨489, false, ((mkRat (193447) 1000000))⟩,
    ⟨367, true, ((mkRat (176223) 1000000))⟩,
    ⟨456, true, ((mkRat (138419) 1000000))⟩,
    ⟨78, true, ((mkRat (180007) 1000000))⟩,
    ⟨135, true, ((mkRat (17861) 125000))⟩,
    ⟨57, true, ((mkRat (126279) 1000000))⟩,
    ⟨68, true, ((mkRat (155513) 1000000))⟩,
    ⟨569, true, ((mkRat (47131) 500000))⟩,
    ⟨379, true, ((mkRat (307701) 1000000))⟩,
    ⟨158, true, ((mkRat (237481) 1000000))⟩,
    ⟨579, true, ((mkRat (184917) 1000000))⟩,
    ⟨589, true, ((mkRat (42013) 250000))⟩,
    ⟨79, true, ((mkRat (394967) 1000000))⟩,
    ⟨389, true, ((mkRat (326157) 1000000))⟩,
    ⟨18, true, ((mkRat (466319) 1000000))⟩,
    ⟨46, false, ((mkRat (662313) 1000000))⟩,
    ⟨38, true, ((mkRat (632899) 1000000))⟩,
    ⟨37, true, ((mkRat (50281) 100000))⟩,
    ⟨47, true, ((mkRat (88369) 125000))⟩,
    ⟨69, true, ((mkRat (140131) 500000))⟩,
    ⟨79, true, ((mkRat (101049) 250000))⟩,
    ⟨89, true, ((mkRat (88513) 250000))⟩,
    ⟨345, true, ((mkRat (324419) 1000000))⟩,
    ⟨347, true, ((mkRat (493701) 1000000))⟩,
    ⟨348, true, ((mkRat (512157) 1000000))⟩,
    ⟨357, true, ((mkRat (40017) 100000))⟩,
    ⟨359, true, ((mkRat (140131) 500000))⟩,
    ⟨458, true, ((mkRat (374263) 1000000))⟩,
    ⟨459, true, ((mkRat (113431) 1000000))⟩,
    ⟨145, true, ((mkRat (56427) 500000))⟩,
    ⟨678, true, ((mkRat (12847) 125000))⟩,
    ⟨235, true, ((mkRat (106303) 1000000))⟩,
    ⟨567, true, ((mkRat (66561) 500000))⟩,
    ⟨49, false, ((mkRat (173011) 500000))⟩,
    ⟨379, true, ((mkRat (319941) 1000000))⟩,
    ⟨679, true, ((mkRat (119911) 500000))⟩,
    ⟨15, true, ((mkRat (137039) 1000000))⟩,
    ⟨35, true, ((mkRat (267479) 1000000))⟩,
    ⟨45, true, ((mkRat (184041) 1000000))⟩,
    ⟨345, false, ((mkRat (234111) 500000))⟩,
    ⟨457, false, ((mkRat (114891) 200000))⟩,
    ⟨458, false, ((mkRat (51233) 100000))⟩,
    ⟨36, true, ((mkRat (118839) 500000))⟩,
    ⟨367, true, ((mkRat (177543) 1000000))⟩,
    ⟨456, false, ((mkRat (141111) 500000))⟩,
    ⟨467, false, ((mkRat (531801) 1000000))⟩,
    ⟨468, false, ((mkRat (259757) 500000))⟩,
    ⟨49, true, ((mkRat (219567) 1000000))⟩,
    ⟨46, true, ((mkRat (434029) 1000000))⟩,
    ⟨367, false, ((mkRat (36519) 100000))⟩,
    ⟨89, false, ((mkRat (228509) 500000))⟩,
    ⟨18, true, ((mkRat (1461) 3125))⟩,
    ⟨37, true, ((mkRat (508221) 1000000))⟩,
    ⟨47, true, ((mkRat (716763) 1000000))⟩,
    ⟨347, true, ((mkRat (505941) 1000000))⟩,
    ⟨467, true, ((mkRat (212911) 500000))⟩,
    ⟨15, true, ((mkRat (69291) 500000))⟩,
    ⟨35, true, ((mkRat (135007) 500000))⟩,
    ⟨45, true, ((mkRat (11619) 62500))⟩,
    ⟨36, true, ((mkRat (119091) 500000))⟩,
    ⟨134, true, ((mkRat (137361) 500000))⟩,
    ⟨49, true, ((mkRat (55221) 250000))⟩,
    ⟨479, false, ((mkRat (46583) 250000))⟩,
    ⟨489, false, ((mkRat (188643) 1000000))⟩,
    ⟨367, true, ((mkRat (184187) 1000000))⟩,
    ⟨456, true, ((mkRat (142341) 1000000))⟩,
    ⟨78, true, ((mkRat (46397) 250000))⟩,
    ⟨135, true, ((mkRat (28657) 200000))⟩,
    ⟨57, true, ((mkRat (129653) 1000000))⟩,
    ⟨68, true, ((mkRat (4967) 31250))⟩,
    ⟨379, true, ((mkRat (321847) 1000000))⟩,
    ⟨569, true, ((mkRat (3037) 31250))⟩,
    ⟨158, true, ((mkRat (48911) 200000))⟩,
    ⟨579, true, ((mkRat (96187) 500000))⟩,
    ⟨589, true, ((mkRat (173061) 1000000))⟩,
    ⟨79, true, ((mkRat (102009) 250000))⟩,
    ⟨389, true, ((mkRat (67351) 200000))⟩,
    ⟨18, true, ((mkRat (476137) 1000000))⟩,
    ⟨46, false, ((mkRat (328859) 500000))⟩,
    ⟨38, true, ((mkRat (648233) 1000000))⟩,
    ⟨37, true, ((mkRat (515369) 1000000))⟩,
    ⟨47, true, ((mkRat (2256) 3125))⟩,
    ⟨69, true, ((mkRat (17699) 62500))⟩,
    ⟨79, true, ((mkRat (415027) 1000000))⟩,
    ⟨89, true, ((mkRat (359061) 1000000))⟩,
    ⟨345, true, ((mkRat (328341) 1000000))⟩,
    ⟨347, true, ((mkRat (507847) 1000000))⟩,
    ⟨348, true, ((mkRat (104551) 200000))⟩,
    ⟨357, true, ((mkRat (410309) 1000000))⟩,
    ⟨359, true, ((mkRat (17699) 62500))⟩,
    ⟨458, true, ((mkRat (94873) 250000))⟩,
    ⟨459, true, ((mkRat (113797) 1000000))⟩,
    ⟨145, true, ((mkRat (56709) 500000))⟩,
    ⟨678, true, ((mkRat (103403) 1000000))⟩,
    ⟨235, true, ((mkRat (26599) 250000))⟩,
    ⟨567, true, ((mkRat (134467) 1000000))⟩,
    ⟨49, false, ((mkRat (341013) 1000000))⟩,
    ⟨379, true, ((mkRat (330349) 1000000))⟩,
    ⟨679, true, ((mkRat (246581) 1000000))⟩,
    ⟨15, true, ((mkRat (8771) 62500))⟩,
    ⟨35, true, ((mkRat (54627) 200000))⟩,
    ⟨45, true, ((mkRat (46543) 250000))⟩,
    ⟨345, false, ((mkRat (46113) 100000))⟩,
    ⟨457, false, ((mkRat (56983) 100000))⟩,
    ⟨458, false, ((mkRat (127173) 250000))⟩,
    ⟨36, true, ((mkRat (121237) 500000))⟩,
    ⟨367, true, ((mkRat (46293) 250000))⟩,
    ⟨456, false, ((mkRat (27513) 100000))⟩,
    ⟨467, false, ((mkRat (528389) 1000000))⟩,
    ⟨468, false, ((mkRat (516111) 1000000))⟩,
    ⟨49, true, ((mkRat (27697) 125000))⟩,
    ⟨46, true, ((mkRat (439389) 1000000))⟩,
    ⟨367, false, ((mkRat (72769) 200000))⟩,
    ⟨89, false, ((mkRat (226631) 500000))⟩,
    ⟨18, true, ((mkRat (477891) 1000000))⟩,
    ⟨37, true, ((mkRat (260323) 500000))⟩,
    ⟨47, true, ((mkRat (729603) 1000000))⟩,
    ⟨347, true, ((mkRat (516349) 1000000))⟩,
    ⟨467, true, ((mkRat (432581) 1000000))⟩,
    ⟨15, true, ((mkRat (141859) 1000000))⟩,
    ⟨35, true, ((mkRat (137699) 500000))⟩,
    ⟨45, true, ((mkRat (187857) 1000000))⟩,
    ⟨36, true, ((mkRat (242931) 1000000))⟩,
    ⟨134, true, ((mkRat (278757) 1000000))⟩,
    ⟨49, true, ((mkRat (222607) 1000000))⟩,
    ⟨479, false, ((mkRat (181311) 1000000))⟩,
    ⟨489, false, ((mkRat (184907) 1000000))⟩,
    ⟨367, true, ((mkRat (95837) 500000))⟩,
    ⟨456, true, ((mkRat (144939) 1000000))⟩,
    ⟨78, true, ((mkRat (189413) 1000000))⟩,
    ⟨135, true, ((mkRat (143651) 1000000))⟩,
    ⟨57, true, ((mkRat (132343) 1000000))⟩,
    ⟨68, true, ((mkRat (161723) 1000000))⟩,
    ⟨379, true, ((mkRat (332001) 1000000))⟩,
    ⟨569, true, ((mkRat (99731) 1000000))⟩,
    ⟨157, true, ((mkRat (239769) 1000000))⟩,
    ⟨158, true, ((mkRat (250149) 1000000))⟩,
    ⟨579, true, ((mkRat (39761) 200000))⟩,
    ⟨589, true, ((mkRat (1417) 8000))⟩,
    ⟨79, true, ((mkRat (208799) 500000))⟩,
    ⟨389, true, ((mkRat (344751) 1000000))⟩,
    ⟨17, true, ((mkRat (513971) 1000000))⟩,
    ⟨18, true, ((mkRat (30313) 62500))⟩,
    ⟨38, true, ((mkRat (658831) 1000000))⟩,
    ⟨37, true, ((mkRat (105521) 200000))⟩,
    ⟨47, true, ((mkRat (146641) 200000))⟩,
    ⟨69, true, ((mkRat (285731) 1000000))⟩,
    ⟨79, true, ((mkRat (106037) 250000))⟩,
    ⟨89, true, ((mkRat (581) 1600))⟩,
    ⟨345, true, ((mkRat (330939) 1000000))⟩,
    ⟨347, true, ((mkRat (518001) 1000000))⟩,
    ⟨348, true, ((mkRat (530751) 1000000))⟩,
    ⟨359, true, ((mkRat (285731) 1000000))⟩,
    ⟨457, true, ((mkRat (202801) 500000))⟩,
    ⟨458, true, ((mkRat (191961) 500000))⟩,
    ⟨459, true, ((mkRat (114131) 1000000))⟩,
    ⟨145, true, ((mkRat (7117) 62500))⟩,
    ⟨678, true, ((mkRat (103833) 1000000))⟩,
    ⟨235, true, ((mkRat (53249) 500000))⟩,
    ⟨567, true, ((mkRat (135387) 1000000))⟩,
    ⟨49, false, ((mkRat (336949) 1000000))⟩,
    ⟨379, true, ((mkRat (338559) 1000000))⟩,
    ⟨679, true, ((mkRat (62881) 250000))⟩,
    ⟨15, true, ((mkRat (143319) 1000000))⟩,
    ⟨35, true, ((mkRat (69393) 250000))⟩,
    ⟨45, true, ((mkRat (47017) 250000))⟩,
    ⟨345, false, ((mkRat (113779) 250000))⟩,
    ⟨457, false, ((mkRat (22633) 40000))⟩,
    ⟨458, false, ((mkRat (505569) 1000000))⟩,
    ⟨36, true, ((mkRat (49317) 200000))⟩,
    ⟨456, false, ((mkRat (67279) 250000))⟩,
    ⟨467, false, ((mkRat (105079) 200000))⟩,
    ⟨468, false, ((mkRat (102627) 200000))⟩,
    ⟨19, true, ((mkRat (26757) 125000))⟩,
    ⟨49, true, ((mkRat (22309) 100000))⟩,
    ⟨46, true, ((mkRat (110871) 250000))⟩,
    ⟨367, false, ((mkRat (14517) 40000))⟩,
    ⟨79, false, ((mkRat (23343) 40000))⟩,
    ⟨89, false, ((mkRat (112539) 250000))⟩,
    ⟨18, true, ((mkRat (121617) 250000))⟩,
    ⟨37, true, ((mkRat (531259) 1000000))⟩,
    ⟨47, true, ((mkRat (370119) 500000))⟩,
    ⟨347, true, ((mkRat (524559) 1000000))⟩,
    ⟨467, true, ((mkRat (109381) 250000))⟩,
    ⟨15, true, ((mkRat (36181) 250000))⟩,
    ⟨35, true, ((mkRat (4367) 15625))⟩,
    ⟨45, true, ((mkRat (94733) 500000))⟩,
    ⟨36, true, ((mkRat (246977) 1000000))⟩,
    ⟨134, true, ((mkRat (282119) 1000000))⟩,
    ⟨49, true, ((mkRat (112017) 500000))⟩,
    ⟨479, false, ((mkRat (35443) 200000))⟩,
    ⟨489, false, ((mkRat (291) 1600))⟩,
    ⟨367, true, ((mkRat (6187) 31250))⟩,
    ⟨456, true, ((mkRat (146809) 1000000))⟩,
    ⟨78, true, ((mkRat (19217) 100000))⟩,
    ⟨489, true, ((mkRat (93571) 1000000))⟩,
    ⟨135, true, ((mkRat (35989) 250000))⟩,
    ⟨57, true, ((mkRat (13449) 100000))⟩,
    ⟨68, true, ((mkRat (10243) 62500))⟩,
    ⟨379, true, ((mkRat (84993) 250000))⟩,
    ⟨569, true, ((mkRat (10171) 100000))⟩,
    ⟨157, true, ((mkRat (2457) 10000))⟩,
    ⟨158, true, ((mkRat (50913) 200000))⟩,
    ⟨579, true, ((mkRat (101961) 500000))⟩,
    ⟨589, true, ((mkRat (180181) 1000000))⟩,
    ⟨79, true, ((mkRat (425297) 1000000))⟩,
    ⟨389, true, ((mkRat (351609) 1000000))⟩,
    ⟨17, true, ((mkRat (262457) 500000))⟩,
    ⟨18, true, ((mkRat (492289) 1000000))⟩,
    ⟨38, true, ((mkRat (666827) 1000000))⟩,
    ⟨37, true, ((mkRat (537961) 1000000))⟩,
    ⟨47, true, ((mkRat (742331) 1000000))⟩,
    ⟨69, true, ((mkRat (28771) 100000))⟩,
    ⟨79, true, ((mkRat (107853) 250000))⟩,
    ⟨89, true, ((mkRat (366181) 1000000))⟩,
    ⟨345, true, ((mkRat (332809) 1000000))⟩,
    ⟨347, true, ((mkRat (131493) 250000))⟩,
    ⟨348, true, ((mkRat (26909) 50000))⟩,
    ⟨359, true, ((mkRat (28771) 100000))⟩,
    ⟨457, true, ((mkRat (411053) 1000000))⟩,
    ⟨458, true, ((mkRat (387883) 1000000))⟩,
    ⟨459, true, ((mkRat (114409) 1000000))⟩,
    ⟨145, true, ((mkRat (114249) 1000000))⟩,
    ⟨578, true, ((mkRat (7967) 62500))⟩,
    ⟨678, true, ((mkRat (52071) 500000))⟩,
    ⟨235, true, ((mkRat (106717) 1000000))⟩,
    ⟨567, true, ((mkRat (68031) 500000))⟩,
    ⟨49, false, ((mkRat (166661) 500000))⟩,
    ⟨379, true, ((mkRat (86353) 250000))⟩,
    ⟨679, true, ((mkRat (127611) 500000))⟩,
    ⟨15, true, ((mkRat (145927) 1000000))⟩,
    ⟨35, true, ((mkRat (14057) 50000))⟩,
    ⟨45, true, ((mkRat (189661) 1000000))⟩,
    ⟨56, true, ((mkRat (93297) 1000000))⟩,
    ⟨345, false, ((mkRat (224949) 500000))⟩,
    ⟨457, false, ((mkRat (562473) 1000000))⟩,
    ⟨458, false, ((mkRat (251479) 500000))⟩,
    ⟨36, true, ((mkRat (250183) 1000000))⟩,
    ⟨456, false, ((mkRat (131949) 500000))⟩,
    ⟨467, false, ((mkRat (522759) 1000000))⟩,
    ⟨468, false, ((mkRat (127627) 250000))⟩,
    ⟨19, true, ((mkRat (8621) 40000))⟩,
    ⟨49, true, ((mkRat (44863) 200000))⟩,
    ⟨46, true, ((mkRat (446741) 1000000))⟩,
    ⟨367, false, ((mkRat (1449) 4000))⟩,
    ⟨79, false, ((mkRat (290917) 500000))⟩,
    ⟨89, false, ((mkRat (447551) 1000000))⟩,
    ⟨18, true, ((mkRat (123373) 250000))⟩,
    ⟨37, true, ((mkRat (541167) 1000000))⟩,
    ⟨47, true, ((mkRat (748727) 1000000))⟩,
    ⟨69, true, ((mkRat (288007) 1000000))⟩,
    ⟨347, true, ((mkRat (132853) 250000))⟩,
    ⟨467, true, ((mkRat (220611) 500000))⟩,
    ⟨15, true, ((mkRat (147331) 1000000))⟩,
    ⟨35, true, ((mkRat (35347) 125000))⟩,
    ⟨45, true, ((mkRat (190823) 1000000))⟩,
    ⟨56, true, ((mkRat (46951) 500000))⟩,
    ⟨36, true, ((mkRat (250521) 1000000))⟩,
    ⟨49, true, ((mkRat (225173) 1000000))⟩,
    ⟨479, false, ((mkRat (173661) 1000000))⟩,
    ⟨489, false, ((mkRat (17917) 100000))⟩,
    ⟨367, true, ((mkRat (2543) 12500))⟩,
    ⟨456, true, ((mkRat (29641) 200000))⟩,
    ⟨78, true, ((mkRat (24281) 125000))⟩,
    ⟨489, true, ((mkRat (94521) 1000000))⟩,
    ⟨135, true, ((mkRat (36057) 250000))⟩,
    ⟨57, true, ((mkRat (136411) 1000000))⟩,
    ⟨68, true, ((mkRat (82899) 500000))⟩,
    ⟨379, true, ((mkRat (346339) 1000000))⟩,
    ⟨569, true, ((mkRat (103253) 1000000))⟩,
    ⟨157, true, ((mkRat (250893) 1000000))⟩,
    ⟨158, true, ((mkRat (258437) 1000000))⟩,
    ⟨589, true, ((mkRat (91297) 500000))⟩,
    ⟨79, true, ((mkRat (108313) 250000))⟩,
    ⟨579, true, ((mkRat (6501) 31250))⟩,
    ⟨389, true, ((mkRat (89397) 250000))⟩,
    ⟨13, true, ((mkRat (114867) 200000))⟩,
    ⟨17, true, ((mkRat (106927) 200000))⟩,
    ⟨18, true, ((mkRat (31173) 62500))⟩,
    ⟨38, true, ((mkRat (42141) 62500))⟩,
    ⟨37, true, ((mkRat (546961) 1000000))⟩,
    ⟨47, true, ((mkRat (30057) 40000))⟩,
    ⟨69, true, ((mkRat (58031) 200000))⟩,
    ⟨79, true, ((mkRat (437443) 1000000))⟩,
    ⟨89, true, ((mkRat (184297) 500000))⟩,
    ⟨345, true, ((mkRat (66841) 200000))⟩,
    ⟨347, true, ((mkRat (532339) 1000000))⟩,
    ⟨348, true, ((mkRat (545109) 1000000))⟩,
    ⟨359, true, ((mkRat (289253) 1000000))⟩,
    ⟨457, true, ((mkRat (415441) 1000000))⟩,
    ⟨458, true, ((mkRat (97881) 250000))⟩,
    ⟨459, true, ((mkRat (22927) 200000))⟩,
    ⟨578, true, ((mkRat (128383) 1000000))⟩,
    ⟨678, true, ((mkRat (13047) 125000))⟩,
    ⟨235, true, ((mkRat (106913) 1000000))⟩,
    ⟨45, false, ((mkRat (6171) 20000))⟩,
    ⟨567, true, ((mkRat (136571) 1000000))⟩,
    ⟨49, false, ((mkRat (329959) 1000000))⟩,
    ⟨379, true, ((mkRat (175647) 500000))⟩,
    ⟨679, true, ((mkRat (258071) 1000000))⟩,
    ⟨15, true, ((mkRat (37107) 250000))⟩,
    ⟨35, true, ((mkRat (1777) 6250))⟩,
    ⟨45, true, ((mkRat (191001) 1000000))⟩,
    ⟨56, true, ((mkRat (18949) 200000))⟩,
    ⟨345, false, ((mkRat (445321) 1000000))⟩,
    ⟨457, false, ((mkRat (279801) 500000))⟩,
    ⟨458, false, ((mkRat (125177) 250000))⟩,
    ⟨36, true, ((mkRat (126709) 500000))⟩,
    ⟨46, false, ((mkRat (640297) 1000000))⟩,
    ⟨456, false, ((mkRat (259321) 1000000))⟩,
    ⟨467, false, ((mkRat (520409) 1000000))⟩,
    ⟨468, false, ((mkRat (254081) 500000))⟩,
    ⟨19, true, ((mkRat (6777) 31250))⟩,
    ⟨49, true, ((mkRat (45107) 200000))⟩,
    ⟨46, true, ((mkRat (112407) 250000))⟩,
    ⟨367, false, ((mkRat (361741) 1000000))⟩,
    ⟨79, false, ((mkRat (580267) 1000000))⟩,
    ⟨89, false, ((mkRat (445279) 1000000))⟩,
    ⟨479, false, ((mkRat (84669) 500000))⟩,
    ⟨689, false, ((mkRat (307887) 1000000))⟩,
    ⟨18, true, ((mkRat (99973) 200000))⟩,
    ⟨37, true, ((mkRat (274929) 500000))⟩,
    ⟨47, true, ((mkRat (377989) 500000))⟩,
    ⟨69, true, ((mkRat (145499) 500000))⟩,
    ⟨347, true, ((mkRat (268647) 500000))⟩,
    ⟨467, true, ((mkRat (444071) 1000000))⟩,
    ⟨15, true, ((mkRat (74847) 500000))⟩,
    ⟨35, true, ((mkRat (28577) 100000))⟩,
    ⟨45, true, ((mkRat (48013) 250000))⟩,
    ⟨56, true, ((mkRat (19081) 200000))⟩,
    ⟨36, true, ((mkRat (253721) 1000000))⟩,
    ⟨134, true, ((mkRat (9003) 31250))⟩,
    ⟨49, true, ((mkRat (113073) 500000))⟩,
    ⟨367, true, ((mkRat (104117) 500000))⟩,
    ⟨456, true, ((mkRat (149277) 1000000))⟩,
    ⟨78, true, ((mkRat (196099) 1000000))⟩,
    ⟨489, true, ((mkRat (95319) 1000000))⟩,
    ⟨135, true, ((mkRat (144473) 1000000))⟩,
    ⟨57, true, ((mkRat (69149) 500000))⟩,
    ⟨68, true, ((mkRat (33509) 200000))⟩,
    ⟨379, true, ((mkRat (175889) 500000))⟩,
    ⟨569, true, ((mkRat (52251) 500000))⟩,
    ⟨589, true, ((mkRat (92289) 500000))⟩,
    ⟨79, true, ((mkRat (440281) 1000000))⟩,
    ⟨579, true, ((mkRat (212113) 1000000))⟩,
    ⟨389, true, ((mkRat (362659) 1000000))⟩,
    ⟨38, true, ((mkRat (136237) 200000))⟩,
    ⟨37, true, ((mkRat (110991) 200000))⟩,
    ⟨47, true, ((mkRat (759427) 1000000))⟩,
    ⟨69, true, ((mkRat (292907) 1000000))⟩,
    ⟨79, true, ((mkRat (443411) 1000000))⟩,
    ⟨89, true, ((mkRat (185289) 500000))⟩,
    ⟨345, true, ((mkRat (335277) 1000000))⟩,
    ⟨347, true, ((mkRat (268889) 500000))⟩,
    ⟨348, true, ((mkRat (275489) 500000))⟩,
    ⟨458, true, ((mkRat (98633) 250000))⟩,
    ⟨459, true, ((mkRat (7177) 62500))⟩,
    ⟨678, true, ((mkRat (13073) 125000))⟩,
    ⟨235, true, ((mkRat (26779) 250000))⟩,
    ⟨567, true, ((mkRat (136973) 1000000))⟩,
    ⟨379, true, ((mkRat (5568) 15625))⟩,
    ⟨679, true, ((mkRat (260347) 1000000))⟩,
    ⟨35, true, ((mkRat (143609) 500000))⟩,
    ⟨45, true, ((mkRat (192179) 1000000))⟩,
    ⟨56, true, ((mkRat (12021) 125000))⟩,
    ⟨345, false, ((mkRat (220661) 500000))⟩,
    ⟨457, false, ((mkRat (111363) 200000))⟩,
    ⟨36, true, ((mkRat (10253) 40000))⟩,
    ⟨467, false, ((mkRat (259129) 500000))⟩,
    ⟨49, true, ((mkRat (226609) 1000000))⟩,
    ⟨46, true, ((mkRat (113027) 250000))⟩,
    ⟨367, false, ((mkRat (361339) 1000000))⟩,
    ⟨79, false, ((mkRat (28941) 50000))⟩,
    ⟨89, false, ((mkRat (443189) 1000000))⟩,
    ⟨479, false, ((mkRat (164911) 1000000))⟩,
    ⟨37, true, ((mkRat (557559) 1000000))⟩,
    ⟨47, true, ((mkRat (38151) 50000))⟩,
    ⟨69, true, ((mkRat (29367) 100000))⟩,
    ⟨347, true, ((mkRat (33897) 62500))⟩,
    ⟨467, true, ((mkRat (446347) 1000000))⟩,
    ⟨35, true, ((mkRat (72143) 250000))⟩,
    ⟨45, true, ((mkRat (193183) 1000000))⟩,
    ⟨56, true, ((mkRat (48391) 500000))⟩,
    ⟨135, false, ((mkRat (65803) 200000))⟩,
    ⟨36, true, ((mkRat (256611) 1000000))⟩,
    ⟨49, true, ((mkRat (56773) 250000))⟩,
    ⟨456, true, ((mkRat (37533) 250000))⟩,
    ⟨78, true, ((mkRat (7911) 40000))⟩,
    ⟨489, true, ((mkRat (24007) 250000))⟩,
    ⟨125, false, ((mkRat (133889) 500000))⟩,
    ⟨68, true, ((mkRat (169053) 1000000))⟩,
    ⟨569, true, ((mkRat (21107) 200000))⟩,
    ⟨589, true, ((mkRat (186203) 1000000))⟩,
    ⟨789, false, ((mkRat (48913) 250000))⟩,
    ⟨389, true, ((mkRat (1147) 3125))⟩,
    ⟨38, true, ((mkRat (343527) 500000))⟩,
    ⟨69, true, ((mkRat (295317) 1000000))⟩,
    ⟨89, true, ((mkRat (372203) 1000000))⟩,
    ⟨348, true, ((mkRat (139017) 250000))⟩,
    ⟨359, true, ((mkRat (58307) 200000))⟩,
    ⟨458, true, ((mkRat (397063) 1000000))⟩,
    ⟨58, false, ((mkRat (160089) 1000000))⟩,
    ⟨678, true, ((mkRat (26193) 250000))⟩,
    ⟨59, false, ((mkRat (1427) 10000))⟩,
    ⟨149, false, ((mkRat (33397) 200000))⟩,
    ⟨349, false, ((mkRat (171379) 1000000))⟩,
    ⟨679, true, ((mkRat (131101) 500000))⟩,
    ⟨345, false, ((mkRat (437671) 1000000))⟩,
    ⟨457, false, ((mkRat (554131) 1000000))⟩,
    ⟨467, false, ((mkRat (51623) 100000))⟩,
    ⟨89, false, ((mkRat (441241) 1000000))⟩,
    ⟨479, false, ((mkRat (40257) 250000))⟩]
theorem bittt_node_rmmppppmmmpEndRecords_eq : bittt_node_rmmppppmmmpEndRecords = bittt_node_rmmppppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmpEndArea0_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea1_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea2_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea3_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea4_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea5_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea6_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea7_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea8_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea9_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea10_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea11_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea12_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea13_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea14_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea15_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea16_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea17_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea18_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea19_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea20_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea21_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea22_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea23_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea24_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea25_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea26_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea27_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea28_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea29_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea30_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea31_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea32_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea33_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea34_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea35_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea36_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea37_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea38_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea39_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea40_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea41_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea42_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea43_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea44_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea45_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea46_checked :
    bittt_node_rmmppppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 bittt_node_rmmppppmmmpEndRecords (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmpEndArea_checked :
    bittt_node_rmmppppmmmpEnd.area.check .bittt bittt_node_rmmppppmmmpEndInput bittt_node_rmmppppmmmpEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12)] bittt_node_rmmppppmmmpEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmpEndArea0_checked, bittt_node_rmmppppmmmpEndArea1_checked, bittt_node_rmmppppmmmpEndArea2_checked, bittt_node_rmmppppmmmpEndArea3_checked, bittt_node_rmmppppmmmpEndArea4_checked, bittt_node_rmmppppmmmpEndArea5_checked, bittt_node_rmmppppmmmpEndArea6_checked, bittt_node_rmmppppmmmpEndArea7_checked, bittt_node_rmmppppmmmpEndArea8_checked, bittt_node_rmmppppmmmpEndArea9_checked, bittt_node_rmmppppmmmpEndArea10_checked, bittt_node_rmmppppmmmpEndArea11_checked, bittt_node_rmmppppmmmpEndArea12_checked, bittt_node_rmmppppmmmpEndArea13_checked, bittt_node_rmmppppmmmpEndArea14_checked, bittt_node_rmmppppmmmpEndArea15_checked, bittt_node_rmmppppmmmpEndArea16_checked, bittt_node_rmmppppmmmpEndArea17_checked, bittt_node_rmmppppmmmpEndArea18_checked, bittt_node_rmmppppmmmpEndArea19_checked, bittt_node_rmmppppmmmpEndArea20_checked, bittt_node_rmmppppmmmpEndArea21_checked, bittt_node_rmmppppmmmpEndArea22_checked, bittt_node_rmmppppmmmpEndArea23_checked, bittt_node_rmmppppmmmpEndArea24_checked, bittt_node_rmmppppmmmpEndArea25_checked, bittt_node_rmmppppmmmpEndArea26_checked, bittt_node_rmmppppmmmpEndArea27_checked, bittt_node_rmmppppmmmpEndArea28_checked, bittt_node_rmmppppmmmpEndArea29_checked, bittt_node_rmmppppmmmpEndArea30_checked, bittt_node_rmmppppmmmpEndArea31_checked, bittt_node_rmmppppmmmpEndArea32_checked, bittt_node_rmmppppmmmpEndArea33_checked, bittt_node_rmmppppmmmpEndArea34_checked, bittt_node_rmmppppmmmpEndArea35_checked, bittt_node_rmmppppmmmpEndArea36_checked, bittt_node_rmmppppmmmpEndArea37_checked, bittt_node_rmmppppmmmpEndArea38_checked, bittt_node_rmmppppmmmpEndArea39_checked, bittt_node_rmmppppmmmpEndArea40_checked, bittt_node_rmmppppmmmpEndArea41_checked, bittt_node_rmmppppmmmpEndArea42_checked, bittt_node_rmmppppmmmpEndArea43_checked, bittt_node_rmmppppmmmpEndArea44_checked, bittt_node_rmmppppmmmpEndArea45_checked, bittt_node_rmmppppmmmpEndArea46_checked]

theorem bittt_node_rmmppppmmmpEnd_checked : bittt_node_rmmppppmmmpEnd.check .bittt bittt_node_rmmppppmmmpEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmpEndSigns_checked bittt_node_rmmppppmmmpEndArea_checked
  rw [← bittt_node_rmmppppmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmp : Branch :=
  .refine bittt_node_rmmppppmmmpStage0 (.refine bittt_node_rmmppppmmmpStage1 (.weighted bittt_node_rmmppppmmmpEnd))

theorem bittt_node_rmmppppmmmp_checked : bittt_node_rmmppppmmmp.check .bittt [((mkRat (199) 625), 1), ((mkRat (56929) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (54893) 500000), (mkRat (32323) 50000)), ((mkRat (180511) 1000000), (mkRat (398607) 500000)), ((mkRat (298209) 1000000), (mkRat (907) 1000)), ((mkRat (12913) 62500), (mkRat (420207) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (203201) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (213723) 250000)), ((mkRat (6573) 15625), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmmppppmmmpStage0.check .bittt bittt_node_rmmppppmmmpStage0Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmmppppmmmpStage1.check .bittt bittt_node_rmmppppmmmpStage1Input (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmmppppmmmpEnd.check .bittt bittt_node_rmmppppmmmpEndInput (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmmppppmmmpStage0_checked, bittt_node_rmmppppmmmpStage1_checked, bittt_node_rmmppppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
