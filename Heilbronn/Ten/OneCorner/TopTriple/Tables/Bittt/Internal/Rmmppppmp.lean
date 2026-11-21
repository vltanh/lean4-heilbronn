module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (14435182251) 226750000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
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
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨6, 0, 1, 4, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 0, 1, 4, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (185592530201) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (348738595333) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [39, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 23, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (805351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 7, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 29, 8], ⟨areaIndex (0, 6, 7), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [6, 13, 8, 11, 47], ⟨areaIndex (0, 3, 5), true, ((mkRat (26879) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 14, 50, 12, 40], ⟨areaIndex (0, 4, 5), true, ((mkRat (5067) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 8, 14, 49], ⟨areaIndex (0, 3, 5), true, ((mkRat (7147) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 52, 27, 6, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (109981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [24, 53, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (96057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 9, 30, 6, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [27, 9, 54, 52, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (59) 500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [31, 52, 28, 9, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (79783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 57, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (97867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 0, 20, 6, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [55, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (147041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [25, 6, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [33, 51, 13], ⟨areaIndex (0, 4, 6), true, ((mkRat (12507) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 58, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (283867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 54, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (282057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 62, 56, 9, 63], ⟨areaIndex (3, 6, 7), true, ((mkRat (98893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [40, 64, 14, 52, 0, 59, 19], ⟨areaIndex (1, 4, 5), true, ((mkRat (6043) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 64, 14, 52, 39, 63], ⟨areaIndex (3, 4, 5), false, ((mkRat (70321) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 65, 15, 56, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (609157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [68, 36, 14, 13, 56, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (1937) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [67, 33, 27, 23, 6, 69], ⟨areaIndex (0, 3, 6), true, ((mkRat (31807) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [67, 33, 27, 23, 44, 45], ⟨areaIndex (4, 6, 8), false, ((mkRat (123737) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 69, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (304541) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 65, 70], ⟨areaIndex (0, 6, 7), false, ((mkRat (599929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 70, 60, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (6567) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 70, 14, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (25461) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 75, 27, 6, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (127669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [63, 76, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (50831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [58, 75, 28, 9, 72], ⟨areaIndex (0, 3, 9), true, ((mkRat (338353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 78, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (24931) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 76], ⟨areaIndex (0, 4, 6), false, ((mkRat (385341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [63, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (2367) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 79, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (71431) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 77, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (143831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 74, 76, 9, 82], ⟨areaIndex (3, 6, 7), true, ((mkRat (101901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 83, 14, 75, 6, 81], ⟨areaIndex (0, 4, 5), true, ((mkRat (2799) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 83, 14, 75, 39, 82], ⟨areaIndex (3, 4, 5), false, ((mkRat (682927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 84, 15, 76, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (1864) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [80, 33, 13, 85, 42, 71], ⟨areaIndex (4, 5, 8), false, ((mkRat (172177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [87, 36, 14, 13, 76, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (12811) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [86, 33, 27, 23, 6, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [86, 33, 27, 23, 44, 88], ⟨areaIndex (4, 6, 8), false, ((mkRat (614607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 89, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (30247) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 84, 90], ⟨areaIndex (0, 6, 7), false, ((mkRat (296289) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 90, 81, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (330181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 90, 14, 93], ⟨areaIndex (0, 3, 5), true, ((mkRat (64783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 95, 27, 6, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (131769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [82, 96, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (103083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [79, 95, 28, 9, 92], ⟨areaIndex (0, 3, 9), true, ((mkRat (341433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 98, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (100021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 96], ⟨areaIndex (0, 4, 6), false, ((mkRat (383291) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [82, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (74433) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 99, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (286021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 97, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (289083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 94, 96, 9, 102], ⟨areaIndex (3, 6, 7), true, ((mkRat (51561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 103, 14, 95, 6, 101], ⟨areaIndex (0, 4, 5), true, ((mkRat (141051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 103, 14, 95, 39, 102], ⟨areaIndex (3, 4, 5), false, ((mkRat (135877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 104, 15, 96, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (591159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [100, 33, 13, 105, 42, 91], ⟨areaIndex (4, 5, 8), false, ((mkRat (343463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [107, 36, 14, 13, 96, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (32477) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [106, 33, 27, 23, 6, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (132503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [106, 33, 27, 23, 44, 108], ⟨areaIndex (4, 6, 8), false, ((mkRat (153459) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 109, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (301571) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 104, 110], ⟨areaIndex (0, 6, 7), false, ((mkRat (23617) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 110, 101, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (330813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 110, 14, 113], ⟨areaIndex (0, 3, 5), true, ((mkRat (26037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 115, 27, 6, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (132541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [102, 116, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (20669) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [99, 115, 28, 9, 112], ⟨areaIndex (0, 3, 9), true, ((mkRat (342617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 118, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (12517) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 116], ⟨areaIndex (0, 4, 6), false, ((mkRat (76581) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [102, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (298029) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 119, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (35767) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 117, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (57869) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 114, 116, 9, 122], ⟨areaIndex (3, 6, 7), true, ((mkRat (323) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 123, 14, 115, 6, 121], ⟨areaIndex (0, 4, 5), true, ((mkRat (141321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 123, 14, 115, 39, 122], ⟨areaIndex (3, 4, 5), false, ((mkRat (67841) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 124, 15, 116, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (590149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 33, 13, 125, 42, 111], ⟨areaIndex (4, 5, 8), false, ((mkRat (686569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [127, 36, 14, 13, 116, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (32563) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [126, 33, 27, 23, 6, 129], ⟨areaIndex (0, 3, 6), true, ((mkRat (6637) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [126, 33, 27, 23, 44, 128], ⟨areaIndex (4, 6, 8), false, ((mkRat (613641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 129, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (301399) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 124, 130], ⟨areaIndex (0, 6, 7), false, ((mkRat (11799) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 130, 121, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (165473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 130, 14, 133], ⟨areaIndex (0, 3, 5), true, ((mkRat (130327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 122, 4, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (63283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 135, 27, 6, 126], ⟨areaIndex (0, 3, 6), true, ((mkRat (132751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [122, 137, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (103421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [119, 135, 28, 9, 132], ⟨areaIndex (0, 3, 9), true, ((mkRat (342861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 139, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (100159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 137], ⟨areaIndex (0, 4, 6), false, ((mkRat (957) 1250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [122, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (9317) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 140, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (286159) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 138, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (289421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 134, 137, 9, 143], ⟨areaIndex (3, 6, 7), true, ((mkRat (1616) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 144, 14, 135, 6, 142], ⟨areaIndex (0, 4, 5), true, ((mkRat (14139) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 144, 14, 135, 39, 143], ⟨areaIndex (3, 4, 5), false, ((mkRat (339093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 145, 15, 137, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (4719) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [141, 33, 13, 146, 4, 136, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (97077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [141, 33, 13, 146, 42, 131], ⟨areaIndex (4, 5, 8), false, ((mkRat (27459) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [148, 36, 14, 13, 137, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (26069) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [147, 33, 27, 23, 6, 151], ⟨areaIndex (0, 3, 6), true, ((mkRat (132797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [147, 33, 27, 23, 44, 150], ⟨areaIndex (4, 6, 8), false, ((mkRat (306797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 151, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (120541) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 145, 152], ⟨areaIndex (0, 6, 7), false, ((mkRat (589829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 152, 142, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (66197) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 152, 14, 155], ⟨areaIndex (0, 3, 5), true, ((mkRat (130363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 157, 27, 6, 147], ⟨areaIndex (0, 3, 6), true, ((mkRat (132799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [143, 158, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (51719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [140, 157, 28, 9, 154], ⟨areaIndex (0, 3, 9), true, ((mkRat (13717) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 160, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (20033) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [16, 14, 149, 3, 18, 9, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (103391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 158], ⟨areaIndex (0, 4, 6), false, ((mkRat (47847) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [143, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (298167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 161, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (57233) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 159, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (144719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 156, 158, 9, 165], ⟨areaIndex (3, 6, 7), true, ((mkRat (103439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 166, 14, 157, 6, 164], ⟨areaIndex (0, 4, 5), true, ((mkRat (141407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 166, 14, 157, 39, 165], ⟨areaIndex (3, 4, 5), false, ((mkRat (67813) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 167, 15, 158, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (147453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [40, 167, 15, 158, 61, 25, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (163499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [163, 33, 13, 168, 42, 153], ⟨areaIndex (4, 5, 8), false, ((mkRat (686453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [170, 36, 14, 13, 158, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (130367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [169, 33, 27, 23, 6, 173], ⟨areaIndex (0, 3, 6), true, ((mkRat (132811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [169, 33, 27, 23, 44, 172], ⟨areaIndex (4, 6, 8), false, ((mkRat (613583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 173, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (602683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 167, 174], ⟨areaIndex (0, 6, 7), false, ((mkRat (2949) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 174, 164, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (165497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 174, 14, 177], ⟨areaIndex (0, 3, 5), true, ((mkRat (32593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 6, 165, 4, 40], ⟨areaIndex (2, 3, 4), true, ((mkRat (126569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [23, 179, 27, 6, 169], ⟨areaIndex (0, 3, 6), true, ((mkRat (33203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [165, 181, 23, 9, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (51721) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [161, 179, 28, 9, 176], ⟨areaIndex (0, 3, 9), true, ((mkRat (342941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [30, 183, 32, 9, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (100167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [23, 39, 181], ⟨areaIndex (0, 4, 6), false, ((mkRat (765539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [165, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (298173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 184, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (286167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [27, 182, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (144721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [39, 23, 178, 181, 9, 187], ⟨areaIndex (3, 6, 7), true, ((mkRat (103443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 188, 14, 179, 6, 186], ⟨areaIndex (0, 4, 5), true, ((mkRat (141411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 188, 14, 179, 39, 187], ⟨areaIndex (3, 4, 5), false, ((mkRat (169529) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [40, 189, 15, 181, 40], ⟨areaIndex (0, 3, 6), false, ((mkRat (443607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [40, 189, 15, 181, 40], ⟨areaIndex (0, 6, 7), false, ((mkRat (117959) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [185, 33, 13, 190, 4, 180, 21], ⟨areaIndex (2, 3, 5), true, ((mkRat (48539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [185, 33, 13, 190, 42, 175], ⟨areaIndex (4, 5, 8), false, ((mkRat (42903) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [193, 36, 14, 13, 181, 9], ⟨areaIndex (0, 3, 5), true, ((mkRat (130373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [191, 33, 27, 23, 6, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (26563) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [191, 33, 27, 23, 44, 195], ⟨areaIndex (4, 6, 8), false, ((mkRat (30679) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [39, 23, 197], ⟨areaIndex (0, 4, 6), false, ((mkRat (23923) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [40, 196, 14], ⟨areaIndex (3, 5, 7), false, ((mkRat (602677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [40, 189, 197], ⟨areaIndex (0, 6, 7), false, ((mkRat (18431) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [27, 189, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (289443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 197, 186, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (330997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [9, 13, 197, 14, 201], ⟨areaIndex (0, 3, 5), true, ((mkRat (65187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 9⟩), [184, 204, 28, 9, 200], ⟨areaIndex (0, 3, 9), true, ((mkRat (68589) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [30, 186, 34, 9, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (128913) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 204, 66, 4, 18, 6, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (6191) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [187, 6, 40], ⟨areaIndex (0, 4, 7), true, ((mkRat (11927) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [202, 40, 14], ⟨areaIndex (0, 3, 5), false, ((mkRat (443607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 8, false⟩, [39, 23, 203, 197, 41, 61], ⟨areaIndex (0, 6, 8), false, ((mkRat (180693) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [39, 23, 203, 197, 206, 30, 34], ⟨areaIndex (6, 7, 8), true, ((mkRat (96369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [40, 202, 14, 204, 6, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (35353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [40, 202, 14, 204, 39, 187], ⟨areaIndex (3, 4, 5), false, ((mkRat (678113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [199, 33, 13, 212, 42, 198], ⟨areaIndex (4, 5, 8), false, ((mkRat (343223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [213, 33, 27, 23, 44, 214], ⟨areaIndex (4, 6, 8), false, ((mkRat (613579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [207, 5, 212], ⟨areaIndex (0, 2, 4), true, ((mkRat (83367) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [187, 5, 208, 194, 9, 207, 39], ⟨areaIndex (2, 5, 7), true, ((mkRat (125389) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [6, 211, 25, 15, 61, 189, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (181321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [217, 5, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (311389) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [216], ⟨areaIndex (0, 1, 3), true, ((mkRat (83367) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 219 (0, 2, 7) true, [((mkRat (-311389) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 220 (0, 1, 3) false, [((mkRat (-83367) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 202 (3, 5, 7) false, [((mkRat (-289443) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 171 (4, 6, 8) true, [((mkRat (-163499) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 184 (3, 7, 9) true, [((mkRat (-100167) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 35 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 32 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 13 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 27 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 212 (0, 4, 5) false, [((mkRat (-35353) 250000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 14 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 205 (0, 3, 9) true, [((mkRat (-68589) 200000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 203 (0, 4, 6) false, [((mkRat (-330997) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 162 (1, 3, 5) false, [((mkRat (-103391) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 218 (4, 6, 7) true, [((mkRat (-181321) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 28 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 15 (0, 6, 7) true, [((mkRat (-279) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 204 (0, 3, 5) true, [((mkRat (-65187) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 209 (0, 3, 5) true, [((mkRat (443607) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 192 (0, 3, 6) true, [((mkRat (443607) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (2641) 5000), (mkRat (194) 625), (mkRat (3049) 10000)), ⟨.record 15, (mkRat (279) 1000)⟩, ⟨.record 211, (mkRat (96369) 1000000)⟩, ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 203, (mkRat (330997) 1000000)⟩, ⟨.record 210, (mkRat (180693) 250000)⟩, ⟨.record 61, (mkRat (154313) 1000000)⟩, ⟨.record 215, (mkRat (613579) 1000000)⟩⟩, true, ⟨.record 199, (mkRat (23923) 31250)⟩⟩, [((mkRat (5230369) 4000000), [3, 7]), ((mkRat (-23923) 31250), [3, 11]), ((mkRat (-5230369) 4000000), [6]), ((mkRat (5230369) 4000000), [6, 11]), ((mkRat (-5230369) 4000000), [7, 10]), ((mkRat (23923) 31250), [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 189 (3, 6, 7) false, [((mkRat (-103443) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (44123) 125000))⟩,
    ⟨1, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨3, 0, true, ((mkRat (83367) 250000))⟩,
    ⟨4, 10, true, ((mkRat (465163) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (39791) 50000))⟩,
    ⟨5, 0, false, ((mkRat (488709) 500000))⟩,
    ⟨6, 4, true, ((mkRat (23787) 250000))⟩,
    ⟨7, 5, false, ((mkRat (791419) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (633227) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (396409) 500000))⟩,
    ⟨10, 6, true, ((mkRat (57089) 200000))⟩,
    ⟨11, 12, false, ((mkRat (54567) 62500))⟩,
    ⟨12, 13, true, ((mkRat (322463) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (440803) 500000))⟩,
    ⟨14, 12, false, ((mkRat (867651) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (58243) 500000))⟩,
    ⟨16, 7, true, ((mkRat (46197) 250000))⟩,
    ⟨17, 4, true, ((mkRat (30449) 200000))⟩,
    ⟨18, 4, true, ((mkRat (46273) 250000))⟩,
    ⟨18, 5, false, ((mkRat (771713) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (372089) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (174091) 500000))⟩,
    ⟨21, 5, false, ((mkRat (750839) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (383467) 500000))⟩,
    ⟨23, 13, true, ((mkRat (27449) 62500))⟩,
    ⟨24, 6, true, ((mkRat (110663) 250000))⟩,
    ⟨25, 5, true, ((mkRat (147587) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (10017) 15625))⟩,
    ⟨27, 7, false, ((mkRat (726467) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (44123) 125000))⟩,
    ⟨28, 1, false, ((mkRat (488709) 500000))⟩,
    ⟨29, 7, false, ((mkRat (117091) 200000))⟩,
    ⟨30, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨1, 9, true, ((mkRat (375703) 500000))⟩,
    ⟨31, 3, true, ((mkRat (23787) 250000))⟩,
    ⟨32, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨4, 9, false, ((mkRat (881783) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (469251) 1000000))⟩,
    ⟨4, 11, true, ((mkRat (399089) 500000))⟩,
    ⟨5, 0, false, ((mkRat (975423) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (12641) 20000))⟩,
    ⟨33, 6, false, ((mkRat (906939) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (316321) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (88019) 100000))⟩,
    ⟨14, 12, false, ((mkRat (213073) 250000))⟩,
    ⟨16, 7, true, ((mkRat (215259) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (206451) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (456493) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (463691) 1000000))⟩,
    ⟨25, 5, true, ((mkRat (150017) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (640721) 1000000))⟩,
    ⟨28, 1, false, ((mkRat (975423) 1000000))⟩,
    ⟨34, 3, false, ((mkRat (401003) 1000000))⟩,
    ⟨35, 8, true, ((mkRat (1517) 2500))⟩,
    ⟨30, 2, true, ((mkRat (95343) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (70627) 200000))⟩,
    ⟨1, 2, false, ((mkRat (61893) 200000))⟩,
    ⟨1, 9, true, ((mkRat (375927) 500000))⟩,
    ⟨31, 3, true, ((mkRat (95343) 1000000))⟩,
    ⟨32, 10, false, ((mkRat (440873) 500000))⟩,
    ⟨4, 9, false, ((mkRat (881741) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (235061) 500000))⟩,
    ⟨4, 11, true, ((mkRat (80029) 100000))⟩,
    ⟨5, 0, false, ((mkRat (486567) 500000))⟩,
    ⟨7, 1, true, ((mkRat (178531) 500000))⟩,
    ⟨8, 4, false, ((mkRat (631939) 1000000))⟩,
    ⟨33, 6, false, ((mkRat (88397) 100000))⟩,
    ⟨12, 12, true, ((mkRat (158977) 500000))⟩,
    ⟨13, 13, false, ((mkRat (439573) 500000))⟩,
    ⟨14, 12, false, ((mkRat (849991) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (3887) 25000))⟩,
    ⟨16, 7, true, ((mkRat (221331) 1000000))⟩,
    ⟨18, 4, true, ((mkRat (212471) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (46107) 100000))⟩,
    ⟨24, 6, true, ((mkRat (93747) 200000))⟩,
    ⟨26, 5, false, ((mkRat (639171) 1000000))⟩,
    ⟨28, 0, true, ((mkRat (178531) 500000))⟩,
    ⟨28, 1, false, ((mkRat (486567) 500000))⟩,
    ⟨34, 3, false, ((mkRat (200437) 500000))⟩,
    ⟨35, 8, true, ((mkRat (303561) 500000))⟩],
    [((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]⟩⟩

def bittt_node_rmmppppmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (8016600527) 200000000000)),
    .box (0, 3, 6) true ((mkRat (1044535521) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-39605507037) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-23404131233) 100000000000)),
    .box (0, 4, 9) false ((mkRat (8618193401) 250000000000)),
    .box (1, 6, 7) true ((mkRat (1083504297) 25000000000)),
    .box (1, 6, 8) true ((mkRat (-3185931201) 500000000000)),
    .box (3, 5, 8) false ((mkRat (28698995217) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-8541202051) 500000000000)),
    .box (4, 6, 7) true ((mkRat (4297407857) 125000000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (309655615271) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((0, 5, 9), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨9, 0, 1, 5, 6⟩ ((0, 6, 9), true),
    .capacity ⟨(0, 6, 7), [5], 9, ((0, 7, 9), true)⟩ true ((mkRat (161264418097) 250000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (87594352759) 100000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (51187171327) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (486567) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990909712351) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (411928083577) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (477588579077) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (80544395053) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (8538999327) 12500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (355710227743) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (711424978771) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (16603326539) 25000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [35, 23, 4], ⟨areaIndex (0, 6, 7), false, ((mkRat (637857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 4, 7, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (164067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [5, 8, 4, 9, 42], ⟨areaIndex (0, 3, 5), true, ((mkRat (22949) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 44, 22, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (16859) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [19, 45, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (25777) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [20, 5, 25, 3, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (287997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [25, 6, 26, 5, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (135141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 0, 15, 3, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (66677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [47, 3, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (85021) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [20, 3, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (99883) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [21, 48, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (321141) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 46, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (72277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [34, 18, 43, 45, 5, 52], ⟨areaIndex (3, 6, 7), true, ((mkRat (27211) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 4, true⟩, [35, 53, 9, 44, 0, 49, 14], ⟨areaIndex (1, 4, 5), true, ((mkRat (19511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [35, 54, 10, 45, 35], ⟨areaIndex (0, 3, 6), false, ((mkRat (436013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [35, 54, 10, 45, 35], ⟨areaIndex (0, 6, 7), false, ((mkRat (580141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 7), 5, 0, 3, false⟩, [57, 30, 9, 8, 45, 5], ⟨areaIndex (0, 3, 5), true, ((mkRat (132873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [38, 27, 22, 18, 3, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (6867) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [39, 29, 48, 21, 34, 35], ⟨areaIndex (0, 3, 9), false, ((mkRat (52471) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 29, 48, 21, 3, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (39741) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 54, 59], ⟨areaIndex (0, 6, 7), false, ((mkRat (577673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [29, 61, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (86241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 59, 63, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (177073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 7⟩), [5, 8, 59, 9, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (66919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 52, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (135131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 65, 22, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (137471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 67, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (54843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 64, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (47687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (760439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [52, 3, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (93307) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [68, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (435171) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 68, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (147843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 73, 9, 65, 3, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (159511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 73, 9, 65, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (332953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [70, 69, 8, 74, 3, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (67981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [75, 69, 22, 18, 3, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (70661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [75, 69, 22, 18, 40, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (75683) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 77], ⟨areaIndex (0, 4, 6), false, ((mkRat (189147) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 77, 74, 79], ⟨areaIndex (0, 3, 5), true, ((mkRat (68733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 80, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (32231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 77, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (360661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 9, 80, 11, 35], ⟨areaIndex (0, 5, 9), true, ((mkRat (93859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 80, 22, 3, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (35383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 84, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (55501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 82, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (96951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 71, 28, 5, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (17439) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 84], ⟨areaIndex (0, 4, 6), false, ((mkRat (378189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [85, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (86771) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [83, 8, 31], ⟨areaIndex (0, 6, 9), true, ((mkRat (279859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 85, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (148501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 91, 9, 80, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (20629) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 7, 8, false⟩, [60, 24, 90, 84, 87, 25, 32], ⟨areaIndex (6, 7, 8), true, ((mkRat (12269) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [88, 86, 8, 81, 3, 84], ⟨areaIndex (0, 3, 5), true, ((mkRat (2154) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [88, 86, 8, 81, 37, 78], ⟨areaIndex (4, 5, 8), false, ((mkRat (165951) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [92, 86, 22, 18, 3, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (5713) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [92, 86, 22, 18, 40, 95], ⟨areaIndex (4, 6, 8), false, ((mkRat (60449) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 96], ⟨areaIndex (0, 4, 6), false, ((mkRat (151017) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 96, 81, 98], ⟨areaIndex (0, 3, 5), true, ((mkRat (2162) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 99, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (40391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 96, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (180671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 99, 22, 3, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (71449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 102, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (22289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 101, 89], ⟨areaIndex (4, 5, 6), true, ((mkRat (97391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (188753) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [103, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (108353) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 103, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (59489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 107, 9, 99, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (658691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [105, 104, 8, 100, 3, 102], ⟨areaIndex (0, 3, 5), true, ((mkRat (69237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [105, 104, 8, 100, 37, 97], ⟨areaIndex (4, 5, 8), false, ((mkRat (663231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [108, 104, 22, 18, 3, 109], ⟨areaIndex (0, 3, 6), true, ((mkRat (17903) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [108, 104, 22, 18, 40, 110], ⟨areaIndex (4, 6, 8), false, ((mkRat (37761) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 111], ⟨areaIndex (0, 4, 6), false, ((mkRat (377343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 111, 100, 113], ⟨areaIndex (0, 3, 5), true, ((mkRat (34651) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 114, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (16167) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 111, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (361523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 114, 22, 3, 108], ⟨areaIndex (0, 3, 6), true, ((mkRat (143243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 117, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (111557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 116, 106], ⟨areaIndex (4, 5, 6), true, ((mkRat (97529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 117], ⟨areaIndex (0, 4, 6), false, ((mkRat (754667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [118, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (4333) 10000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 118, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (297557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 122, 9, 114, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (164579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [120, 119, 8, 115, 3, 117], ⟨areaIndex (0, 3, 5), true, ((mkRat (138631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [120, 119, 8, 115, 37, 112], ⟨areaIndex (4, 5, 8), false, ((mkRat (66307) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 119, 22, 18, 3, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (4479) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [123, 119, 22, 18, 40, 125], ⟨areaIndex (4, 6, 8), false, ((mkRat (151023) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (377291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 126, 115, 128], ⟨areaIndex (0, 3, 5), true, ((mkRat (27733) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 129, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (80849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 126, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (36157) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 129, 22, 3, 123], ⟨areaIndex (0, 3, 6), true, ((mkRat (143333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 132, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (55793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 131, 121], ⟨areaIndex (4, 5, 6), true, ((mkRat (19513) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 132], ⟨areaIndex (0, 4, 6), false, ((mkRat (754577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [133, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (433271) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 133, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (148793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 137, 9, 129, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (658219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [135, 134, 8, 130, 3, 132], ⟨areaIndex (0, 3, 5), true, ((mkRat (8667) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 2, 3, false⟩, [135, 134, 8, 130, 1, 66, 16], ⟨areaIndex (2, 3, 5), true, ((mkRat (6137) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [135, 134, 8, 130, 37, 127], ⟨areaIndex (4, 5, 8), false, ((mkRat (165757) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [138, 134, 22, 18, 3, 139], ⟨areaIndex (0, 3, 6), true, ((mkRat (28671) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [138, 134, 22, 18, 40, 141], ⟨areaIndex (4, 6, 8), false, ((mkRat (60407) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 142], ⟨areaIndex (0, 4, 6), false, ((mkRat (150911) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 142, 130, 144], ⟨areaIndex (0, 3, 5), true, ((mkRat (138681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 145, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (32341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 142, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (180791) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [18, 145, 22, 3, 138], ⟨areaIndex (0, 3, 6), true, ((mkRat (35839) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 148, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (111593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 147, 136], ⟨areaIndex (4, 5, 6), true, ((mkRat (48787) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [12, 145, 55, 1, 13, 3, 33], ⟨areaIndex (2, 4, 5), true, ((mkRat (13453) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [52, 2, 71, 140, 5, 151, 34], ⟨areaIndex (2, 5, 7), true, ((mkRat (57) 400))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [152, 2, 9], ⟨areaIndex (0, 2, 7), true, ((mkRat (657) 2000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [18, 34, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (377277) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [149, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (27079) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 149, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (297593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 156, 9, 145, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (658193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [154, 150, 8, 146, 3, 148], ⟨areaIndex (0, 3, 5), true, ((mkRat (138683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [154, 150, 8, 146, 37, 143], ⟨areaIndex (4, 5, 8), false, ((mkRat (663017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [157, 150, 22, 18, 3, 158], ⟨areaIndex (0, 3, 6), true, ((mkRat (71681) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [157, 150, 22, 18, 40, 159], ⟨areaIndex (4, 6, 8), false, ((mkRat (18877) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 160], ⟨areaIndex (0, 4, 6), false, ((mkRat (188637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [3, 8, 160, 146, 162], ⟨areaIndex (0, 3, 5), true, ((mkRat (27737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 163, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (161707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 160, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (180793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 160, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (22319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 165, 155], ⟨areaIndex (4, 5, 6), true, ((mkRat (12197) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [166, 35, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (216631) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 166, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (59519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 169, 9, 163, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (658187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 3, false⟩, [162, 167, 8, 164, 3, 160], ⟨areaIndex (0, 3, 5), true, ((mkRat (69343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [162, 167, 8, 164, 37, 161], ⟨areaIndex (4, 5, 8), false, ((mkRat (331507) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [170, 167, 22, 18, 3, 171], ⟨areaIndex (0, 3, 6), true, ((mkRat (35841) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [170, 167, 22, 18, 40, 172], ⟨areaIndex (4, 6, 8), false, ((mkRat (604063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 18, 173], ⟨areaIndex (0, 4, 6), false, ((mkRat (377273) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [3, 9, 171, 71, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (40427) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 10, 173, 71, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (361587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [52, 173, 18, 5, 34], ⟨areaIndex (3, 6, 7), true, ((mkRat (27899) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [18, 8, 22, 177, 168], ⟨areaIndex (4, 5, 6), true, ((mkRat (97577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [151, 2, 176], ⟨areaIndex (0, 2, 4), true, ((mkRat (90583) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [22, 178, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (74399) 250000))⟩⟩,
    ⟨.relation (.contact 0), [180], ⟨areaIndex (0, 1, 3), true, ((mkRat (90583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 8, false⟩, [34, 18, 177, 173, 36, 51], ⟨areaIndex (0, 6, 8), false, ((mkRat (139687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [35, 181, 9, 171, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (433261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 181, 9, 171, 34, 52], ⟨areaIndex (3, 4, 5), false, ((mkRat (131637) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 4, 8, false⟩, [175, 179, 8, 176, 37, 174], ⟨areaIndex (4, 5, 8), false, ((mkRat (663013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, false⟩, [185, 179, 22, 18, 40, 186], ⟨areaIndex (4, 6, 8), false, ((mkRat (302031) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 153 (0, 2, 7) true, [((mkRat (-657) 2000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 5 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 182 (0, 1, 3) false, [((mkRat (-90583) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 28 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 181 (3, 5, 7) false, [((mkRat (-74399) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 178 (3, 6, 7) false, [((mkRat (-27899) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 48 (3, 7, 9) true, [((mkRat (-135141) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 8 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 22 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 184 (0, 3, 5) true, [((mkRat (433261) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 6 (0, 3, 9) true, [((mkRat (-347) 500), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) true, [((mkRat (-279) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (2641) 5000), (mkRat (783) 2500), (mkRat (3049) 10000)), ⟨.record 10, (mkRat (279) 1000)⟩, ⟨.record 93, (mkRat (12269) 125000)⟩, ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 177, (mkRat (361587) 1000000)⟩, ⟨.record 183, (mkRat (139687) 200000)⟩, ⟨.record 51, (mkRat (99883) 500000)⟩, ⟨.record 187, (mkRat (302031) 500000)⟩⟩, true, ⟨.record 175, (mkRat (377273) 500000)⟩⟩, [((mkRat (131400369) 100000000), [3, 7]), ((mkRat (-377273) 500000), [3, 11]), ((mkRat (-131400369) 100000000), [6]), ((mkRat (131400369) 100000000), [6, 11]), ((mkRat (-131400369) 100000000), [7, 10]), ((mkRat (377273) 500000), [10])]⟩,
    ⟨.endpoint 13 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 32 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 26 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (95567) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (186279) 500000))⟩,
    ⟨2, 2, false, ((mkRat (19327) 62500))⟩,
    ⟨2, 9, true, ((mkRat (37601) 50000))⟩,
    ⟨3, 0, true, ((mkRat (90583) 250000))⟩,
    ⟨4, 3, true, ((mkRat (95567) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (440853) 500000))⟩,
    ⟨6, 9, false, ((mkRat (881701) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (470597) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (100089) 125000))⟩,
    ⟨7, 0, false, ((mkRat (486367) 500000))⟩,
    ⟨8, 4, false, ((mkRat (155361) 250000))⟩,
    ⟨9, 6, false, ((mkRat (216347) 250000))⟩,
    ⟨10, 12, false, ((mkRat (165619) 200000))⟩,
    ⟨11, 12, true, ((mkRat (319247) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (5491) 6250))⟩,
    ⟨13, 5, true, ((mkRat (161807) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (11249) 50000))⟩,
    ⟨15, 4, true, ((mkRat (43379) 200000))⟩,
    ⟨16, 5, false, ((mkRat (78179) 125000))⟩,
    ⟨17, 13, true, ((mkRat (724509) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (9427) 20000))⟩,
    ⟨19, 0, true, ((mkRat (186279) 500000))⟩,
    ⟨19, 1, false, ((mkRat (486367) 500000))⟩,
    ⟨20, 3, false, ((mkRat (200363) 500000))⟩,
    ⟨21, 8, true, ((mkRat (607483) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (114847) 200000))⟩,
    ⟨0, 2, true, ((mkRat (47803) 500000))⟩,
    ⟨1, 1, true, ((mkRat (14903) 40000))⟩,
    ⟨2, 2, false, ((mkRat (154491) 500000))⟩,
    ⟨2, 9, true, ((mkRat (752079) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (47803) 500000))⟩,
    ⟨5, 10, false, ((mkRat (440847) 500000))⟩,
    ⟨6, 10, true, ((mkRat (18829) 40000))⟩,
    ⟨6, 11, true, ((mkRat (100119) 125000))⟩,
    ⟨7, 0, false, ((mkRat (3039) 3125))⟩,
    ⟨23, 1, true, ((mkRat (74981) 200000))⟩,
    ⟨8, 4, false, ((mkRat (24857) 40000))⟩,
    ⟨9, 6, false, ((mkRat (862719) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (867257) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (319877) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (43913) 50000))⟩,
    ⟨25, 12, false, ((mkRat (814901) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (4109) 25000))⟩,
    ⟨14, 7, true, ((mkRat (14151) 62500))⟩,
    ⟨15, 4, true, ((mkRat (1367) 6250))⟩,
    ⟨16, 5, false, ((mkRat (625271) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (362291) 500000))⟩,
    ⟨18, 6, true, ((mkRat (29527) 62500))⟩,
    ⟨19, 0, true, ((mkRat (74981) 200000))⟩,
    ⟨19, 1, false, ((mkRat (3039) 3125))⟩,
    ⟨20, 3, false, ((mkRat (4007) 10000))⟩,
    ⟨21, 8, true, ((mkRat (303773) 500000))⟩,
    ⟨0, 2, true, ((mkRat (95631) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (6179) 20000))⟩,
    ⟨2, 9, true, ((mkRat (7521) 10000))⟩,
    ⟨4, 3, true, ((mkRat (95631) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (881689) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (235391) 500000))⟩,
    ⟨7, 0, false, ((mkRat (183447) 200000))⟩,
    ⟨23, 1, true, ((mkRat (77999) 200000))⟩,
    ⟨23, 5, false, ((mkRat (615309) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (19419) 31250))⟩,
    ⟨9, 6, false, ((mkRat (861709) 1000000))⟩,
    ⟨24, 11, true, ((mkRat (867427) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (64041) 200000))⟩,
    ⟨12, 13, false, ((mkRat (219529) 250000))⟩,
    ⟨25, 12, false, ((mkRat (814889) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (82697) 500000))⟩,
    ⟨14, 7, true, ((mkRat (113507) 500000))⟩,
    ⟨15, 4, true, ((mkRat (219447) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (724621) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (236433) 500000))⟩,
    ⟨19, 0, true, ((mkRat (77999) 200000))⟩,
    ⟨19, 1, false, ((mkRat (183447) 200000))⟩,
    ⟨20, 3, false, ((mkRat (400683) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (303793) 500000))⟩],
    [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]⟩⟩

def bittt_node_rmmppppmpStage0Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmmppppmpStage0Facts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmpStage0Facts1 : List SFact := bittt_node_rmmppppmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage0Facts0
theorem bittt_node_rmmppppmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts0 bittt_node_rmmppppmpStage0SignData1 = some bittt_node_rmmppppmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmpStage0Facts2 : List SFact := bittt_node_rmmppppmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage0Facts1
theorem bittt_node_rmmppppmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts1 bittt_node_rmmppppmpStage0SignData2 = some bittt_node_rmmppppmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmpStage0Facts3 : List SFact := bittt_node_rmmppppmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage0Facts2
theorem bittt_node_rmmppppmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts2 bittt_node_rmmppppmpStage0SignData3 = some bittt_node_rmmppppmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmpStage0.signs.drop 24).take 8
def bittt_node_rmmppppmpStage0Facts4 : List SFact := bittt_node_rmmppppmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage0Facts3
theorem bittt_node_rmmppppmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts3 bittt_node_rmmppppmpStage0SignData4 = some bittt_node_rmmppppmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmpStage0SignData5 : List SignStep := (bittt_node_rmmppppmpStage0.signs.drop 32).take 1
def bittt_node_rmmppppmpStage0Facts5 : List SFact := bittt_node_rmmppppmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage0Facts4
theorem bittt_node_rmmppppmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts4 bittt_node_rmmppppmpStage0SignData5 = some bittt_node_rmmppppmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts0 bittt_node_rmmppppmpStage0.signs = some bittt_node_rmmppppmpStage0Facts5 := by
  let chunks := bittt_node_rmmppppmpStage0SignData1 ++ (bittt_node_rmmppppmpStage0SignData2 ++ (bittt_node_rmmppppmpStage0SignData3 ++ (bittt_node_rmmppppmpStage0SignData4 ++ (bittt_node_rmmppppmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts0 steps = some bittt_node_rmmppppmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmpStage0Signs4_checked (bittt_node_rmmppppmpStage0Signs5_checked)))))

theorem bittt_node_rmmppppmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmpStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Seeds_checked : bittt_node_rmmppppmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage0Seeds0_checked, bittt_node_rmmppppmpStage0Seeds1_checked, bittt_node_rmmppppmpStage0Seeds2_checked, bittt_node_rmmppppmpStage0Seeds3_checked, bittt_node_rmmppppmpStage0Seeds4_checked, bittt_node_rmmppppmpStage0Seeds5_checked]

def bittt_node_rmmppppmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (185592530201) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (348738595333) 500000000000))⟩,
    ⟨345, false, ((mkRat (805351) 1000000))⟩,
    ⟨46, false, ((mkRat (805351) 1000000))⟩,
    ⟨357, false, ((mkRat (12801) 20000))⟩,
    ⟨67, false, ((mkRat (12801) 20000))⟩,
    ⟨35, true, ((mkRat (26879) 250000))⟩,
    ⟨45, true, ((mkRat (5067) 40000))⟩,
    ⟨35, true, ((mkRat (7147) 62500))⟩,
    ⟨36, true, ((mkRat (109981) 1000000))⟩,
    ⟨367, true, ((mkRat (96057) 1000000))⟩,
    ⟨347, true, ((mkRat (141037) 500000))⟩,
    ⟨36, true, ((mkRat (59) 500))⟩,
    ⟨39, true, ((mkRat (79783) 250000))⟩,
    ⟨379, true, ((mkRat (97867) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨47, true, ((mkRat (147041) 500000))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨46, true, ((mkRat (12507) 40000))⟩,
    ⟨347, true, ((mkRat (283867) 1000000))⟩,
    ⟨357, true, ((mkRat (282057) 1000000))⟩,
    ⟨367, true, ((mkRat (98893) 1000000))⟩,
    ⟨145, true, ((mkRat (6043) 62500))⟩,
    ⟨345, false, ((mkRat (70321) 100000))⟩,
    ⟨67, false, ((mkRat (609157) 1000000))⟩,
    ⟨35, true, ((mkRat (1937) 15625))⟩,
    ⟨36, true, ((mkRat (31807) 250000))⟩,
    ⟨468, false, ((mkRat (123737) 200000))⟩,
    ⟨357, false, ((mkRat (304541) 500000))⟩,
    ⟨67, false, ((mkRat (599929) 1000000))⟩,
    ⟨46, true, ((mkRat (6567) 20000))⟩,
    ⟨35, true, ((mkRat (25461) 200000))⟩,
    ⟨36, true, ((mkRat (127669) 1000000))⟩,
    ⟨367, true, ((mkRat (50831) 500000))⟩,
    ⟨39, true, ((mkRat (338353) 1000000))⟩,
    ⟨379, true, ((mkRat (24931) 250000))⟩,
    ⟨46, false, ((mkRat (385341) 500000))⟩,
    ⟨47, true, ((mkRat (2367) 8000))⟩,
    ⟨347, true, ((mkRat (71431) 250000))⟩,
    ⟨357, true, ((mkRat (143831) 500000))⟩,
    ⟨367, true, ((mkRat (101901) 1000000))⟩,
    ⟨45, true, ((mkRat (2799) 20000))⟩,
    ⟨345, false, ((mkRat (682927) 1000000))⟩,
    ⟨67, false, ((mkRat (1864) 3125))⟩,
    ⟨458, false, ((mkRat (172177) 250000))⟩,
    ⟨35, true, ((mkRat (12811) 100000))⟩,
    ⟨36, true, ((mkRat (131571) 1000000))⟩,
    ⟨468, false, ((mkRat (614607) 1000000))⟩,
    ⟨357, false, ((mkRat (30247) 50000))⟩,
    ⟨67, false, ((mkRat (296289) 500000))⟩,
    ⟨46, true, ((mkRat (330181) 1000000))⟩,
    ⟨35, true, ((mkRat (64783) 500000))⟩,
    ⟨36, true, ((mkRat (131769) 1000000))⟩,
    ⟨367, true, ((mkRat (103083) 1000000))⟩,
    ⟨39, true, ((mkRat (341433) 1000000))⟩,
    ⟨379, true, ((mkRat (100021) 1000000))⟩,
    ⟨46, false, ((mkRat (383291) 500000))⟩,
    ⟨47, true, ((mkRat (74433) 250000))⟩,
    ⟨347, true, ((mkRat (286021) 1000000))⟩,
    ⟨357, true, ((mkRat (289083) 1000000))⟩,
    ⟨367, true, ((mkRat (51561) 500000))⟩,
    ⟨45, true, ((mkRat (141051) 1000000))⟩,
    ⟨345, false, ((mkRat (135877) 200000))⟩,
    ⟨67, false, ((mkRat (591159) 1000000))⟩,
    ⟨458, false, ((mkRat (343463) 500000))⟩,
    ⟨35, true, ((mkRat (32477) 250000))⟩,
    ⟨36, true, ((mkRat (132503) 1000000))⟩,
    ⟨468, false, ((mkRat (153459) 250000))⟩,
    ⟨357, false, ((mkRat (301571) 500000))⟩,
    ⟨67, false, ((mkRat (23617) 40000))⟩,
    ⟨46, true, ((mkRat (330813) 1000000))⟩,
    ⟨35, true, ((mkRat (26037) 200000))⟩,
    ⟨36, true, ((mkRat (132541) 1000000))⟩,
    ⟨367, true, ((mkRat (20669) 200000))⟩,
    ⟨39, true, ((mkRat (342617) 1000000))⟩,
    ⟨379, true, ((mkRat (12517) 125000))⟩,
    ⟨46, false, ((mkRat (76581) 100000))⟩,
    ⟨47, true, ((mkRat (298029) 1000000))⟩,
    ⟨347, true, ((mkRat (35767) 125000))⟩,
    ⟨357, true, ((mkRat (57869) 200000))⟩,
    ⟨367, true, ((mkRat (323) 3125))⟩,
    ⟨45, true, ((mkRat (141321) 1000000))⟩,
    ⟨345, false, ((mkRat (67841) 100000))⟩,
    ⟨67, false, ((mkRat (590149) 1000000))⟩,
    ⟨458, false, ((mkRat (686569) 1000000))⟩,
    ⟨35, true, ((mkRat (32563) 250000))⟩,
    ⟨36, true, ((mkRat (6637) 50000))⟩,
    ⟨468, false, ((mkRat (613641) 1000000))⟩,
    ⟨357, false, ((mkRat (301399) 500000))⟩,
    ⟨67, false, ((mkRat (11799) 20000))⟩,
    ⟨46, true, ((mkRat (165473) 500000))⟩,
    ⟨35, true, ((mkRat (130327) 1000000))⟩,
    ⟨234, true, ((mkRat (63283) 500000))⟩,
    ⟨36, true, ((mkRat (132751) 1000000))⟩,
    ⟨367, true, ((mkRat (103421) 1000000))⟩,
    ⟨39, true, ((mkRat (342861) 1000000))⟩,
    ⟨379, true, ((mkRat (100159) 1000000))⟩,
    ⟨46, false, ((mkRat (957) 1250))⟩,
    ⟨47, true, ((mkRat (9317) 31250))⟩,
    ⟨347, true, ((mkRat (286159) 1000000))⟩,
    ⟨357, true, ((mkRat (289421) 1000000))⟩,
    ⟨367, true, ((mkRat (1616) 15625))⟩,
    ⟨45, true, ((mkRat (14139) 100000))⟩,
    ⟨345, false, ((mkRat (339093) 500000))⟩,
    ⟨67, false, ((mkRat (4719) 8000))⟩,
    ⟨235, true, ((mkRat (97077) 1000000))⟩,
    ⟨458, false, ((mkRat (27459) 40000))⟩,
    ⟨35, true, ((mkRat (26069) 200000))⟩,
    ⟨36, true, ((mkRat (132797) 1000000))⟩,
    ⟨468, false, ((mkRat (306797) 500000))⟩,
    ⟨357, false, ((mkRat (120541) 200000))⟩,
    ⟨67, false, ((mkRat (589829) 1000000))⟩,
    ⟨46, true, ((mkRat (66197) 200000))⟩,
    ⟨35, true, ((mkRat (130363) 1000000))⟩,
    ⟨36, true, ((mkRat (132799) 1000000))⟩,
    ⟨367, true, ((mkRat (51719) 500000))⟩,
    ⟨39, true, ((mkRat (13717) 40000))⟩,
    ⟨379, true, ((mkRat (20033) 200000))⟩,
    ⟨135, true, ((mkRat (103391) 1000000))⟩,
    ⟨46, false, ((mkRat (47847) 62500))⟩,
    ⟨47, true, ((mkRat (298167) 1000000))⟩,
    ⟨347, true, ((mkRat (57233) 200000))⟩,
    ⟨357, true, ((mkRat (144719) 500000))⟩,
    ⟨367, true, ((mkRat (103439) 1000000))⟩,
    ⟨45, true, ((mkRat (141407) 1000000))⟩,
    ⟨345, false, ((mkRat (67813) 100000))⟩,
    ⟨67, false, ((mkRat (147453) 250000))⟩,
    ⟨468, true, ((mkRat (163499) 1000000))⟩,
    ⟨458, false, ((mkRat (686453) 1000000))⟩,
    ⟨35, true, ((mkRat (130367) 1000000))⟩,
    ⟨36, true, ((mkRat (132811) 1000000))⟩,
    ⟨468, false, ((mkRat (613583) 1000000))⟩,
    ⟨357, false, ((mkRat (602683) 1000000))⟩,
    ⟨67, false, ((mkRat (2949) 5000))⟩,
    ⟨46, true, ((mkRat (165497) 500000))⟩,
    ⟨35, true, ((mkRat (32593) 250000))⟩,
    ⟨234, true, ((mkRat (126569) 1000000))⟩,
    ⟨36, true, ((mkRat (33203) 250000))⟩,
    ⟨367, true, ((mkRat (51721) 500000))⟩,
    ⟨39, true, ((mkRat (342941) 1000000))⟩,
    ⟨379, true, ((mkRat (100167) 1000000))⟩,
    ⟨46, false, ((mkRat (765539) 1000000))⟩,
    ⟨47, true, ((mkRat (298173) 1000000))⟩,
    ⟨347, true, ((mkRat (286167) 1000000))⟩,
    ⟨357, true, ((mkRat (144721) 500000))⟩,
    ⟨367, true, ((mkRat (103443) 1000000))⟩,
    ⟨45, true, ((mkRat (141411) 1000000))⟩,
    ⟨345, false, ((mkRat (169529) 250000))⟩,
    ⟨36, false, ((mkRat (443607) 1000000))⟩,
    ⟨67, false, ((mkRat (117959) 200000))⟩,
    ⟨235, true, ((mkRat (48539) 500000))⟩,
    ⟨458, false, ((mkRat (42903) 62500))⟩,
    ⟨35, true, ((mkRat (130373) 1000000))⟩,
    ⟨36, true, ((mkRat (26563) 200000))⟩,
    ⟨468, false, ((mkRat (30679) 50000))⟩,
    ⟨46, false, ((mkRat (23923) 31250))⟩,
    ⟨357, false, ((mkRat (602677) 1000000))⟩,
    ⟨67, false, ((mkRat (18431) 31250))⟩,
    ⟨357, true, ((mkRat (289443) 1000000))⟩,
    ⟨46, true, ((mkRat (330997) 1000000))⟩,
    ⟨35, true, ((mkRat (65187) 500000))⟩,
    ⟨39, true, ((mkRat (68589) 200000))⟩,
    ⟨78, true, ((mkRat (128913) 1000000))⟩,
    ⟨245, true, ((mkRat (6191) 62500))⟩,
    ⟨47, true, ((mkRat (11927) 40000))⟩,
    ⟨35, false, ((mkRat (443607) 1000000))⟩,
    ⟨68, false, ((mkRat (180693) 250000))⟩,
    ⟨678, true, ((mkRat (96369) 1000000))⟩,
    ⟨45, true, ((mkRat (35353) 250000))⟩,
    ⟨345, false, ((mkRat (678113) 1000000))⟩,
    ⟨458, false, ((mkRat (343223) 500000))⟩,
    ⟨468, false, ((mkRat (613579) 1000000))⟩,
    ⟨24, true, ((mkRat (83367) 250000))⟩,
    ⟨257, true, ((mkRat (125389) 1000000))⟩,
    ⟨467, true, ((mkRat (181321) 1000000))⟩,
    ⟨27, true, ((mkRat (311389) 1000000))⟩,
    ⟨13, true, ((mkRat (83367) 250000))⟩]
theorem bittt_node_rmmppppmpStage0Records_eq : bittt_node_rmmppppmpStage0Records = bittt_node_rmmppppmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmpStage0Area0_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area1_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area2_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area3_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area4_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area5_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area6_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area7_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area8_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area9_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area10_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area11_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area12_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area13_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area14_checked :
    bittt_node_rmmppppmpStage0.area.checkSlice .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records (168,7) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Area_checked :
    bittt_node_rmmppppmpStage0.area.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 7)] bittt_node_rmmppppmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage0Area0_checked, bittt_node_rmmppppmpStage0Area1_checked, bittt_node_rmmppppmpStage0Area2_checked, bittt_node_rmmppppmpStage0Area3_checked, bittt_node_rmmppppmpStage0Area4_checked, bittt_node_rmmppppmpStage0Area5_checked, bittt_node_rmmppppmpStage0Area6_checked, bittt_node_rmmppppmpStage0Area7_checked, bittt_node_rmmppppmpStage0Area8_checked, bittt_node_rmmppppmpStage0Area9_checked, bittt_node_rmmppppmpStage0Area10_checked, bittt_node_rmmppppmpStage0Area11_checked, bittt_node_rmmppppmpStage0Area12_checked, bittt_node_rmmppppmpStage0Area13_checked, bittt_node_rmmppppmpStage0Area14_checked]

theorem bittt_node_rmmppppmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmpStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Factors_checked : bittt_node_rmmppppmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage0Factors0_checked, bittt_node_rmmppppmpStage0Factors1_checked, bittt_node_rmmppppmpStage0Factors2_checked, bittt_node_rmmppppmpStage0Factors3_checked, bittt_node_rmmppppmpStage0Factors4_checked]

def bittt_node_rmmppppmpStage0CutData1 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmpStage0CutBox1 : Box := [((mkRat (83367) 250000), 1), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0CutData1 = some bittt_node_rmmppppmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData2 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmpStage0CutBox2 : Box := [((mkRat (83367) 250000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (23787) 250000), (mkRat (655111) 1000000)), ((mkRat (116171) 1000000), (mkRat (791419) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (851499) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox1 bittt_node_rmmppppmpStage0CutData2 = some bittt_node_rmmppppmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData3 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmpStage0CutBox3 : Box := [((mkRat (83367) 250000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (23787) 250000), (mkRat (633227) 1000000)), ((mkRat (116171) 1000000), (mkRat (791419) 1000000)), ((mkRat (57089) 200000), (mkRat (907) 1000)), ((mkRat (132989) 1000000), (mkRat (396409) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (54567) 62500)), ((mkRat (322463) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmppppmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox2 bittt_node_rmmppppmpStage0CutData3 = some bittt_node_rmmppppmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData4 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmpStage0CutBox4 : Box := [((mkRat (83367) 250000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (30449) 200000), (mkRat (633227) 1000000)), ((mkRat (58243) 500000), (mkRat (791419) 1000000)), ((mkRat (57089) 200000), (mkRat (907) 1000)), ((mkRat (46197) 250000), (mkRat (396409) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (867651) 1000000)), ((mkRat (322463) 1000000), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox3 bittt_node_rmmppppmpStage0CutData4 = some bittt_node_rmmppppmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData5 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmpStage0CutBox5 : Box := [((mkRat (83367) 250000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46273) 250000), (mkRat (633227) 1000000)), ((mkRat (58243) 500000), (mkRat (750839) 1000000)), ((mkRat (174091) 500000), (mkRat (907) 1000)), ((mkRat (46197) 250000), (mkRat (396409) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (867651) 1000000)), ((mkRat (372089) 1000000), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox4 bittt_node_rmmppppmpStage0CutData5 = some bittt_node_rmmppppmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData6 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmpStage0CutBox6 : Box := [((mkRat (83367) 250000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46273) 250000), (mkRat (633227) 1000000)), ((mkRat (147587) 1000000), (mkRat (10017) 15625)), ((mkRat (110663) 250000), (mkRat (907) 1000)), ((mkRat (46197) 250000), (mkRat (383467) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (867651) 1000000)), ((mkRat (27449) 62500), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox5 bittt_node_rmmppppmpStage0CutData6 = some bittt_node_rmmppppmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData7 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmpStage0CutBox7 : Box := [((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (46273) 250000), (mkRat (633227) 1000000)), ((mkRat (147587) 1000000), (mkRat (10017) 15625)), ((mkRat (110663) 250000), (mkRat (907) 1000)), ((mkRat (46197) 250000), (mkRat (117091) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (465163) 1000000), (mkRat (441077) 500000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (867651) 1000000)), ((mkRat (27449) 62500), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox6 bittt_node_rmmppppmpStage0CutData7 = some bittt_node_rmmppppmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData8 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmpStage0CutBox8 : Box := [((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (46273) 250000), (mkRat (633227) 1000000)), ((mkRat (147587) 1000000), (mkRat (10017) 15625)), ((mkRat (110663) 250000), (mkRat (907) 1000)), ((mkRat (46197) 250000), (mkRat (117091) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (39791) 50000), 1), ((mkRat (156691) 500000), (mkRat (867651) 1000000)), ((mkRat (27449) 62500), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox7 bittt_node_rmmppppmpStage0CutData8 = some bittt_node_rmmppppmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData9 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmpStage0CutBox9 : Box := [((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (46273) 250000), (mkRat (12641) 20000)), ((mkRat (147587) 1000000), (mkRat (10017) 15625)), ((mkRat (110663) 250000), (mkRat (906939) 1000000)), ((mkRat (46197) 250000), (mkRat (117091) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (399089) 500000), 1), ((mkRat (316321) 1000000), (mkRat (867651) 1000000)), ((mkRat (27449) 62500), (mkRat (440803) 500000))]
theorem bittt_node_rmmppppmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox8 bittt_node_rmmppppmpStage0CutData9 = some bittt_node_rmmppppmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData10 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmpStage0CutBox10 : Box := [((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (44123) 125000), (mkRat (488709) 500000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (206451) 1000000), (mkRat (12641) 20000)), ((mkRat (147587) 1000000), (mkRat (10017) 15625)), ((mkRat (110663) 250000), (mkRat (906939) 1000000)), ((mkRat (215259) 1000000), (mkRat (117091) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (399089) 500000), 1), ((mkRat (316321) 1000000), (mkRat (213073) 250000)), ((mkRat (456493) 1000000), (mkRat (88019) 100000))]
theorem bittt_node_rmmppppmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox9 bittt_node_rmmppppmpStage0CutData10 = some bittt_node_rmmppppmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData11 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmpStage0CutBox11 : Box := [((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (23787) 250000), (mkRat (311863) 1000000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (206451) 1000000), (mkRat (12641) 20000)), ((mkRat (150017) 1000000), (mkRat (640721) 1000000)), ((mkRat (463691) 1000000), (mkRat (906939) 1000000)), ((mkRat (215259) 1000000), (mkRat (117091) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (375703) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (399089) 500000), 1), ((mkRat (316321) 1000000), (mkRat (213073) 250000)), ((mkRat (456493) 1000000), (mkRat (88019) 100000))]
theorem bittt_node_rmmppppmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox10 bittt_node_rmmppppmpStage0CutData11 = some bittt_node_rmmppppmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData12 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmpStage0CutBox12 : Box := [((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (70627) 200000), (mkRat (975423) 1000000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (23787) 250000), (mkRat (401003) 1000000)), ((mkRat (206451) 1000000), (mkRat (12641) 20000)), ((mkRat (150017) 1000000), (mkRat (640721) 1000000)), ((mkRat (463691) 1000000), (mkRat (906939) 1000000)), ((mkRat (215259) 1000000), (mkRat (117091) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (375927) 500000), (mkRat (881783) 1000000)), ((mkRat (469251) 1000000), (mkRat (110229) 125000)), ((mkRat (399089) 500000), 1), ((mkRat (316321) 1000000), (mkRat (213073) 250000)), ((mkRat (456493) 1000000), (mkRat (88019) 100000))]
theorem bittt_node_rmmppppmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox11 bittt_node_rmmppppmpStage0CutData12 = some bittt_node_rmmppppmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData13 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmpStage0CutBox13 : Box := [((mkRat (44123) 125000), (mkRat (975423) 1000000)), ((mkRat (70627) 200000), (mkRat (975423) 1000000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (401003) 1000000)), ((mkRat (206451) 1000000), (mkRat (12641) 20000)), ((mkRat (150017) 1000000), (mkRat (640721) 1000000)), ((mkRat (463691) 1000000), (mkRat (906939) 1000000)), ((mkRat (215259) 1000000), (mkRat (117091) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (316321) 1000000), (mkRat (213073) 250000)), ((mkRat (456493) 1000000), (mkRat (88019) 100000))]
theorem bittt_node_rmmppppmpStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox12 bittt_node_rmmppppmpStage0CutData13 = some bittt_node_rmmppppmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData14 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmpStage0CutBox14 : Box := [((mkRat (44123) 125000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (975423) 1000000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (401003) 1000000)), ((mkRat (206451) 1000000), (mkRat (631939) 1000000)), ((mkRat (150017) 1000000), (mkRat (640721) 1000000)), ((mkRat (463691) 1000000), (mkRat (88397) 100000)), ((mkRat (215259) 1000000), (mkRat (117091) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (213073) 250000)), ((mkRat (456493) 1000000), (mkRat (88019) 100000))]
theorem bittt_node_rmmppppmpStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox13 bittt_node_rmmppppmpStage0CutData14 = some bittt_node_rmmppppmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData15 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmpStage0CutBox15 : Box := [((mkRat (44123) 125000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (975423) 1000000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (401003) 1000000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (640721) 1000000)), ((mkRat (463691) 1000000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (456493) 1000000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox14 bittt_node_rmmppppmpStage0CutData15 = some bittt_node_rmmppppmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData16 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmpStage0CutBox16 : Box := [((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (401003) 1000000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (1517) 2500), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox15 bittt_node_rmmppppmpStage0CutData16 = some bittt_node_rmmppppmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmpStage0CutData17 : List Cut := (bittt_node_rmmppppmpStage0.coordinate.updates.drop 80).take 2
def bittt_node_rmmppppmpStage0CutBox17 : Box := [((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0CutBox16 bittt_node_rmmppppmpStage0CutData17 = some bittt_node_rmmppppmpStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0.coordinate.updates = some bittt_node_rmmppppmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmpStage0CutData1 ++ (bittt_node_rmmppppmpStage0CutData2 ++ (bittt_node_rmmppppmpStage0CutData3 ++ (bittt_node_rmmppppmpStage0CutData4 ++ (bittt_node_rmmppppmpStage0CutData5 ++ (bittt_node_rmmppppmpStage0CutData6 ++ (bittt_node_rmmppppmpStage0CutData7 ++ (bittt_node_rmmppppmpStage0CutData8 ++ (bittt_node_rmmppppmpStage0CutData9 ++ (bittt_node_rmmppppmpStage0CutData10 ++ (bittt_node_rmmppppmpStage0CutData11 ++ (bittt_node_rmmppppmpStage0CutData12 ++ (bittt_node_rmmppppmpStage0CutData13 ++ (bittt_node_rmmppppmpStage0CutData14 ++ (bittt_node_rmmppppmpStage0CutData15 ++ (bittt_node_rmmppppmpStage0CutData16 ++ (bittt_node_rmmppppmpStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmpStage0CutBox17 = bittt_node_rmmppppmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0Input updates = some bittt_node_rmmppppmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmpStage0Cut16_checked (bittt_node_rmmppppmpStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmpStage0Coordinate_checked :
    bittt_node_rmmppppmpStage0.coordinate.check .bittt bittt_node_rmmppppmpStage0Input bittt_node_rmmppppmpStage0Facts5 bittt_node_rmmppppmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmpStage0Factors_checked bittt_node_rmmppppmpStage0Cuts_checked

theorem bittt_node_rmmppppmpStage0_checked : bittt_node_rmmppppmpStage0.check .bittt bittt_node_rmmppppmpStage0Input (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmpStage0Signs_checked bittt_node_rmmppppmpStage0Area_checked (bittt_node_rmmppppmpStage0Records_eq ▸ bittt_node_rmmppppmpStage0Coordinate_checked)

def bittt_node_rmmppppmpStage1Input : Box := [((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (178531) 500000), (mkRat (486567) 500000)), ((mkRat (95343) 1000000), (mkRat (61893) 200000)), ((mkRat (95343) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (375927) 500000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]

def bittt_node_rmmppppmpStage1Facts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmppppmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmpStage1Facts1 : List SFact := bittt_node_rmmppppmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage1Facts0
theorem bittt_node_rmmppppmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts0 bittt_node_rmmppppmpStage1SignData1 = some bittt_node_rmmppppmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmpStage1Facts2 : List SFact := bittt_node_rmmppppmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage1Facts1
theorem bittt_node_rmmppppmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts1 bittt_node_rmmppppmpStage1SignData2 = some bittt_node_rmmppppmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmpStage1Facts3 : List SFact := bittt_node_rmmppppmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage1Facts2
theorem bittt_node_rmmppppmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts2 bittt_node_rmmppppmpStage1SignData3 = some bittt_node_rmmppppmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmpStage1Facts4 : List SFact := bittt_node_rmmppppmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage1Facts3
theorem bittt_node_rmmppppmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts3 bittt_node_rmmppppmpStage1SignData4 = some bittt_node_rmmppppmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmpStage1.signs.drop 32).take 7
def bittt_node_rmmppppmpStage1Facts5 : List SFact := bittt_node_rmmppppmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmpStage1Facts4
theorem bittt_node_rmmppppmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts4 bittt_node_rmmppppmpStage1SignData5 = some bittt_node_rmmppppmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts0 bittt_node_rmmppppmpStage1.signs = some bittt_node_rmmppppmpStage1Facts5 := by
  let chunks := bittt_node_rmmppppmpStage1SignData1 ++ (bittt_node_rmmppppmpStage1SignData2 ++ (bittt_node_rmmppppmpStage1SignData3 ++ (bittt_node_rmmppppmpStage1SignData4 ++ (bittt_node_rmmppppmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts0 steps = some bittt_node_rmmppppmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmpStage1Signs4_checked (bittt_node_rmmppppmpStage1Signs5_checked)))))

theorem bittt_node_rmmppppmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmpStage1.area.seeds (40,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Seeds_checked : bittt_node_rmmppppmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage1Seeds0_checked, bittt_node_rmmppppmpStage1Seeds1_checked, bittt_node_rmmppppmpStage1Seeds2_checked, bittt_node_rmmppppmpStage1Seeds3_checked, bittt_node_rmmppppmpStage1Seeds4_checked, bittt_node_rmmppppmpStage1Seeds5_checked]

def bittt_node_rmmppppmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (87594352759) 100000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (51187171327) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (486567) 500000))⟩,
    ⟨34, false, ((mkRat (990909712351) 1000000000000))⟩,
    ⟨37, false, ((mkRat (411928083577) 500000000000))⟩,
    ⟨38, false, ((mkRat (477588579077) 500000000000))⟩,
    ⟨48, false, ((mkRat (80544395053) 100000000000))⟩,
    ⟨345, false, ((mkRat (8538999327) 12500000000))⟩,
    ⟨347, false, ((mkRat (355710227743) 500000000000))⟩,
    ⟨348, false, ((mkRat (711424978771) 1000000000000))⟩,
    ⟨458, false, ((mkRat (16603326539) 25000000000))⟩,
    ⟨67, false, ((mkRat (637857) 1000000))⟩,
    ⟨46, true, ((mkRat (164067) 500000))⟩,
    ⟨35, true, ((mkRat (22949) 200000))⟩,
    ⟨36, true, ((mkRat (16859) 125000))⟩,
    ⟨367, true, ((mkRat (25777) 250000))⟩,
    ⟨347, true, ((mkRat (287997) 1000000))⟩,
    ⟨379, true, ((mkRat (135141) 1000000))⟩,
    ⟨134, true, ((mkRat (66677) 500000))⟩,
    ⟨47, true, ((mkRat (85021) 250000))⟩,
    ⟨48, true, ((mkRat (99883) 500000))⟩,
    ⟨347, true, ((mkRat (321141) 1000000))⟩,
    ⟨357, true, ((mkRat (72277) 250000))⟩,
    ⟨367, true, ((mkRat (27211) 250000))⟩,
    ⟨145, true, ((mkRat (19511) 200000))⟩,
    ⟨36, false, ((mkRat (436013) 1000000))⟩,
    ⟨67, false, ((mkRat (580141) 1000000))⟩,
    ⟨35, true, ((mkRat (132873) 1000000))⟩,
    ⟨36, true, ((mkRat (6867) 50000))⟩,
    ⟨39, false, ((mkRat (52471) 62500))⟩,
    ⟨49, true, ((mkRat (39741) 250000))⟩,
    ⟨67, false, ((mkRat (577673) 1000000))⟩,
    ⟨47, true, ((mkRat (86241) 250000))⟩,
    ⟨46, true, ((mkRat (177073) 500000))⟩,
    ⟨35, true, ((mkRat (66919) 500000))⟩,
    ⟨234, true, ((mkRat (135131) 1000000))⟩,
    ⟨36, true, ((mkRat (137471) 1000000))⟩,
    ⟨367, true, ((mkRat (54843) 500000))⟩,
    ⟨456, true, ((mkRat (47687) 500000))⟩,
    ⟨46, false, ((mkRat (760439) 1000000))⟩,
    ⟨47, true, ((mkRat (93307) 250000))⟩,
    ⟨36, false, ((mkRat (435171) 1000000))⟩,
    ⟨357, true, ((mkRat (147843) 500000))⟩,
    ⟨45, true, ((mkRat (159511) 1000000))⟩,
    ⟨345, false, ((mkRat (332953) 500000))⟩,
    ⟨35, true, ((mkRat (67981) 500000))⟩,
    ⟨36, true, ((mkRat (70661) 500000))⟩,
    ⟨468, false, ((mkRat (75683) 125000))⟩,
    ⟨46, false, ((mkRat (189147) 250000))⟩,
    ⟨35, true, ((mkRat (68733) 500000))⟩,
    ⟨45, true, ((mkRat (32231) 200000))⟩,
    ⟨46, true, ((mkRat (360661) 1000000))⟩,
    ⟨59, true, ((mkRat (93859) 1000000))⟩,
    ⟨36, true, ((mkRat (35383) 250000))⟩,
    ⟨367, true, ((mkRat (55501) 500000))⟩,
    ⟨456, true, ((mkRat (96951) 1000000))⟩,
    ⟨78, true, ((mkRat (17439) 125000))⟩,
    ⟨46, false, ((mkRat (378189) 500000))⟩,
    ⟨36, false, ((mkRat (86771) 200000))⟩,
    ⟨69, true, ((mkRat (279859) 1000000))⟩,
    ⟨357, true, ((mkRat (148501) 500000))⟩,
    ⟨345, false, ((mkRat (20629) 31250))⟩,
    ⟨678, true, ((mkRat (12269) 125000))⟩,
    ⟨35, true, ((mkRat (2154) 15625))⟩,
    ⟨458, false, ((mkRat (165951) 250000))⟩,
    ⟨36, true, ((mkRat (5713) 40000))⟩,
    ⟨468, false, ((mkRat (60449) 100000))⟩,
    ⟨46, false, ((mkRat (151017) 200000))⟩,
    ⟨35, true, ((mkRat (2162) 15625))⟩,
    ⟨45, true, ((mkRat (40391) 250000))⟩,
    ⟨46, true, ((mkRat (180671) 500000))⟩,
    ⟨36, true, ((mkRat (71449) 500000))⟩,
    ⟨367, true, ((mkRat (22289) 200000))⟩,
    ⟨456, true, ((mkRat (97391) 1000000))⟩,
    ⟨46, false, ((mkRat (188753) 250000))⟩,
    ⟨36, false, ((mkRat (108353) 250000))⟩,
    ⟨357, true, ((mkRat (59489) 200000))⟩,
    ⟨345, false, ((mkRat (658691) 1000000))⟩,
    ⟨35, true, ((mkRat (69237) 500000))⟩,
    ⟨458, false, ((mkRat (663231) 1000000))⟩,
    ⟨36, true, ((mkRat (17903) 125000))⟩,
    ⟨468, false, ((mkRat (37761) 62500))⟩,
    ⟨46, false, ((mkRat (377343) 500000))⟩,
    ⟨35, true, ((mkRat (34651) 250000))⟩,
    ⟨45, true, ((mkRat (16167) 100000))⟩,
    ⟨46, true, ((mkRat (361523) 1000000))⟩,
    ⟨36, true, ((mkRat (143243) 1000000))⟩,
    ⟨367, true, ((mkRat (111557) 1000000))⟩,
    ⟨456, true, ((mkRat (97529) 1000000))⟩,
    ⟨46, false, ((mkRat (754667) 1000000))⟩,
    ⟨36, false, ((mkRat (4333) 10000))⟩,
    ⟨357, true, ((mkRat (297557) 1000000))⟩,
    ⟨345, false, ((mkRat (164579) 250000))⟩,
    ⟨35, true, ((mkRat (138631) 1000000))⟩,
    ⟨458, false, ((mkRat (66307) 100000))⟩,
    ⟨36, true, ((mkRat (4479) 31250))⟩,
    ⟨468, false, ((mkRat (151023) 250000))⟩,
    ⟨46, false, ((mkRat (377291) 500000))⟩,
    ⟨35, true, ((mkRat (27733) 200000))⟩,
    ⟨45, true, ((mkRat (80849) 500000))⟩,
    ⟨46, true, ((mkRat (36157) 100000))⟩,
    ⟨36, true, ((mkRat (143333) 1000000))⟩,
    ⟨367, true, ((mkRat (55793) 500000))⟩,
    ⟨456, true, ((mkRat (19513) 200000))⟩,
    ⟨46, false, ((mkRat (754577) 1000000))⟩,
    ⟨36, false, ((mkRat (433271) 1000000))⟩,
    ⟨357, true, ((mkRat (148793) 500000))⟩,
    ⟨345, false, ((mkRat (658219) 1000000))⟩,
    ⟨35, true, ((mkRat (8667) 62500))⟩,
    ⟨235, true, ((mkRat (6137) 62500))⟩,
    ⟨458, false, ((mkRat (165757) 250000))⟩,
    ⟨36, true, ((mkRat (28671) 200000))⟩,
    ⟨468, false, ((mkRat (60407) 100000))⟩,
    ⟨46, false, ((mkRat (150911) 200000))⟩,
    ⟨35, true, ((mkRat (138681) 1000000))⟩,
    ⟨45, true, ((mkRat (32341) 200000))⟩,
    ⟨46, true, ((mkRat (180791) 500000))⟩,
    ⟨36, true, ((mkRat (35839) 250000))⟩,
    ⟨367, true, ((mkRat (111593) 1000000))⟩,
    ⟨456, true, ((mkRat (48787) 500000))⟩,
    ⟨245, true, ((mkRat (13453) 125000))⟩,
    ⟨257, true, ((mkRat (57) 400))⟩,
    ⟨27, true, ((mkRat (657) 2000))⟩,
    ⟨46, false, ((mkRat (377277) 500000))⟩,
    ⟨36, false, ((mkRat (27079) 62500))⟩,
    ⟨357, true, ((mkRat (297593) 1000000))⟩,
    ⟨345, false, ((mkRat (658193) 1000000))⟩,
    ⟨35, true, ((mkRat (138683) 1000000))⟩,
    ⟨458, false, ((mkRat (663017) 1000000))⟩,
    ⟨36, true, ((mkRat (71681) 500000))⟩,
    ⟨468, false, ((mkRat (18877) 31250))⟩,
    ⟨46, false, ((mkRat (188637) 250000))⟩,
    ⟨35, true, ((mkRat (27737) 200000))⟩,
    ⟨45, true, ((mkRat (161707) 1000000))⟩,
    ⟨46, true, ((mkRat (180793) 500000))⟩,
    ⟨367, true, ((mkRat (22319) 200000))⟩,
    ⟨456, true, ((mkRat (12197) 125000))⟩,
    ⟨36, false, ((mkRat (216631) 500000))⟩,
    ⟨357, true, ((mkRat (59519) 200000))⟩,
    ⟨345, false, ((mkRat (658187) 1000000))⟩,
    ⟨35, true, ((mkRat (69343) 500000))⟩,
    ⟨458, false, ((mkRat (331507) 500000))⟩,
    ⟨36, true, ((mkRat (35841) 250000))⟩,
    ⟨468, false, ((mkRat (604063) 1000000))⟩,
    ⟨46, false, ((mkRat (377273) 500000))⟩,
    ⟨45, true, ((mkRat (40427) 250000))⟩,
    ⟨46, true, ((mkRat (361587) 1000000))⟩,
    ⟨367, true, ((mkRat (27899) 250000))⟩,
    ⟨456, true, ((mkRat (97577) 1000000))⟩,
    ⟨24, true, ((mkRat (90583) 250000))⟩,
    ⟨357, true, ((mkRat (74399) 250000))⟩,
    ⟨13, true, ((mkRat (90583) 250000))⟩,
    ⟨68, false, ((mkRat (139687) 200000))⟩,
    ⟨35, false, ((mkRat (433261) 1000000))⟩,
    ⟨345, false, ((mkRat (131637) 200000))⟩,
    ⟨458, false, ((mkRat (663013) 1000000))⟩,
    ⟨468, false, ((mkRat (302031) 500000))⟩]
theorem bittt_node_rmmppppmpStage1Records_eq : bittt_node_rmmppppmpStage1Records = bittt_node_rmmppppmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmpStage1Area0_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area1_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area2_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area3_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area4_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area5_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area6_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area7_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area8_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area9_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area10_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area11_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area12_checked :
    bittt_node_rmmppppmpStage1.area.checkSlice .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records (144,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Area_checked :
    bittt_node_rmmppppmpStage1.area.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 2)] bittt_node_rmmppppmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage1Area0_checked, bittt_node_rmmppppmpStage1Area1_checked, bittt_node_rmmppppmpStage1Area2_checked, bittt_node_rmmppppmpStage1Area3_checked, bittt_node_rmmppppmpStage1Area4_checked, bittt_node_rmmppppmpStage1Area5_checked, bittt_node_rmmppppmpStage1Area6_checked, bittt_node_rmmppppmpStage1Area7_checked, bittt_node_rmmppppmpStage1Area8_checked, bittt_node_rmmppppmpStage1Area9_checked, bittt_node_rmmppppmpStage1Area10_checked, bittt_node_rmmppppmpStage1Area11_checked, bittt_node_rmmppppmpStage1Area12_checked]

theorem bittt_node_rmmppppmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmpStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Factors_checked : bittt_node_rmmppppmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmpStage1Factors0_checked, bittt_node_rmmppppmpStage1Factors1_checked, bittt_node_rmmppppmpStage1Factors2_checked, bittt_node_rmmppppmpStage1Factors3_checked]

def bittt_node_rmmppppmpStage1CutData1 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmpStage1CutBox1 : Box := [((mkRat (90583) 250000), (mkRat (486567) 500000)), ((mkRat (186279) 500000), (mkRat (486567) 500000)), ((mkRat (95567) 1000000), (mkRat (19327) 62500)), ((mkRat (95343) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (37601) 50000), (mkRat (881741) 1000000)), ((mkRat (235061) 500000), (mkRat (440873) 500000)), ((mkRat (80029) 100000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1CutData1 = some bittt_node_rmmppppmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData2 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmpStage1CutBox2 : Box := [((mkRat (90583) 250000), (mkRat (486567) 500000)), ((mkRat (186279) 500000), (mkRat (486567) 500000)), ((mkRat (95567) 1000000), (mkRat (19327) 62500)), ((mkRat (95567) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (631939) 1000000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (88397) 100000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (37601) 50000), (mkRat (881701) 1000000)), ((mkRat (470597) 1000000), (mkRat (440853) 500000)), ((mkRat (100089) 125000), 1), ((mkRat (158977) 500000), (mkRat (849991) 1000000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox1 bittt_node_rmmppppmpStage1CutData2 = some bittt_node_rmmppppmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData3 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmpStage1CutBox3 : Box := [((mkRat (90583) 250000), (mkRat (486367) 500000)), ((mkRat (186279) 500000), (mkRat (486567) 500000)), ((mkRat (95567) 1000000), (mkRat (19327) 62500)), ((mkRat (95567) 1000000), (mkRat (200437) 500000)), ((mkRat (212471) 1000000), (mkRat (155361) 250000)), ((mkRat (3887) 25000), (mkRat (639171) 1000000)), ((mkRat (93747) 200000), (mkRat (216347) 250000)), ((mkRat (221331) 1000000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (37601) 50000), (mkRat (881701) 1000000)), ((mkRat (470597) 1000000), (mkRat (440853) 500000)), ((mkRat (100089) 125000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (46107) 100000), (mkRat (439573) 500000))]
theorem bittt_node_rmmppppmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox2 bittt_node_rmmppppmpStage1CutData3 = some bittt_node_rmmppppmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData4 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmpStage1CutBox4 : Box := [((mkRat (90583) 250000), (mkRat (486367) 500000)), ((mkRat (186279) 500000), (mkRat (486567) 500000)), ((mkRat (95567) 1000000), (mkRat (19327) 62500)), ((mkRat (95567) 1000000), (mkRat (200437) 500000)), ((mkRat (43379) 200000), (mkRat (155361) 250000)), ((mkRat (161807) 1000000), (mkRat (78179) 125000)), ((mkRat (93747) 200000), (mkRat (216347) 250000)), ((mkRat (11249) 50000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (37601) 50000), (mkRat (881701) 1000000)), ((mkRat (470597) 1000000), (mkRat (440853) 500000)), ((mkRat (100089) 125000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (46107) 100000), (mkRat (5491) 6250))]
theorem bittt_node_rmmppppmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox3 bittt_node_rmmppppmpStage1CutData4 = some bittt_node_rmmppppmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData5 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmpStage1CutBox5 : Box := [((mkRat (186279) 500000), (mkRat (486367) 500000)), ((mkRat (186279) 500000), (mkRat (486367) 500000)), ((mkRat (95567) 1000000), (mkRat (19327) 62500)), ((mkRat (95567) 1000000), (mkRat (200363) 500000)), ((mkRat (43379) 200000), (mkRat (155361) 250000)), ((mkRat (161807) 1000000), (mkRat (78179) 125000)), ((mkRat (9427) 20000), (mkRat (216347) 250000)), ((mkRat (11249) 50000), (mkRat (117091) 200000)), ((mkRat (303561) 500000), 1), ((mkRat (37601) 50000), (mkRat (881701) 1000000)), ((mkRat (470597) 1000000), (mkRat (440853) 500000)), ((mkRat (100089) 125000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (724509) 1000000), (mkRat (5491) 6250))]
theorem bittt_node_rmmppppmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox4 bittt_node_rmmppppmpStage1CutData5 = some bittt_node_rmmppppmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData6 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmpStage1CutBox6 : Box := [((mkRat (186279) 500000), (mkRat (486367) 500000)), ((mkRat (14903) 40000), (mkRat (486367) 500000)), ((mkRat (47803) 500000), (mkRat (154491) 500000)), ((mkRat (95567) 1000000), (mkRat (200363) 500000)), ((mkRat (43379) 200000), (mkRat (155361) 250000)), ((mkRat (161807) 1000000), (mkRat (78179) 125000)), ((mkRat (9427) 20000), (mkRat (216347) 250000)), ((mkRat (11249) 50000), (mkRat (114847) 200000)), ((mkRat (607483) 1000000), 1), ((mkRat (37601) 50000), (mkRat (881701) 1000000)), ((mkRat (470597) 1000000), (mkRat (440853) 500000)), ((mkRat (100089) 125000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (724509) 1000000), (mkRat (5491) 6250))]
theorem bittt_node_rmmppppmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox5 bittt_node_rmmppppmpStage1CutData6 = some bittt_node_rmmppppmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData7 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmpStage1CutBox7 : Box := [((mkRat (186279) 500000), (mkRat (486367) 500000)), ((mkRat (14903) 40000), (mkRat (486367) 500000)), ((mkRat (47803) 500000), (mkRat (154491) 500000)), ((mkRat (47803) 500000), (mkRat (200363) 500000)), ((mkRat (43379) 200000), (mkRat (155361) 250000)), ((mkRat (161807) 1000000), (mkRat (78179) 125000)), ((mkRat (9427) 20000), (mkRat (216347) 250000)), ((mkRat (11249) 50000), (mkRat (114847) 200000)), ((mkRat (607483) 1000000), 1), ((mkRat (752079) 1000000), (mkRat (881701) 1000000)), ((mkRat (18829) 40000), (mkRat (440847) 500000)), ((mkRat (100119) 125000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (724509) 1000000), (mkRat (5491) 6250))]
theorem bittt_node_rmmppppmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox6 bittt_node_rmmppppmpStage1CutData7 = some bittt_node_rmmppppmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData8 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmpStage1CutBox8 : Box := [((mkRat (186279) 500000), (mkRat (3039) 3125)), ((mkRat (74981) 200000), (mkRat (486367) 500000)), ((mkRat (47803) 500000), (mkRat (154491) 500000)), ((mkRat (47803) 500000), (mkRat (200363) 500000)), ((mkRat (43379) 200000), (mkRat (24857) 40000)), ((mkRat (161807) 1000000), (mkRat (78179) 125000)), ((mkRat (9427) 20000), (mkRat (862719) 1000000)), ((mkRat (11249) 50000), (mkRat (114847) 200000)), ((mkRat (607483) 1000000), 1), ((mkRat (752079) 1000000), (mkRat (881701) 1000000)), ((mkRat (18829) 40000), (mkRat (440847) 500000)), ((mkRat (867257) 1000000), 1), ((mkRat (319247) 1000000), (mkRat (165619) 200000)), ((mkRat (724509) 1000000), (mkRat (5491) 6250))]
theorem bittt_node_rmmppppmpStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox7 bittt_node_rmmppppmpStage1CutData8 = some bittt_node_rmmppppmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData9 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmpStage1CutBox9 : Box := [((mkRat (186279) 500000), (mkRat (3039) 3125)), ((mkRat (74981) 200000), (mkRat (486367) 500000)), ((mkRat (47803) 500000), (mkRat (154491) 500000)), ((mkRat (47803) 500000), (mkRat (200363) 500000)), ((mkRat (43379) 200000), (mkRat (24857) 40000)), ((mkRat (4109) 25000), (mkRat (78179) 125000)), ((mkRat (9427) 20000), (mkRat (862719) 1000000)), ((mkRat (14151) 62500), (mkRat (114847) 200000)), ((mkRat (607483) 1000000), 1), ((mkRat (752079) 1000000), (mkRat (881701) 1000000)), ((mkRat (18829) 40000), (mkRat (440847) 500000)), ((mkRat (867257) 1000000), 1), ((mkRat (319877) 1000000), (mkRat (814901) 1000000)), ((mkRat (724509) 1000000), (mkRat (43913) 50000))]
theorem bittt_node_rmmppppmpStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox8 bittt_node_rmmppppmpStage1CutData9 = some bittt_node_rmmppppmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData10 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmpStage1CutBox10 : Box := [((mkRat (74981) 200000), (mkRat (3039) 3125)), ((mkRat (74981) 200000), (mkRat (486367) 500000)), ((mkRat (47803) 500000), (mkRat (154491) 500000)), ((mkRat (47803) 500000), (mkRat (200363) 500000)), ((mkRat (1367) 6250), (mkRat (24857) 40000)), ((mkRat (4109) 25000), (mkRat (625271) 1000000)), ((mkRat (29527) 62500), (mkRat (862719) 1000000)), ((mkRat (14151) 62500), (mkRat (114847) 200000)), ((mkRat (607483) 1000000), 1), ((mkRat (752079) 1000000), (mkRat (881701) 1000000)), ((mkRat (18829) 40000), (mkRat (440847) 500000)), ((mkRat (867257) 1000000), 1), ((mkRat (319877) 1000000), (mkRat (814901) 1000000)), ((mkRat (362291) 500000), (mkRat (43913) 50000))]
theorem bittt_node_rmmppppmpStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox9 bittt_node_rmmppppmpStage1CutData10 = some bittt_node_rmmppppmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData11 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmpStage1CutBox11 : Box := [((mkRat (74981) 200000), (mkRat (3039) 3125)), ((mkRat (74981) 200000), (mkRat (3039) 3125)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (47803) 500000), (mkRat (4007) 10000)), ((mkRat (1367) 6250), (mkRat (24857) 40000)), ((mkRat (4109) 25000), (mkRat (625271) 1000000)), ((mkRat (29527) 62500), (mkRat (862719) 1000000)), ((mkRat (14151) 62500), (mkRat (114847) 200000)), ((mkRat (303773) 500000), 1), ((mkRat (752079) 1000000), (mkRat (881701) 1000000)), ((mkRat (18829) 40000), (mkRat (440847) 500000)), ((mkRat (867257) 1000000), 1), ((mkRat (319877) 1000000), (mkRat (814901) 1000000)), ((mkRat (362291) 500000), (mkRat (43913) 50000))]
theorem bittt_node_rmmppppmpStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox10 bittt_node_rmmppppmpStage1CutData11 = some bittt_node_rmmppppmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData12 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmpStage1CutBox12 : Box := [((mkRat (74981) 200000), (mkRat (183447) 200000)), ((mkRat (74981) 200000), (mkRat (3039) 3125)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (4007) 10000)), ((mkRat (1367) 6250), (mkRat (24857) 40000)), ((mkRat (4109) 25000), (mkRat (625271) 1000000)), ((mkRat (29527) 62500), (mkRat (862719) 1000000)), ((mkRat (14151) 62500), (mkRat (114847) 200000)), ((mkRat (303773) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867257) 1000000), 1), ((mkRat (319877) 1000000), (mkRat (814901) 1000000)), ((mkRat (362291) 500000), (mkRat (43913) 50000))]
theorem bittt_node_rmmppppmpStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox11 bittt_node_rmmppppmpStage1CutData12 = some bittt_node_rmmppppmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData13 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmpStage1CutBox13 : Box := [((mkRat (74981) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (3039) 3125)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (4007) 10000)), ((mkRat (1367) 6250), (mkRat (19419) 31250)), ((mkRat (4109) 25000), (mkRat (615309) 1000000)), ((mkRat (29527) 62500), (mkRat (861709) 1000000)), ((mkRat (14151) 62500), (mkRat (114847) 200000)), ((mkRat (303773) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (319877) 1000000), (mkRat (814901) 1000000)), ((mkRat (362291) 500000), (mkRat (43913) 50000))]
theorem bittt_node_rmmppppmpStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox12 bittt_node_rmmppppmpStage1CutData13 = some bittt_node_rmmppppmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData14 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmpStage1CutBox14 : Box := [((mkRat (74981) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (3039) 3125)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (4007) 10000)), ((mkRat (1367) 6250), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (29527) 62500), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303773) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (362291) 500000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmpStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox13 bittt_node_rmmppppmpStage1CutData14 = some bittt_node_rmmppppmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData15 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmpStage1CutBox15 : Box := [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (4007) 10000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303773) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmpStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox14 bittt_node_rmmppppmpStage1CutData15 = some bittt_node_rmmppppmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmpStage1CutData16 : List Cut := (bittt_node_rmmppppmpStage1.coordinate.updates.drop 75).take 2
def bittt_node_rmmppppmpStage1CutBox16 : Box := [((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (77999) 200000), (mkRat (183447) 200000)), ((mkRat (95631) 1000000), (mkRat (6179) 20000)), ((mkRat (95631) 1000000), (mkRat (400683) 1000000)), ((mkRat (219447) 1000000), (mkRat (19419) 31250)), ((mkRat (82697) 500000), (mkRat (615309) 1000000)), ((mkRat (236433) 500000), (mkRat (861709) 1000000)), ((mkRat (113507) 500000), (mkRat (114847) 200000)), ((mkRat (303793) 500000), 1), ((mkRat (7521) 10000), (mkRat (881689) 1000000)), ((mkRat (235391) 500000), (mkRat (440847) 500000)), ((mkRat (867427) 1000000), 1), ((mkRat (64041) 200000), (mkRat (814889) 1000000)), ((mkRat (724621) 1000000), (mkRat (219529) 250000))]
theorem bittt_node_rmmppppmpStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1CutBox15 bittt_node_rmmppppmpStage1CutData16 = some bittt_node_rmmppppmpStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmmppppmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1.coordinate.updates = some bittt_node_rmmppppmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmpStage1CutData1 ++ (bittt_node_rmmppppmpStage1CutData2 ++ (bittt_node_rmmppppmpStage1CutData3 ++ (bittt_node_rmmppppmpStage1CutData4 ++ (bittt_node_rmmppppmpStage1CutData5 ++ (bittt_node_rmmppppmpStage1CutData6 ++ (bittt_node_rmmppppmpStage1CutData7 ++ (bittt_node_rmmppppmpStage1CutData8 ++ (bittt_node_rmmppppmpStage1CutData9 ++ (bittt_node_rmmppppmpStage1CutData10 ++ (bittt_node_rmmppppmpStage1CutData11 ++ (bittt_node_rmmppppmpStage1CutData12 ++ (bittt_node_rmmppppmpStage1CutData13 ++ (bittt_node_rmmppppmpStage1CutData14 ++ (bittt_node_rmmppppmpStage1CutData15 ++ (bittt_node_rmmppppmpStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmpStage1CutBox16 = bittt_node_rmmppppmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1Input updates = some bittt_node_rmmppppmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmpStage1Cut15_checked (bittt_node_rmmppppmpStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmmppppmpStage1Coordinate_checked :
    bittt_node_rmmppppmpStage1.coordinate.check .bittt bittt_node_rmmppppmpStage1Input bittt_node_rmmppppmpStage1Facts5 bittt_node_rmmppppmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmpStage1Factors_checked bittt_node_rmmppppmpStage1Cuts_checked

theorem bittt_node_rmmppppmpStage1_checked : bittt_node_rmmppppmpStage1.check .bittt bittt_node_rmmppppmpStage1Input (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmpStage1Signs_checked bittt_node_rmmppppmpStage1Area_checked (bittt_node_rmmppppmpStage1Records_eq ▸ bittt_node_rmmppppmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
