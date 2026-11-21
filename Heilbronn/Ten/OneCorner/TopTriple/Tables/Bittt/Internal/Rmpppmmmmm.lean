module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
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
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302727) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (121274555289) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (369476185463) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (177244031773) 226750000000)))], #[⟨.relation (.plucker ⟨0, 1, 4, 5, 7⟩), [8, 2, 0, 13, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 7⟩), [4, 13, 5, 8, 37], ⟨areaIndex (0, 2, 5), true, ((mkRat (24861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 15, 7, 9, 37], ⟨areaIndex (0, 3, 6), true, ((mkRat (53953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [25, 6, 27, 3, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (66451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 0, 21, 6, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 8, 24, 0, 17, 6, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 5), [45, 13, 18, 44, 46, 10, 34], ⟨areaIndex (3, 4, 5), true, ((mkRat (137551) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [46, 15, 30, 2, 23, 44, 39], ⟨areaIndex (1, 3, 6), true, ((mkRat (15051) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [47, 15, 31, 44, 30, 10, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (6069) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [27, 1, 10, 48, 44, 19, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (2191) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 42, 6, 17, 0, 24, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (14549) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [45, 12, 6, 23, 0, 30, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [27, 12, 10, 30, 44, 52, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (52227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [23, 41, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (27999) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [50, 34, 15], ⟨areaIndex (0, 1, 6), false, ((mkRat (18293) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [27, 6, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 43, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (146953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [52, 8, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [12, 15, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (145227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 46, 57, 41, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (188511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 48, 43, 54, 11, 22, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (23079) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [55, 23, 12, 41, 6, 45, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (8521) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [55, 23, 12, 41, 11, 22, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (29879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 62, 8, 57, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (342663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 62, 8, 57, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (325537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [64, 30, 12, 43, 10, 27, 60], ⟨areaIndex (4, 6, 7), true, ((mkRat (134693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [37, 60, 59, 8, 0, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (95097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [37, 60, 59, 8, 36, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (35597) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 66, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (10351) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [37, 66, 15, 58, 6, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (126521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 66, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (300179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [65, 53, 15, 12, 3, 24, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (7473) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [30, 70, 12], ⟨areaIndex (0, 3, 5), true, ((mkRat (312521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [63, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (76379) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [72, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (9549) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [62, 70, 30, 6, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (153053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [75, 8, 51, 73, 68], ⟨areaIndex (0, 2, 5), true, ((mkRat (711) 6250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 48, 8, 71], ⟨areaIndex (1, 3, 5), true, ((mkRat (162879) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [78, 15, 30, 2, 23, 56, 65], ⟨areaIndex (1, 3, 6), true, ((mkRat (144439) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 77, 6, 17, 0, 75, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (120663) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [27, 12, 10, 30, 56, 52, 36], ⟨areaIndex (5, 6, 7), true, ((mkRat (106577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [12, 15, 81], ⟨areaIndex (0, 5, 7), true, ((mkRat (292577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 78, 73, 67, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (104289) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 78, 73, 67, 74, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (63807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [69, 23, 12, 67, 6, 45, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (9187) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 85, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (167169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 85, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (79363) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [86, 30, 12, 70, 6, 85], ⟨areaIndex (3, 4, 6), true, ((mkRat (80007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [86, 30, 12, 70, 10, 27, 83], ⟨areaIndex (4, 6, 7), true, ((mkRat (57177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 1, true⟩, [37, 83, 82, 8, 0, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (47651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [37, 83, 82, 8, 36, 27], ⟨areaIndex (3, 4, 5), false, ((mkRat (283683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 89, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (645327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 89, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (583859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [87, 81, 15, 12, 3, 75, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (15517) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [84, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (156807) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [94, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (38767) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [96, 8, 80, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (1173) 10000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 79, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (17131) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [98, 15, 30, 2, 23, 56, 87], ⟨areaIndex (1, 3, 6), true, ((mkRat (149353) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 97, 6, 17, 0, 96, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (121533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 98, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (213683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 98, 73, 90, 95, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (130793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [92, 23, 12, 90, 6, 45, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (3648) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 103, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (664879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 103, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (631217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [104, 30, 12, 70, 6, 103], ⟨areaIndex (3, 4, 6), true, ((mkRat (161651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [104, 30, 12, 70, 10, 27, 101], ⟨areaIndex (4, 6, 7), true, ((mkRat (290003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 107, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (641049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 107, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (579741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [105, 81, 15, 12, 3, 96, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (124991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [102, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (316793) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [110, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (310991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [112, 8, 100, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (117919) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 99, 8, 109], ⟨areaIndex (1, 3, 5), true, ((mkRat (34663) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [114, 15, 30, 2, 23, 56, 105], ⟨areaIndex (1, 3, 6), true, ((mkRat (3763) 25000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 113, 6, 17, 0, 112, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (121691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 114, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (26861) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 114, 73, 90, 111, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (65893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [108, 23, 12, 90, 6, 45, 106], ⟨areaIndex (3, 4, 5), true, ((mkRat (117217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 119, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (663917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 119, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (630283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [120, 30, 12, 70, 6, 119], ⟨areaIndex (3, 4, 6), true, ((mkRat (40517) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [120, 30, 12, 70, 10, 27, 117], ⟨areaIndex (4, 6, 7), true, ((mkRat (290981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 123, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (320017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 123, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (578763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [121, 81, 15, 12, 3, 112, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (25033) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [118, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (158893) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [126, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (62233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [128, 8, 116, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (23607) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 115, 8, 125], ⟨areaIndex (1, 3, 5), true, ((mkRat (34759) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [130, 15, 30, 2, 23, 56, 121], ⟨areaIndex (1, 3, 6), true, ((mkRat (75407) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 129, 6, 17, 0, 128, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (60861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 130, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (26897) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 130, 73, 90, 127, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (66033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [124, 23, 12, 90, 6, 45, 122], ⟨areaIndex (3, 4, 5), true, ((mkRat (58667) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 135, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (663683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 135, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (126011) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [136, 30, 12, 70, 6, 135], ⟨areaIndex (3, 4, 6), true, ((mkRat (16217) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [136, 30, 12, 70, 10, 27, 133], ⟨areaIndex (4, 6, 7), true, ((mkRat (58243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 139, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (639791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 139, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (578529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [137, 81, 15, 12, 3, 128, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (62601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [134, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (159033) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [142, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (155601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [144, 8, 132, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (59029) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 131, 8, 141], ⟨areaIndex (1, 3, 5), true, ((mkRat (173913) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [146, 15, 30, 2, 23, 56, 137], ⟨areaIndex (1, 3, 6), true, ((mkRat (75443) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 145, 6, 17, 0, 144, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (1902) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 146, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (215247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 146, 73, 90, 143, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (132141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [140, 23, 12, 90, 6, 45, 138], ⟨areaIndex (3, 4, 5), true, ((mkRat (9389) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 151, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (331813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 151, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (63) 100))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [152, 30, 12, 70, 6, 151], ⟨areaIndex (3, 4, 6), true, ((mkRat (32439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [152, 30, 12, 70, 10, 27, 149], ⟨areaIndex (4, 6, 7), true, ((mkRat (291273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 155, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (63973) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 155, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (578471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [153, 81, 15, 12, 3, 144, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (12521) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [150, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (318141) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [158, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (31121) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [160, 8, 148, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (118063) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 147, 8, 157], ⟨areaIndex (1, 3, 5), true, ((mkRat (86971) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [162, 15, 30, 2, 23, 56, 153], ⟨areaIndex (1, 3, 6), true, ((mkRat (18863) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 161, 6, 17, 0, 160, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (121729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 162, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (43053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 162, 73, 90, 159, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (132161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [156, 23, 12, 90, 6, 45, 154], ⟨areaIndex (3, 4, 5), true, ((mkRat (234739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 167, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (165903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [36, 167, 8, 73, 56, 37], ⟨areaIndex (0, 5, 7), false, ((mkRat (314993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [168, 30, 12, 70, 6, 167], ⟨areaIndex (3, 4, 6), true, ((mkRat (162201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [168, 30, 12, 70, 10, 27, 165], ⟨areaIndex (4, 6, 7), true, ((mkRat (291287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 1, false⟩, [37, 171, 15, 58, 33, 34], ⟨areaIndex (0, 1, 6), false, ((mkRat (159929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 171, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (578457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 5), 6, 2, 3, false⟩, [169, 81, 15, 12, 3, 160, 25], ⟨areaIndex (2, 3, 6), true, ((mkRat (31303) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [166, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (318161) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [174, 26, 30], ⟨areaIndex (2, 3, 5), true, ((mkRat (77803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [176, 8, 164, 73, 91], ⟨areaIndex (0, 2, 5), true, ((mkRat (7379) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 163, 8, 173], ⟨areaIndex (1, 3, 5), true, ((mkRat (173949) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [178, 15, 30, 2, 23, 56, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (37727) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [45, 177, 6, 17, 0, 176, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (12173) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [180, 177, 8], ⟨areaIndex (0, 2, 4), true, ((mkRat (166397) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [32, 178, 73, 90, 10, 20, 27], ⟨areaIndex (4, 5, 7), true, ((mkRat (215269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 178, 73, 90, 175, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (66083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [172, 23, 12, 90, 6, 45, 170], ⟨areaIndex (3, 4, 5), true, ((mkRat (117371) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [36, 184, 8, 73, 36], ⟨areaIndex (0, 3, 5), false, ((mkRat (663609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [185, 30, 12, 70, 10, 27, 182], ⟨areaIndex (4, 6, 7), true, ((mkRat (291291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [37, 186, 15, 58, 37], ⟨areaIndex (0, 4, 6), false, ((mkRat (578453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [183, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (159083) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [30, 0, 23, 6, 179, 8, 187], ⟨areaIndex (1, 3, 5), true, ((mkRat (173951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 189, 73, 90, 188, 22, 29], ⟨areaIndex (4, 5, 9), true, ((mkRat (132167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [190, 8, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (318167) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 181 (0, 2, 4) true, [((mkRat (-166397) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 10 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 73 (0, 3, 5) true, [((mkRat (-312521) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 70 (0, 3, 6) true, [((mkRat (-126521) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 82 (0, 5, 7) false, [((mkRat (-292577) 1000000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 15 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 58 (0, 4, 6) false, [((mkRat (-71071) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 187 (0, 4, 6) false, [((mkRat (578453) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 191 (0, 4, 9) false, [((mkRat (-318167) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 189 (1, 3, 5) false, [((mkRat (-173951) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 186 (4, 6, 7) true, [((mkRat (-291291) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.relation (.quad (1, 5, 2, 3) [6] false), [((mkRat (-449) 1000), []), (1, [0]), (-1, [0, 4]), (1, [1, 2]), (-1, [1, 5])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (166397) 500000))⟩,
    ⟨1, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨2, 5, true, ((mkRat (323679) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (154001) 1000000))⟩,
    ⟨4, 4, true, ((mkRat (61551) 500000))⟩,
    ⟨5, 5, true, ((mkRat (85473) 250000))⟩,
    ⟨6, 7, true, ((mkRat (105687) 500000))⟩,
    ⟨7, 6, true, ((mkRat (303941) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (86487) 100000))⟩,
    ⟨9, 12, true, ((mkRat (347311) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (376243) 500000))⟩,
    ⟨11, 7, false, ((mkRat (162859) 250000))⟩,
    ⟨12, 4, false, ((mkRat (61153) 100000))⟩,
    ⟨13, 4, false, ((mkRat (6059) 10000))⟩,
    ⟨14, 4, false, ((mkRat (141277) 250000))⟩,
    ⟨4, 4, true, ((mkRat (24959) 200000))⟩,
    ⟨5, 5, true, ((mkRat (34257) 100000))⟩,
    ⟨6, 7, true, ((mkRat (5369) 25000))⟩,
    ⟨7, 6, true, ((mkRat (4754) 15625))⟩,
    ⟨8, 6, false, ((mkRat (168121) 200000))⟩,
    ⟨10, 5, false, ((mkRat (30059) 40000))⟩,
    ⟨11, 7, false, ((mkRat (130279) 200000))⟩,
    ⟨14, 4, false, ((mkRat (56443) 100000))⟩,
    ⟨4, 4, true, ((mkRat (124859) 1000000))⟩,
    ⟨5, 5, true, ((mkRat (85649) 250000))⟩,
    ⟨6, 7, true, ((mkRat (214887) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (76067) 250000))⟩,
    ⟨8, 6, false, ((mkRat (840589) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (187859) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (56443) 100000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1910725329) 45350000000)),
    .box (0, 4, 9) false ((mkRat (1742809847) 226750000000)),
    .box (2, 5, 7) false ((mkRat (8478565801) 125000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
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
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (1, 2, 5) false [], ((mkRat (93) 1000)))], #[]⟩,
   ⟨[⟨.endpoint 0 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 4, false, ((mkRat (141101) 250000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage0Facts0
theorem bittt_node_rmpppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts0 bittt_node_rmpppmmmmmStage0SignData1 = some bittt_node_rmpppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage0Facts1
theorem bittt_node_rmpppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts1 bittt_node_rmpppmmmmmStage0SignData2 = some bittt_node_rmpppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage0Facts2
theorem bittt_node_rmpppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts2 bittt_node_rmpppmmmmmStage0SignData3 = some bittt_node_rmpppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage0Facts3
theorem bittt_node_rmpppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts3 bittt_node_rmpppmmmmmStage0SignData4 = some bittt_node_rmpppmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmStage0.signs.drop 32).take 2
def bittt_node_rmpppmmmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage0Facts4
theorem bittt_node_rmpppmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts4 bittt_node_rmpppmmmmmStage0SignData5 = some bittt_node_rmpppmmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts0 bittt_node_rmpppmmmmmStage0.signs = some bittt_node_rmpppmmmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmmStage0SignData1 ++ (bittt_node_rmpppmmmmmStage0SignData2 ++ (bittt_node_rmpppmmmmmStage0SignData3 ++ (bittt_node_rmpppmmmmmStage0SignData4 ++ (bittt_node_rmpppmmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts0 steps = some bittt_node_rmpppmmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmStage0Signs4_checked (bittt_node_rmpppmmmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.area.seeds (40,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Seeds_checked : bittt_node_rmpppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmStage0Seeds0_checked, bittt_node_rmpppmmmmmStage0Seeds1_checked, bittt_node_rmpppmmmmmStage0Seeds2_checked, bittt_node_rmpppmmmmmStage0Seeds3_checked, bittt_node_rmpppmmmmmStage0Seeds4_checked, bittt_node_rmpppmmmmmStage0Seeds5_checked]

def bittt_node_rmpppmmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨27, true, ((mkRat (121274555289) 1000000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨17, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨57, false, ((mkRat (369476185463) 500000000000))⟩,
    ⟨234, false, ((mkRat (177244031773) 226750000000))⟩,
    ⟨15, true, ((mkRat (9399) 100000))⟩,
    ⟨25, true, ((mkRat (24861) 250000))⟩,
    ⟨36, true, ((mkRat (53953) 500000))⟩,
    ⟨37, true, ((mkRat (66451) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨345, true, ((mkRat (137551) 1000000))⟩,
    ⟨136, true, ((mkRat (15051) 125000))⟩,
    ⟨346, true, ((mkRat (6069) 50000))⟩,
    ⟨167, true, ((mkRat (2191) 12500))⟩,
    ⟨245, true, ((mkRat (14549) 125000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨567, true, ((mkRat (52227) 500000))⟩,
    ⟨16, true, ((mkRat (27999) 100000))⟩,
    ⟨16, false, ((mkRat (18293) 25000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨35, true, ((mkRat (146953) 500000))⟩,
    ⟨46, true, ((mkRat (71071) 250000))⟩,
    ⟨57, true, ((mkRat (145227) 500000))⟩,
    ⟨457, true, ((mkRat (188511) 1000000))⟩,
    ⟨469, true, ((mkRat (23079) 200000))⟩,
    ⟨345, true, ((mkRat (8521) 40000))⟩,
    ⟨459, true, ((mkRat (29879) 250000))⟩,
    ⟨35, false, ((mkRat (342663) 500000))⟩,
    ⟨57, false, ((mkRat (325537) 500000))⟩,
    ⟨467, true, ((mkRat (134693) 500000))⟩,
    ⟨15, true, ((mkRat (95097) 1000000))⟩,
    ⟨345, false, ((mkRat (35597) 62500))⟩,
    ⟨16, false, ((mkRat (10351) 15625))⟩,
    ⟨36, true, ((mkRat (126521) 1000000))⟩,
    ⟨46, false, ((mkRat (300179) 500000))⟩,
    ⟨236, true, ((mkRat (7473) 62500))⟩,
    ⟨35, true, ((mkRat (312521) 1000000))⟩,
    ⟨49, true, ((mkRat (76379) 250000))⟩,
    ⟨235, true, ((mkRat (9549) 31250))⟩,
    ⟨346, true, ((mkRat (153053) 1000000))⟩,
    ⟨25, true, ((mkRat (711) 6250))⟩,
    ⟨135, true, ((mkRat (162879) 1000000))⟩,
    ⟨136, true, ((mkRat (144439) 1000000))⟩,
    ⟨245, true, ((mkRat (120663) 1000000))⟩,
    ⟨567, true, ((mkRat (106577) 1000000))⟩,
    ⟨57, true, ((mkRat (292577) 1000000))⟩,
    ⟨457, true, ((mkRat (104289) 500000))⟩,
    ⟨459, true, ((mkRat (63807) 500000))⟩,
    ⟨345, true, ((mkRat (9187) 40000))⟩,
    ⟨35, false, ((mkRat (167169) 250000))⟩,
    ⟨57, false, ((mkRat (79363) 125000))⟩,
    ⟨346, true, ((mkRat (80007) 500000))⟩,
    ⟨467, true, ((mkRat (57177) 200000))⟩,
    ⟨15, true, ((mkRat (47651) 500000))⟩,
    ⟨345, false, ((mkRat (283683) 500000))⟩,
    ⟨16, false, ((mkRat (645327) 1000000))⟩,
    ⟨46, false, ((mkRat (583859) 1000000))⟩,
    ⟨236, true, ((mkRat (15517) 125000))⟩,
    ⟨49, true, ((mkRat (156807) 500000))⟩,
    ⟨235, true, ((mkRat (38767) 125000))⟩,
    ⟨25, true, ((mkRat (1173) 10000))⟩,
    ⟨135, true, ((mkRat (17131) 100000))⟩,
    ⟨136, true, ((mkRat (149353) 1000000))⟩,
    ⟨245, true, ((mkRat (121533) 1000000))⟩,
    ⟨457, true, ((mkRat (213683) 1000000))⟩,
    ⟨459, true, ((mkRat (130793) 1000000))⟩,
    ⟨345, true, ((mkRat (3648) 15625))⟩,
    ⟨35, false, ((mkRat (664879) 1000000))⟩,
    ⟨57, false, ((mkRat (631217) 1000000))⟩,
    ⟨346, true, ((mkRat (161651) 1000000))⟩,
    ⟨467, true, ((mkRat (290003) 1000000))⟩,
    ⟨16, false, ((mkRat (641049) 1000000))⟩,
    ⟨46, false, ((mkRat (579741) 1000000))⟩,
    ⟨236, true, ((mkRat (124991) 1000000))⟩,
    ⟨49, true, ((mkRat (316793) 1000000))⟩,
    ⟨235, true, ((mkRat (310991) 1000000))⟩,
    ⟨25, true, ((mkRat (117919) 1000000))⟩,
    ⟨135, true, ((mkRat (34663) 200000))⟩,
    ⟨136, true, ((mkRat (3763) 25000))⟩,
    ⟨245, true, ((mkRat (121691) 1000000))⟩,
    ⟨457, true, ((mkRat (26861) 125000))⟩,
    ⟨459, true, ((mkRat (65893) 500000))⟩,
    ⟨345, true, ((mkRat (117217) 500000))⟩,
    ⟨35, false, ((mkRat (663917) 1000000))⟩,
    ⟨57, false, ((mkRat (630283) 1000000))⟩,
    ⟨346, true, ((mkRat (40517) 250000))⟩,
    ⟨467, true, ((mkRat (290981) 1000000))⟩,
    ⟨16, false, ((mkRat (320017) 500000))⟩,
    ⟨46, false, ((mkRat (578763) 1000000))⟩,
    ⟨236, true, ((mkRat (25033) 200000))⟩,
    ⟨49, true, ((mkRat (158893) 500000))⟩,
    ⟨235, true, ((mkRat (62233) 200000))⟩,
    ⟨25, true, ((mkRat (23607) 200000))⟩,
    ⟨135, true, ((mkRat (34759) 200000))⟩,
    ⟨136, true, ((mkRat (75407) 500000))⟩,
    ⟨245, true, ((mkRat (60861) 500000))⟩,
    ⟨457, true, ((mkRat (26897) 125000))⟩,
    ⟨459, true, ((mkRat (66033) 500000))⟩,
    ⟨345, true, ((mkRat (58667) 250000))⟩,
    ⟨35, false, ((mkRat (663683) 1000000))⟩,
    ⟨57, false, ((mkRat (126011) 200000))⟩,
    ⟨346, true, ((mkRat (16217) 100000))⟩,
    ⟨467, true, ((mkRat (58243) 200000))⟩,
    ⟨16, false, ((mkRat (639791) 1000000))⟩,
    ⟨46, false, ((mkRat (578529) 1000000))⟩,
    ⟨236, true, ((mkRat (62601) 500000))⟩,
    ⟨49, true, ((mkRat (159033) 500000))⟩,
    ⟨235, true, ((mkRat (155601) 500000))⟩,
    ⟨25, true, ((mkRat (59029) 500000))⟩,
    ⟨135, true, ((mkRat (173913) 1000000))⟩,
    ⟨136, true, ((mkRat (75443) 500000))⟩,
    ⟨245, true, ((mkRat (1902) 15625))⟩,
    ⟨457, true, ((mkRat (215247) 1000000))⟩,
    ⟨459, true, ((mkRat (132141) 1000000))⟩,
    ⟨345, true, ((mkRat (9389) 40000))⟩,
    ⟨35, false, ((mkRat (331813) 500000))⟩,
    ⟨57, false, ((mkRat (63) 100))⟩,
    ⟨346, true, ((mkRat (32439) 200000))⟩,
    ⟨467, true, ((mkRat (291273) 1000000))⟩,
    ⟨16, false, ((mkRat (63973) 100000))⟩,
    ⟨46, false, ((mkRat (578471) 1000000))⟩,
    ⟨236, true, ((mkRat (12521) 100000))⟩,
    ⟨49, true, ((mkRat (318141) 1000000))⟩,
    ⟨235, true, ((mkRat (31121) 100000))⟩,
    ⟨25, true, ((mkRat (118063) 1000000))⟩,
    ⟨135, true, ((mkRat (86971) 500000))⟩,
    ⟨136, true, ((mkRat (18863) 125000))⟩,
    ⟨245, true, ((mkRat (121729) 1000000))⟩,
    ⟨457, true, ((mkRat (43053) 200000))⟩,
    ⟨459, true, ((mkRat (132161) 1000000))⟩,
    ⟨345, true, ((mkRat (234739) 1000000))⟩,
    ⟨35, false, ((mkRat (165903) 250000))⟩,
    ⟨57, false, ((mkRat (314993) 500000))⟩,
    ⟨346, true, ((mkRat (162201) 1000000))⟩,
    ⟨467, true, ((mkRat (291287) 1000000))⟩,
    ⟨16, false, ((mkRat (159929) 250000))⟩,
    ⟨46, false, ((mkRat (578457) 1000000))⟩,
    ⟨236, true, ((mkRat (31303) 250000))⟩,
    ⟨49, true, ((mkRat (318161) 1000000))⟩,
    ⟨235, true, ((mkRat (77803) 250000))⟩,
    ⟨25, true, ((mkRat (7379) 62500))⟩,
    ⟨135, true, ((mkRat (173949) 1000000))⟩,
    ⟨136, true, ((mkRat (37727) 250000))⟩,
    ⟨245, true, ((mkRat (12173) 100000))⟩,
    ⟨24, true, ((mkRat (166397) 500000))⟩,
    ⟨457, true, ((mkRat (215269) 1000000))⟩,
    ⟨459, true, ((mkRat (66083) 500000))⟩,
    ⟨345, true, ((mkRat (117371) 500000))⟩,
    ⟨35, false, ((mkRat (663609) 1000000))⟩,
    ⟨467, true, ((mkRat (291291) 1000000))⟩,
    ⟨46, false, ((mkRat (578453) 1000000))⟩,
    ⟨49, true, ((mkRat (159083) 500000))⟩,
    ⟨135, true, ((mkRat (173951) 1000000))⟩,
    ⟨459, true, ((mkRat (132167) 1000000))⟩,
    ⟨49, true, ((mkRat (318167) 1000000))⟩]
theorem bittt_node_rmpppmmmmmStage0Records_eq : bittt_node_rmpppmmmmmStage0Records = bittt_node_rmpppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmStage0Area0_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area1_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area2_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area3_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area4_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area5_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area6_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area7_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area8_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area9_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area10_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area11_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area12_checked :
    bittt_node_rmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records (144,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Area_checked :
    bittt_node_rmpppmmmmmStage0.area.check .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 7)] bittt_node_rmpppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmStage0Area0_checked, bittt_node_rmpppmmmmmStage0Area1_checked, bittt_node_rmpppmmmmmStage0Area2_checked, bittt_node_rmpppmmmmmStage0Area3_checked, bittt_node_rmpppmmmmmStage0Area4_checked, bittt_node_rmpppmmmmmStage0Area5_checked, bittt_node_rmpppmmmmmStage0Area6_checked, bittt_node_rmpppmmmmmStage0Area7_checked, bittt_node_rmpppmmmmmStage0Area8_checked, bittt_node_rmpppmmmmmStage0Area9_checked, bittt_node_rmpppmmmmmStage0Area10_checked, bittt_node_rmpppmmmmmStage0Area11_checked, bittt_node_rmpppmmmmmStage0Area12_checked]

theorem bittt_node_rmpppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Factors_checked : bittt_node_rmpppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmStage0Factors0_checked, bittt_node_rmpppmmmmmStage0Factors1_checked]

def bittt_node_rmpppmmmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (61551) 500000), (mkRat (308421) 500000)), ((mkRat (323679) 1000000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (154001) 1000000), (mkRat (177933) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0CutData1 = some bittt_node_rmpppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (61551) 500000), (mkRat (308421) 500000)), ((mkRat (85473) 250000), (mkRat (393509) 500000)), ((mkRat (303941) 1000000), (mkRat (86487) 100000)), ((mkRat (105687) 500000), (mkRat (177933) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0CutBox1 bittt_node_rmpppmmmmmStage0CutData2 = some bittt_node_rmpppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (61551) 500000), (mkRat (141277) 250000)), ((mkRat (85473) 250000), (mkRat (376243) 500000)), ((mkRat (303941) 1000000), (mkRat (86487) 100000)), ((mkRat (105687) 500000), (mkRat (162859) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0CutBox2 bittt_node_rmpppmmmmmStage0CutData3 = some bittt_node_rmpppmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (24959) 200000), (mkRat (141277) 250000)), ((mkRat (34257) 100000), (mkRat (376243) 500000)), ((mkRat (4754) 15625), (mkRat (168121) 200000)), ((mkRat (5369) 25000), (mkRat (162859) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0CutBox3 bittt_node_rmpppmmmmmStage0CutData4 = some bittt_node_rmpppmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (56443) 100000)), ((mkRat (85649) 250000), (mkRat (30059) 40000)), ((mkRat (4754) 15625), (mkRat (168121) 200000)), ((mkRat (5369) 25000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0CutBox4 bittt_node_rmpppmmmmmStage0CutData5 = some bittt_node_rmpppmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmStage0.coordinate.updates.drop 25).take 4
def bittt_node_rmpppmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (56443) 100000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0CutBox5 bittt_node_rmpppmmmmmStage0CutData6 = some bittt_node_rmpppmmmmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmStage0CutData1 ++ (bittt_node_rmpppmmmmmStage0CutData2 ++ (bittt_node_rmpppmmmmmStage0CutData3 ++ (bittt_node_rmpppmmmmmStage0CutData4 ++ (bittt_node_rmpppmmmmmStage0CutData5 ++ (bittt_node_rmpppmmmmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmStage0CutBox6 = bittt_node_rmpppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0Input updates = some bittt_node_rmpppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmStage0Cut5_checked (bittt_node_rmpppmmmmmStage0Cut6_checked)))))))

theorem bittt_node_rmpppmmmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmmStage0Input bittt_node_rmpppmmmmmStage0Facts5 bittt_node_rmpppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmStage0Factors_checked bittt_node_rmpppmmmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmmStage0_checked : bittt_node_rmpppmmmmmStage0.check .bittt bittt_node_rmpppmmmmmStage0Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmStage0Signs_checked bittt_node_rmpppmmmmmStage0Area_checked (bittt_node_rmpppmmmmmStage0Records_eq ▸ bittt_node_rmpppmmmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (56443) 100000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmpppmmmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage1Facts0
theorem bittt_node_rmpppmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts0 bittt_node_rmpppmmmmmStage1SignData1 = some bittt_node_rmpppmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage1Facts1
theorem bittt_node_rmpppmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts1 bittt_node_rmpppmmmmmStage1SignData2 = some bittt_node_rmpppmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage1Facts2
theorem bittt_node_rmpppmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts2 bittt_node_rmpppmmmmmStage1SignData3 = some bittt_node_rmpppmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage1Facts3
theorem bittt_node_rmpppmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts3 bittt_node_rmpppmmmmmStage1SignData4 = some bittt_node_rmpppmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmmStage1.signs.drop 32).take 2
def bittt_node_rmpppmmmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmStage1Facts4
theorem bittt_node_rmpppmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts4 bittt_node_rmpppmmmmmStage1SignData5 = some bittt_node_rmpppmmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts0 bittt_node_rmpppmmmmmStage1.signs = some bittt_node_rmpppmmmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmmStage1SignData1 ++ (bittt_node_rmpppmmmmmStage1SignData2 ++ (bittt_node_rmpppmmmmmStage1SignData3 ++ (bittt_node_rmpppmmmmmStage1SignData4 ++ (bittt_node_rmpppmmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts0 steps = some bittt_node_rmpppmmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmStage1Signs4_checked (bittt_node_rmpppmmmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmmStage1Area_checked : bittt_node_rmpppmmmmmStage1.area.check .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmStage1.coordinate.factors (0,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage1Factors_checked : bittt_node_rmpppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmmStage1.area.records) = true := by
  apply list_all_of_slices [(0, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmStage1Factors0_checked]

def bittt_node_rmpppmmmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmmStage1.coordinate.updates.drop 0).take 1
def bittt_node_rmpppmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1CutData1 = some bittt_node_rmpppmmmmmStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmmStage1.coordinate.final := by
  exact bittt_node_rmpppmmmmmStage1Cut1_checked

theorem bittt_node_rmpppmmmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmmStage1Input bittt_node_rmpppmmmmmStage1Facts5 bittt_node_rmpppmmmmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmStage1Factors_checked bittt_node_rmpppmmmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmmStage1_checked : bittt_node_rmpppmmmmmStage1.check .bittt bittt_node_rmpppmmmmmStage1Input (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmStage1Signs_checked bittt_node_rmpppmmmmmStage1Area_checked (bittt_node_rmpppmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
