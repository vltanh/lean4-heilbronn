module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmpmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨5, 0, 1, 3, 6⟩ ((0, 3, 5), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 7, 8⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (709690549) 1000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (121173827) 200000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 1, 8) 5), [37, 16, 11], ⟨areaIndex (0, 1, 5), false, ((mkRat (348077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 19, 4, 39], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 7, 19, 4, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 4⟩), [19, 2, 14, 49, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (46731) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 13, 48, 0, 7, 12, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [9, 19, 32, 7, 10, 18, 45], ⟨areaIndex (0, 6, 7), true, ((mkRat (34199) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 8), [9, 20, 33, 7, 11, 18, 45], ⟨areaIndex (0, 6, 8), true, ((mkRat (34199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [51, 8, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [19, 7, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [20, 7, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [5, 6] false), [36], ⟨areaIndex (0, 4, 9), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 7, false⟩, [37, 16, 11, 0, 55, 50, 22], ⟨areaIndex (3, 5, 7), true, ((mkRat (12439) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [37, 16, 11, 0, 41, 43], ⟨areaIndex (4, 5, 8), false, ((mkRat (715747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [46, 31, 24, 21, 45, 59], ⟨areaIndex (4, 5, 9), false, ((mkRat (43867) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [59, 33, 28, 25, 36, 47, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (795653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [59, 33, 28, 25, 7, 8, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (215537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [60, 34, 29, 25, 19, 58, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (29627) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 3) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (20164) 15625)⟩, [19, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [61, 15, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (609653) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [7, 33, 20, 9, 56, 25, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (158527) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 35, 19, 53, 55, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (8469) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [61, 15, 9, 0, 55, 64, 63], ⟨areaIndex (3, 5, 7), true, ((mkRat (61759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 2, false⟩, [45, 25, 66, 18, 4, 5, 6], ⟨areaIndex (0, 2, 6), true, ((mkRat (64421) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [59, 33, 28, 25, 36, 65, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (392207) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [60, 34, 29, 25, 19, 68, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (121689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [70, 15, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (299207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [70, 15, 9, 0, 55, 64, 71], ⟨areaIndex (3, 5, 7), true, ((mkRat (1969) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [59, 33, 28, 25, 36, 72, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (782953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [60, 34, 29, 25, 19, 73, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (6101) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [74, 15, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (596953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [74, 15, 9, 0, 55, 64, 75], ⟨areaIndex (3, 5, 7), true, ((mkRat (126277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [59, 33, 28, 25, 36, 76, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (782763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [60, 34, 29, 25, 19, 77, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (61027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [78, 15, 9, 0, 55, 64, 79], ⟨areaIndex (3, 5, 7), true, ((mkRat (3947) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [60, 34, 29, 25, 19, 80, 23], ⟨areaIndex (3, 6, 7), true, ((mkRat (61029) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 54 (0, 1, 3) false, [((mkRat (-71071) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 3 (0, 1, 8) false, [((mkRat (-279) 1000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 26 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 69 (0, 2, 6) true, [((mkRat (-64421) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 66 (3, 5, 6) false, [((mkRat (-158527) 1000000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 57 (0, 4, 9) false, [((mkRat (-170789) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 27 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 11 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 62 (0, 3, 6) true, [((mkRat (-215537) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 52 (0, 6, 7) false, [((mkRat (-34199) 250000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 53 (0, 6, 8) false, [((mkRat (-34199) 250000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 12 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 81 (3, 6, 7) false, [((mkRat (-61029) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 30 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 67 (3, 6, 8) false, [((mkRat (-8469) 62500), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 0, true, ((mkRat (71071) 250000))⟩,
    ⟨1, 0, true, ((mkRat (316271) 1000000))⟩,
    ⟨2, 5, false, ((mkRat (134853) 200000))⟩,
    ⟨3, 7, true, ((mkRat (64421) 500000))⟩,
    ⟨4, 6, true, ((mkRat (279) 1000))⟩,
    ⟨5, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨6, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨7, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨8, 5, true, ((mkRat (57873) 500000))⟩,
    ⟨9, 7, true, ((mkRat (28693) 200000))⟩,
    ⟨10, 12, true, ((mkRat (73833) 200000))⟩,
    ⟨11, 12, true, ((mkRat (10213) 25000))⟩,
    ⟨12, 5, true, ((mkRat (16903) 100000))⟩,
    ⟨13, 7, true, ((mkRat (60371) 250000))⟩,
    ⟨14, 7, true, ((mkRat (49713) 200000))⟩,
    ⟨15, 7, true, ((mkRat (34589) 100000))⟩,
    ⟨16, 10, true, ((mkRat (73047) 125000))⟩,
    ⟨17, 12, true, ((mkRat (460951) 1000000))⟩,
    ⟨18, 4, false, ((mkRat (381343) 500000))⟩,
    ⟨19, 4, false, ((mkRat (73797) 100000))⟩,
    ⟨20, 6, false, ((mkRat (211333) 250000))⟩,
    ⟨4, 0, true, ((mkRat (330047) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨21, 13, false, ((mkRat (849659) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (163549) 200000))⟩,
    ⟨17, 12, true, ((mkRat (463079) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (170591) 500000))⟩,
    ⟨5, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨7, 13, true, ((mkRat (306297) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (849383) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (464839) 1000000))⟩],
    [((mkRat (170591) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (73797) 100000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (163549) 200000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (464839) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (849383) 1000000))]⟩⟩

def bittt_node_rmmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-762428799) 45350000000)),
    .box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-27896893883) 226750000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 0, ((0, 3, 5), true)⟩ 0 2 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (32788164969) 50000000000)),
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
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 3, 5) true .box, ((mkRat (41601) 62500))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (53869466781) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (4405837993) 5668750000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (40684458431) 50000000000)))], #[⟨.relation (.six 3 4 0 5 6 8), [5, 10, 19, 2, 6, 9, 26], ⟨areaIndex (0, 6, 8), true, ((mkRat (144793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [10, 2, 24], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 1, false⟩, [24, 16, 29, 4, 21, 22], ⟨areaIndex (0, 1, 6), false, ((mkRat (698747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [27, 18, 15, 11, 2, 30], ⟨areaIndex (0, 3, 9), true, ((mkRat (146701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 9, false⟩, [31, 8, 5, 0, 32, 7, 13], ⟨areaIndex (3, 5, 9), true, ((mkRat (100147) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [15, 33, 20], ⟨areaIndex (3, 5, 8), true, ((mkRat (286147) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 14 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 5, 8) false, [((mkRat (-286147) 1000000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 12 (3, 6, 8) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 29 (0, 6, 8) false, [((mkRat (-144793) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 3]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 6, 5, 0), true, ((mkRat (2641) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 19, (mkRat (93) 1000)⟩, ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 30, (mkRat (145507) 500000)⟩, ⟨.record 28, (mkRat (40684458431) 50000000000)⟩, ⟨.record 3, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (53869466781) 100000000000)⟩⟩, false, ⟨.record 23, (mkRat (41601) 62500)⟩⟩, [((mkRat (323761) 250000), [2, 4]), ((mkRat (-41601) 62500), [2, 10]), ((mkRat (-323761) 250000), [4, 11]), ((mkRat (-323761) 250000), [5]), ((mkRat (323761) 250000), [5, 10]), ((mkRat (41601) 62500), [11])]⟩,
    ⟨.endpoint 1 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 5 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩],
    [⟨0, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨1, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (424577) 500000))⟩,
    ⟨3, 4, false, ((mkRat (683483) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (131907) 200000))⟩,
    ⟨5, 7, true, ((mkRat (70991) 200000))⟩,
    ⟨6, 12, true, ((mkRat (233147) 500000))⟩,
    ⟨7, 4, false, ((mkRat (592171) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (16921) 40000))⟩,
    ⟨0, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨1, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (169793) 200000))⟩,
    ⟨9, 5, true, ((mkRat (9553) 50000))⟩,
    ⟨4, 6, false, ((mkRat (658357) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (467497) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (2733) 5000))⟩,
    ⟨8, 0, true, ((mkRat (211891) 500000))⟩,
    ⟨0, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨1, 13, true, ((mkRat (313381) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (848809) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (191401) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (467689) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (109179) 200000))⟩],
    [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]⟩⟩

def bittt_node_rmmpmmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmmpmmStage0Facts0 : List SFact := (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmpmmStage0SignData1 : List SignStep := (bittt_node_rmmpmmStage0.signs.drop 0).take 8
def bittt_node_rmmpmmStage0Facts1 : List SFact := bittt_node_rmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage0Facts0
theorem bittt_node_rmmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts0 bittt_node_rmmpmmStage0SignData1 = some bittt_node_rmmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpmmStage0SignData2 : List SignStep := (bittt_node_rmmpmmStage0.signs.drop 8).take 8
def bittt_node_rmmpmmStage0Facts2 : List SFact := bittt_node_rmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage0Facts1
theorem bittt_node_rmmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts1 bittt_node_rmmpmmStage0SignData2 = some bittt_node_rmmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpmmStage0SignData3 : List SignStep := (bittt_node_rmmpmmStage0.signs.drop 16).take 8
def bittt_node_rmmpmmStage0Facts3 : List SFact := bittt_node_rmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage0Facts2
theorem bittt_node_rmmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts2 bittt_node_rmmpmmStage0SignData3 = some bittt_node_rmmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpmmStage0SignData4 : List SignStep := (bittt_node_rmmpmmStage0.signs.drop 24).take 8
def bittt_node_rmmpmmStage0Facts4 : List SFact := bittt_node_rmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage0Facts3
theorem bittt_node_rmmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts3 bittt_node_rmmpmmStage0SignData4 = some bittt_node_rmmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpmmStage0SignData5 : List SignStep := (bittt_node_rmmpmmStage0.signs.drop 32).take 4
def bittt_node_rmmpmmStage0Facts5 : List SFact := bittt_node_rmmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage0Facts4
theorem bittt_node_rmmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts4 bittt_node_rmmpmmStage0SignData5 = some bittt_node_rmmpmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts0 bittt_node_rmmpmmStage0.signs = some bittt_node_rmmpmmStage0Facts5 := by
  let chunks := bittt_node_rmmpmmStage0SignData1 ++ (bittt_node_rmmpmmStage0SignData2 ++ (bittt_node_rmmpmmStage0SignData3 ++ (bittt_node_rmmpmmStage0SignData4 ++ (bittt_node_rmmpmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts0 steps = some bittt_node_rmmpmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmpmmStage0Signs4_checked (bittt_node_rmmpmmStage0Signs5_checked)))))

theorem bittt_node_rmmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmpmmStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Seeds_checked : bittt_node_rmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage0Seeds0_checked, bittt_node_rmmpmmStage0Seeds1_checked, bittt_node_rmmpmmStage0Seeds2_checked, bittt_node_rmmpmmStage0Seeds3_checked, bittt_node_rmmpmmStage0Seeds4_checked, bittt_node_rmmpmmStage0Seeds5_checked]

def bittt_node_rmmpmmStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨147, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨148, false, ((mkRat (121173827) 200000000))⟩,
    ⟨234, false, ((mkRat (22557383) 28343750))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨15, false, ((mkRat (348077) 500000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨37, true, ((mkRat (65267) 500000))⟩,
    ⟨137, true, ((mkRat (46731) 500000))⟩,
    ⟨135, true, ((mkRat (24571) 250000))⟩,
    ⟨67, true, ((mkRat (34199) 250000))⟩,
    ⟨68, true, ((mkRat (34199) 250000))⟩,
    ⟨13, true, ((mkRat (71071) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨49, true, ((mkRat (170789) 500000))⟩,
    ⟨357, true, ((mkRat (12439) 125000))⟩,
    ⟨458, false, ((mkRat (715747) 1000000))⟩,
    ⟨459, false, ((mkRat (43867) 62500))⟩,
    ⟨16, false, ((mkRat (795653) 1000000))⟩,
    ⟨36, true, ((mkRat (215537) 1000000))⟩,
    ⟨367, true, ((mkRat (29627) 250000))⟩,
    ⟨137, true, ((mkRat (125567) 1000000))⟩,
    ⟨15, false, ((mkRat (609653) 1000000))⟩,
    ⟨356, true, ((mkRat (158527) 1000000))⟩,
    ⟨368, true, ((mkRat (8469) 62500))⟩,
    ⟨357, true, ((mkRat (61759) 500000))⟩,
    ⟨26, true, ((mkRat (64421) 500000))⟩,
    ⟨16, false, ((mkRat (392207) 500000))⟩,
    ⟨367, true, ((mkRat (121689) 1000000))⟩,
    ⟨15, false, ((mkRat (299207) 500000))⟩,
    ⟨357, true, ((mkRat (1969) 15625))⟩,
    ⟨16, false, ((mkRat (782953) 1000000))⟩,
    ⟨367, true, ((mkRat (6101) 50000))⟩,
    ⟨15, false, ((mkRat (596953) 1000000))⟩,
    ⟨357, true, ((mkRat (126277) 1000000))⟩,
    ⟨16, false, ((mkRat (782763) 1000000))⟩,
    ⟨367, true, ((mkRat (61027) 500000))⟩,
    ⟨357, true, ((mkRat (3947) 31250))⟩,
    ⟨367, true, ((mkRat (61029) 500000))⟩]
theorem bittt_node_rmmpmmStage0Records_eq : bittt_node_rmmpmmStage0Records = bittt_node_rmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmStage0Area0_checked :
    bittt_node_rmmpmmStage0.area.checkSlice .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Area1_checked :
    bittt_node_rmmpmmStage0.area.checkSlice .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Area2_checked :
    bittt_node_rmmpmmStage0.area.checkSlice .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records (24,11) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Area_checked :
    bittt_node_rmmpmmStage0.area.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmStage0Records [(0, 12), (12, 12), (24, 11)] bittt_node_rmmpmmStage0Records_eq (by decide +kernel) bittt_node_rmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage0Area0_checked, bittt_node_rmmpmmStage0Area1_checked, bittt_node_rmmpmmStage0Area2_checked]

theorem bittt_node_rmmpmmStage0Factors0_checked :
    (listSlice bittt_node_rmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Factors1_checked :
    (listSlice bittt_node_rmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Factors2_checked :
    (listSlice bittt_node_rmmpmmStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Factors_checked : bittt_node_rmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage0Factors0_checked, bittt_node_rmmpmmStage0Factors1_checked, bittt_node_rmmpmmStage0Factors2_checked]

def bittt_node_rmmpmmStage0CutData1 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmStage0CutBox1 : Box := [((mkRat (316271) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (64421) 500000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0CutData1 = some bittt_node_rmmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData2 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmStage0CutBox2 : Box := [((mkRat (316271) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (57873) 500000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (64421) 500000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox1 bittt_node_rmmpmmStage0CutData2 = some bittt_node_rmmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData3 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmStage0CutBox3 : Box := [((mkRat (316271) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (60371) 250000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (10213) 25000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox2 bittt_node_rmmpmmStage0CutData3 = some bittt_node_rmmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData4 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmmStage0CutBox4 : Box := [((mkRat (316271) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (381343) 500000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (460951) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rmmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox3 bittt_node_rmmpmmStage0CutData4 = some bittt_node_rmmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData5 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpmmStage0CutBox5 : Box := [((mkRat (330047) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (73797) 100000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (211333) 250000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (460951) 1000000), (mkRat (893611) 1000000)), ((mkRat (59327) 200000), (mkRat (882153) 1000000))]
theorem bittt_node_rmmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox4 bittt_node_rmmpmmStage0CutData5 = some bittt_node_rmmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData6 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpmmStage0CutBox6 : Box := [((mkRat (170591) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (73797) 100000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (163549) 200000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (463079) 1000000), (mkRat (893611) 1000000)), ((mkRat (75481) 250000), (mkRat (849659) 1000000))]
theorem bittt_node_rmmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox5 bittt_node_rmmpmmStage0CutData6 = some bittt_node_rmmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpmmStage0CutData7 : List Cut := (bittt_node_rmmpmmStage0.coordinate.updates.drop 30).take 4
def bittt_node_rmmpmmStage0CutBox7 : Box := [((mkRat (170591) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (73797) 100000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (163549) 200000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (464839) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (849383) 1000000))]
theorem bittt_node_rmmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0CutBox6 bittt_node_rmmpmmStage0CutData7 = some bittt_node_rmmpmmStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rmmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0.coordinate.updates = some bittt_node_rmmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmpmmStage0CutData1 ++ (bittt_node_rmmpmmStage0CutData2 ++ (bittt_node_rmmpmmStage0CutData3 ++ (bittt_node_rmmpmmStage0CutData4 ++ (bittt_node_rmmpmmStage0CutData5 ++ (bittt_node_rmmpmmStage0CutData6 ++ (bittt_node_rmmpmmStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rmmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmStage0CutBox7 = bittt_node_rmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0Input updates = some bittt_node_rmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpmmStage0Cut6_checked (bittt_node_rmmpmmStage0Cut7_checked))))))))

theorem bittt_node_rmmpmmStage0Coordinate_checked :
    bittt_node_rmmpmmStage0.coordinate.check .bittt bittt_node_rmmpmmStage0Input bittt_node_rmmpmmStage0Facts5 bittt_node_rmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmStage0Factors_checked bittt_node_rmmpmmStage0Cuts_checked

theorem bittt_node_rmmpmmStage0_checked : bittt_node_rmmpmmStage0.check .bittt bittt_node_rmmpmmStage0Input (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmStage0Signs_checked bittt_node_rmmpmmStage0Area_checked (bittt_node_rmmpmmStage0Records_eq ▸ bittt_node_rmmpmmStage0Coordinate_checked)

def bittt_node_rmmpmmStage1Input : Box := [((mkRat (170591) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (73797) 100000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (163549) 200000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (464839) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (849383) 1000000))]

def bittt_node_rmmpmmStage1Facts0 : List SFact := (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmpmmStage1SignData1 : List SignStep := (bittt_node_rmmpmmStage1.signs.drop 0).take 8
def bittt_node_rmmpmmStage1Facts1 : List SFact := bittt_node_rmmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage1Facts0
theorem bittt_node_rmmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts0 bittt_node_rmmpmmStage1SignData1 = some bittt_node_rmmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmpmmStage1SignData2 : List SignStep := (bittt_node_rmmpmmStage1.signs.drop 8).take 8
def bittt_node_rmmpmmStage1Facts2 : List SFact := bittt_node_rmmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage1Facts1
theorem bittt_node_rmmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts1 bittt_node_rmmpmmStage1SignData2 = some bittt_node_rmmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmpmmStage1SignData3 : List SignStep := (bittt_node_rmmpmmStage1.signs.drop 16).take 8
def bittt_node_rmmpmmStage1Facts3 : List SFact := bittt_node_rmmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage1Facts2
theorem bittt_node_rmmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts2 bittt_node_rmmpmmStage1SignData3 = some bittt_node_rmmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmpmmStage1SignData4 : List SignStep := (bittt_node_rmmpmmStage1.signs.drop 24).take 8
def bittt_node_rmmpmmStage1Facts4 : List SFact := bittt_node_rmmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage1Facts3
theorem bittt_node_rmmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts3 bittt_node_rmmpmmStage1SignData4 = some bittt_node_rmmpmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmpmmStage1SignData5 : List SignStep := (bittt_node_rmmpmmStage1.signs.drop 32).take 8
def bittt_node_rmmpmmStage1Facts5 : List SFact := bittt_node_rmmpmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmStage1Facts4
theorem bittt_node_rmmpmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts4 bittt_node_rmmpmmStage1SignData5 = some bittt_node_rmmpmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts0 bittt_node_rmmpmmStage1.signs = some bittt_node_rmmpmmStage1Facts5 := by
  let chunks := bittt_node_rmmpmmStage1SignData1 ++ (bittt_node_rmmpmmStage1SignData2 ++ (bittt_node_rmmpmmStage1SignData3 ++ (bittt_node_rmmpmmStage1SignData4 ++ (bittt_node_rmmpmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts0 steps = some bittt_node_rmmpmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmpmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmpmmStage1Signs4_checked (bittt_node_rmmpmmStage1Signs5_checked)))))

theorem bittt_node_rmmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmpmmStage1.area.seeds (24,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Seeds_checked : bittt_node_rmmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage1Seeds0_checked, bittt_node_rmmpmmStage1Seeds1_checked, bittt_node_rmmpmmStage1Seeds2_checked, bittt_node_rmmpmmStage1Seeds3_checked]

def bittt_node_rmmpmmStage1Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨35, false, ((mkRat (41601) 62500))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨58, false, ((mkRat (53869466781) 100000000000))⟩,
    ⟨345, false, ((mkRat (4405837993) 5668750000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (40684458431) 50000000000))⟩,
    ⟨68, true, ((mkRat (144793) 1000000))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨16, false, ((mkRat (698747) 1000000))⟩,
    ⟨39, true, ((mkRat (146701) 1000000))⟩,
    ⟨359, true, ((mkRat (100147) 1000000))⟩,
    ⟨358, true, ((mkRat (286147) 1000000))⟩]
theorem bittt_node_rmmpmmStage1Records_eq : bittt_node_rmmpmmStage1Records = bittt_node_rmmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmStage1Area0_checked :
    bittt_node_rmmpmmStage1.area.checkSlice .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 bittt_node_rmmpmmStage1Records (0,6) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Area_checked :
    bittt_node_rmmpmmStage1.area.check .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmStage1Records [(0, 6)] bittt_node_rmmpmmStage1Records_eq (by decide +kernel) bittt_node_rmmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage1Area0_checked]

theorem bittt_node_rmmpmmStage1Factors0_checked :
    (listSlice bittt_node_rmmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 bittt_node_rmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Factors1_checked :
    (listSlice bittt_node_rmmpmmStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 bittt_node_rmmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Factors_checked : bittt_node_rmmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 bittt_node_rmmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmStage1Factors0_checked, bittt_node_rmmpmmStage1Factors1_checked]

def bittt_node_rmmpmmStage1CutData1 : List Cut := (bittt_node_rmmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmStage1CutBox1 : Box := [((mkRat (170591) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (683483) 1000000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (131907) 200000)), ((mkRat (34589) 100000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (464839) 1000000), (mkRat (442811) 500000)), ((mkRat (309913) 1000000), (mkRat (424577) 500000))]
theorem bittt_node_rmmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1CutData1 = some bittt_node_rmmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmStage1CutData2 : List Cut := (bittt_node_rmmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmStage1CutBox2 : Box := [((mkRat (16921) 40000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (592171) 1000000)), ((mkRat (16903) 100000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (131907) 200000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (233147) 500000), (mkRat (110329) 125000)), ((mkRat (309913) 1000000), (mkRat (424577) 500000))]
theorem bittt_node_rmmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1CutBox1 bittt_node_rmmpmmStage1CutData2 = some bittt_node_rmmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmStage1CutData3 : List Cut := (bittt_node_rmmpmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmStage1CutBox3 : Box := [((mkRat (16921) 40000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (592171) 1000000)), ((mkRat (9553) 50000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467497) 1000000), (mkRat (110329) 125000)), ((mkRat (312903) 1000000), (mkRat (169793) 200000))]
theorem bittt_node_rmmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1CutBox2 bittt_node_rmmpmmStage1CutData3 = some bittt_node_rmmpmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmStage1CutData4 : List Cut := (bittt_node_rmmpmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmmStage1CutBox4 : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (2733) 5000)), ((mkRat (9553) 50000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467497) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmStage1Cut4_checked : fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1CutBox3 bittt_node_rmmpmmStage1CutData4 = some bittt_node_rmmpmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmpmmStage1CutData5 : List Cut := (bittt_node_rmmpmmStage1.coordinate.updates.drop 20).take 3
def bittt_node_rmmpmmStage1CutBox5 : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmStage1Cut5_checked : fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1CutBox4 bittt_node_rmmpmmStage1CutData5 = some bittt_node_rmmpmmStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rmmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1.coordinate.updates = some bittt_node_rmmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmpmmStage1CutData1 ++ (bittt_node_rmmpmmStage1CutData2 ++ (bittt_node_rmmpmmStage1CutData3 ++ (bittt_node_rmmpmmStage1CutData4 ++ (bittt_node_rmmpmmStage1CutData5))))
  have hUpdates : chunks = bittt_node_rmmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmStage1CutBox5 = bittt_node_rmmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1Input updates = some bittt_node_rmmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmpmmStage1Cut4_checked (bittt_node_rmmpmmStage1Cut5_checked))))))

theorem bittt_node_rmmpmmStage1Coordinate_checked :
    bittt_node_rmmpmmStage1.coordinate.check .bittt bittt_node_rmmpmmStage1Input bittt_node_rmmpmmStage1Facts5 bittt_node_rmmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmStage1Factors_checked bittt_node_rmmpmmStage1Cuts_checked

theorem bittt_node_rmmpmmStage1_checked : bittt_node_rmmpmmStage1.check .bittt bittt_node_rmmpmmStage1Input (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmStage1Signs_checked bittt_node_rmmpmmStage1Area_checked (bittt_node_rmmpmmStage1Records_eq ▸ bittt_node_rmmpmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
