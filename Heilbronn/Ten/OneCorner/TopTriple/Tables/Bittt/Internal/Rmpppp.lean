module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (16795979453) 226750000000)),
    .box (0, 4, 9) false ((mkRat (3360340687) 45350000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 4), [5], 6, ((0, 4, 6), false)⟩ false ((mkRat (91249) 226750)),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨4, 0, 1, 5, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [26, 11, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 9, 0, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 9, 1, 26], ⟨areaIndex (0, 3, 5), true, ((mkRat (17703) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 29, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 31, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 4) true), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [15, 27], ⟨areaIndex (2, 4, 8), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 32, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 34, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [35, 3, 9, 34, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 36, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 37, 35], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 38, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 39, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [40, 3, 9, 39, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 41, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 42, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 43, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 44, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [45, 3, 9, 44, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 46, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 47, 45], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 48, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 49, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [50, 3, 9, 49, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 51, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 52, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 53, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 54, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [55, 3, 9, 54, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 56, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 57, 55], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 58, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 59, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [60, 3, 9, 59, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 61, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 62, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 63, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 64, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [65, 3, 9, 64, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 66, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [26, 11, 9, 3, 67, 65], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [10, 68, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 69, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [70, 3, 9, 69, 26], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [10, 71, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 72, 25], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 73 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 72 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 1 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 33 (2, 4, 8) false, [((mkRat (-125567) 1000000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 15 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 22 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 28 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 71 (0, 2, 5) true, [((mkRat (-2309) 15625), []), (1, [1, 5])]⟩,
    ⟨.endpoint 11 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 4 (0, 1, 6) false, [((mkRat (-279) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 20 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 16 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 23 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 17 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 30 (0, 3, 5) true, [((mkRat (-17703) 50000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 9 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 12 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 18 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 0, true, ((mkRat (20861) 62500))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 0, true, ((mkRat (347) 500))⟩,
    ⟨3, 3, true, ((mkRat (279) 1000))⟩,
    ⟨4, 10, true, ((mkRat (404567) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (680281) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (239981) 500000))⟩,
    ⟨6, 10, true, ((mkRat (586607) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (628209) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (38981) 125000))⟩,
    ⟨9, 5, true, ((mkRat (2309) 15625))⟩,
    ⟨10, 5, false, ((mkRat (768899) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (279) 1000))⟩,
    ⟨12, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨13, 13, false, ((mkRat (446549) 500000))⟩,
    ⟨14, 12, true, ((mkRat (93303) 200000))⟩,
    ⟨14, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨15, 13, false, ((mkRat (12983) 15625))⟩,
    ⟨16, 12, false, ((mkRat (861687) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (333009) 500000))⟩,
    ⟨18, 5, true, ((mkRat (362709) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (118947) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (108211) 500000))⟩,
    ⟨20, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨21, 2, false, ((mkRat (248261) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (99259) 125000))⟩,
    ⟨22, 11, true, ((mkRat (185237) 250000))⟩,
    ⟨23, 1, true, ((mkRat (74921) 200000))⟩,
    ⟨24, 1, false, ((mkRat (929921) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨7, 9, false, ((mkRat (844343) 1000000))⟩,
    ⟨26, 1, false, ((mkRat (896613) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (55541) 62500))⟩,
    ⟨14, 12, true, ((mkRat (128987) 250000))⟩,
    ⟨14, 13, true, ((mkRat (395981) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (409929) 500000))⟩,
    ⟨16, 12, false, ((mkRat (428099) 500000))⟩,
    ⟨17, 7, false, ((mkRat (304317) 500000))⟩,
    ⟨22, 8, true, ((mkRat (795239) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (46401) 62500))⟩,
    ⟨23, 2, true, ((mkRat (103723) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (87443) 100000))⟩,
    ⟨5, 9, true, ((mkRat (98137) 200000))⟩,
    ⟨6, 10, true, ((mkRat (590287) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (843811) 1000000))⟩,
    ⟨27, 6, false, ((mkRat (888303) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (21107) 40000))⟩,
    ⟨14, 13, true, ((mkRat (411471) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (817143) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (426561) 500000))⟩,
    ⟨19, 7, true, ((mkRat (60969) 500000))⟩,
    ⟨21, 3, false, ((mkRat (49409) 125000))⟩,
    ⟨22, 8, true, ((mkRat (801843) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (753671) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (888303) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843811) 1000000)), ((mkRat (590287) 1000000), (mkRat (87443) 100000)), ((mkRat (753671) 1000000), 1), ((mkRat (21107) 40000), (mkRat (426561) 500000)), ((mkRat (411471) 1000000), (mkRat (817143) 1000000))]⟩⟩

def bittt_node_rmppppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-99837039579) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-2401501347) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-25585156513) 125000000000)),
    .box (0, 5, 7) false ((mkRat (-46998543511) 250000000000)),
    .box (0, 5, 8) false ((mkRat (-28204915987) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-16761179501) 250000000000)),
    .box (1, 2, 9) true ((mkRat (7752277) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (5994452957) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-2440694471) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-16934482221) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-52178192521) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-218906591557) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (3797188301) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-106833072071) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-91358000043) 500000000000)),
    .box (4, 5, 6) true ((mkRat (-1866240011) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-121893367321) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-63302440153) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (39056940187) 500000000000)),
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (250927371) 1000000000)),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (17314318021) 100000000000))),
    (.floor (0, 3, 5) true, ((mkRat (204236428929) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [7, 3, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (359143) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [4, 8, 15, 22, 5, 7, 21], ⟨areaIndex (0, 5, 6), true, ((mkRat (111411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [10, 1, 23], ⟨areaIndex (0, 1, 6), true, ((mkRat (297411) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 19 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 9 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 24 (0, 1, 6) false, [((mkRat (-297411) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 20 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 18 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 15 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 6 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 11 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 12 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 13 (3, 4, 8) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 0, true, ((mkRat (705843) 1000000))⟩,
    ⟨1, 10, false, ((mkRat (43717) 50000))⟩,
    ⟨2, 9, false, ((mkRat (843787) 1000000))⟩,
    ⟨3, 5, false, ((mkRat (764719) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (885869) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (297411) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (529859) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (207647) 500000))⟩,
    ⟨7, 13, false, ((mkRat (816661) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (170511) 200000))⟩,
    ⟨9, 7, false, ((mkRat (592653) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (15481) 125000))⟩,
    ⟨11, 4, false, ((mkRat (209273) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (235281) 500000))⟩,
    ⟨12, 8, true, ((mkRat (400931) 500000))⟩,
    ⟨12, 11, true, ((mkRat (376847) 500000))⟩,
    ⟨13, 1, false, ((mkRat (895777) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (88523) 100000))⟩,
    ⟨6, 12, true, ((mkRat (530247) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (415999) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (816577) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (106557) 125000))⟩,
    ⟨9, 7, false, ((mkRat (589539) 1000000))⟩,
    ⟨14, 2, true, ((mkRat (5191) 50000))⟩,
    ⟨1, 10, false, ((mkRat (874319) 1000000))⟩,
    ⟨15, 9, true, ((mkRat (245391) 500000))⟩,
    ⟨16, 10, true, ((mkRat (590321) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (265171) 500000))⟩,
    ⟨6, 13, true, ((mkRat (2081) 5000))⟩,
    ⟨7, 13, false, ((mkRat (816557) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (426209) 500000))⟩,
    ⟨10, 7, true, ((mkRat (123877) 1000000))⟩,
    ⟨17, 3, false, ((mkRat (395207) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (400961) 500000))⟩,
    ⟨12, 11, true, ((mkRat (188449) 250000))⟩],
    [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]⟩⟩

def bittt_node_rmppppStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmppppStage0Facts0 : List SFact := (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmppppStage0SignData1 : List SignStep := (bittt_node_rmppppStage0.signs.drop 0).take 8
def bittt_node_rmppppStage0Facts1 : List SFact := bittt_node_rmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage0Facts0
theorem bittt_node_rmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts0 bittt_node_rmppppStage0SignData1 = some bittt_node_rmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmppppStage0SignData2 : List SignStep := (bittt_node_rmppppStage0.signs.drop 8).take 8
def bittt_node_rmppppStage0Facts2 : List SFact := bittt_node_rmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage0Facts1
theorem bittt_node_rmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts1 bittt_node_rmppppStage0SignData2 = some bittt_node_rmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmppppStage0SignData3 : List SignStep := (bittt_node_rmppppStage0.signs.drop 16).take 8
def bittt_node_rmppppStage0Facts3 : List SFact := bittt_node_rmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage0Facts2
theorem bittt_node_rmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts2 bittt_node_rmppppStage0SignData3 = some bittt_node_rmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmppppStage0SignData4 : List SignStep := (bittt_node_rmppppStage0.signs.drop 24).take 8
def bittt_node_rmppppStage0Facts4 : List SFact := bittt_node_rmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage0Facts3
theorem bittt_node_rmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts3 bittt_node_rmppppStage0SignData4 = some bittt_node_rmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmppppStage0SignData5 : List SignStep := (bittt_node_rmppppStage0.signs.drop 32).take 4
def bittt_node_rmppppStage0Facts5 : List SFact := bittt_node_rmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage0Facts4
theorem bittt_node_rmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts4 bittt_node_rmppppStage0SignData5 = some bittt_node_rmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts0 bittt_node_rmppppStage0.signs = some bittt_node_rmppppStage0Facts5 := by
  let chunks := bittt_node_rmppppStage0SignData1 ++ (bittt_node_rmppppStage0SignData2 ++ (bittt_node_rmppppStage0SignData3 ++ (bittt_node_rmppppStage0SignData4 ++ (bittt_node_rmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts0 steps = some bittt_node_rmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmppppStage0Signs1_checked (replaySigns_compose bittt_node_rmppppStage0Signs2_checked (replaySigns_compose bittt_node_rmppppStage0Signs3_checked (replaySigns_compose bittt_node_rmppppStage0Signs4_checked (bittt_node_rmppppStage0Signs5_checked)))))

theorem bittt_node_rmppppStage0Seeds0_checked :
    (listSlice bittt_node_rmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Seeds1_checked :
    (listSlice bittt_node_rmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Seeds2_checked :
    (listSlice bittt_node_rmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Seeds3_checked :
    (listSlice bittt_node_rmppppStage0.area.seeds (24,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Seeds_checked : bittt_node_rmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage0Seeds0_checked, bittt_node_rmppppStage0Seeds1_checked, bittt_node_rmppppStage0Seeds2_checked, bittt_node_rmppppStage0Seeds3_checked]

def bittt_node_rmppppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (17703) 50000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨248, true, ((mkRat (125567) 1000000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩]
theorem bittt_node_rmppppStage0Records_eq : bittt_node_rmppppStage0Records = bittt_node_rmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppStage0Area0_checked :
    bittt_node_rmppppStage0.area.checkSlice .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Area1_checked :
    bittt_node_rmppppStage0.area.checkSlice .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Area2_checked :
    bittt_node_rmppppStage0.area.checkSlice .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Area3_checked :
    bittt_node_rmppppStage0.area.checkSlice .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records (36,10) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Area_checked :
    bittt_node_rmppppStage0.area.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 10)] bittt_node_rmppppStage0Records_eq (by decide +kernel) bittt_node_rmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage0Area0_checked, bittt_node_rmppppStage0Area1_checked, bittt_node_rmppppStage0Area2_checked, bittt_node_rmppppStage0Area3_checked]

theorem bittt_node_rmppppStage0Factors0_checked :
    (listSlice bittt_node_rmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Factors1_checked :
    (listSlice bittt_node_rmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Factors2_checked :
    (listSlice bittt_node_rmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Factors3_checked :
    (listSlice bittt_node_rmppppStage0.coordinate.factors (24,4)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage0Factors_checked : bittt_node_rmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage0Factors0_checked, bittt_node_rmppppStage0Factors1_checked, bittt_node_rmppppStage0Factors2_checked, bittt_node_rmppppStage0Factors3_checked]

def bittt_node_rmppppStage0CutData1 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppppStage0Cut1_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0Input bittt_node_rmppppStage0CutData1 = some bittt_node_rmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppppStage0CutData2 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (11027) 12500)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppppStage0Cut2_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox1 bittt_node_rmppppStage0CutData2 = some bittt_node_rmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppppStage0CutData3 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmppppStage0Cut3_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox2 bittt_node_rmppppStage0CutData3 = some bittt_node_rmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppppStage0CutData4 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (38981) 125000)), ((mkRat (2309) 15625), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (93303) 200000), (mkRat (54779) 62500)), ((mkRat (23587) 62500), (mkRat (12983) 15625))]
theorem bittt_node_rmppppStage0Cut4_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox3 bittt_node_rmppppStage0CutData4 = some bittt_node_rmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppppStage0CutData5 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (362709) 1000000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (118947) 1000000), (mkRat (333009) 500000)), ((mkRat (680281) 1000000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (628209) 1000000), 1), ((mkRat (93303) 200000), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (12983) 15625))]
theorem bittt_node_rmppppStage0Cut5_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox4 bittt_node_rmppppStage0CutData5 = some bittt_node_rmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppppStage0CutData6 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), 1), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (118947) 1000000), (mkRat (333009) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (845811) 1000000)), ((mkRat (586607) 1000000), (mkRat (441077) 500000)), ((mkRat (185237) 250000), 1), ((mkRat (93303) 200000), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (12983) 15625))]
theorem bittt_node_rmppppStage0Cut6_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox5 bittt_node_rmppppStage0CutData6 = some bittt_node_rmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppppStage0CutData7 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppppStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (55541) 62500)), ((mkRat (118947) 1000000), (mkRat (333009) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (93303) 200000), (mkRat (861687) 1000000)), ((mkRat (23587) 62500), (mkRat (12983) 15625))]
theorem bittt_node_rmppppStage0Cut7_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox6 bittt_node_rmppppStage0CutData7 = some bittt_node_rmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppppStage0CutData8 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppppStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (93) 1000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (55541) 62500)), ((mkRat (118947) 1000000), (mkRat (304317) 500000)), ((mkRat (99259) 125000), 1), ((mkRat (239981) 500000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (54779) 62500)), ((mkRat (185237) 250000), 1), ((mkRat (128987) 250000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409929) 500000))]
theorem bittt_node_rmppppStage0Cut8_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox7 bittt_node_rmppppStage0CutData8 = some bittt_node_rmppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppppStage0CutData9 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppppStage0CutBox9 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (55541) 62500)), ((mkRat (118947) 1000000), (mkRat (304317) 500000)), ((mkRat (795239) 1000000), 1), ((mkRat (98137) 200000), (mkRat (844343) 1000000)), ((mkRat (586607) 1000000), (mkRat (87443) 100000)), ((mkRat (46401) 62500), 1), ((mkRat (128987) 250000), (mkRat (428099) 500000)), ((mkRat (395981) 1000000), (mkRat (409929) 500000))]
theorem bittt_node_rmppppStage0Cut9_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox8 bittt_node_rmppppStage0CutData9 = some bittt_node_rmppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppppStage0CutData10 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppppStage0CutBox10 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (888303) 1000000)), ((mkRat (118947) 1000000), (mkRat (304317) 500000)), ((mkRat (795239) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843811) 1000000)), ((mkRat (590287) 1000000), (mkRat (87443) 100000)), ((mkRat (46401) 62500), 1), ((mkRat (21107) 40000), (mkRat (428099) 500000)), ((mkRat (411471) 1000000), (mkRat (409929) 500000))]
theorem bittt_node_rmppppStage0Cut10_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox9 bittt_node_rmppppStage0CutData10 = some bittt_node_rmppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppppStage0CutData11 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmppppStage0CutBox11 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (888303) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843811) 1000000)), ((mkRat (590287) 1000000), (mkRat (87443) 100000)), ((mkRat (46401) 62500), 1), ((mkRat (21107) 40000), (mkRat (426561) 500000)), ((mkRat (411471) 1000000), (mkRat (817143) 1000000))]
theorem bittt_node_rmppppStage0Cut11_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox10 bittt_node_rmppppStage0CutData11 = some bittt_node_rmppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmppppStage0CutData12 : List Cut := (bittt_node_rmppppStage0.coordinate.updates.drop 55).take 1
def bittt_node_rmppppStage0CutBox12 : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (888303) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843811) 1000000)), ((mkRat (590287) 1000000), (mkRat (87443) 100000)), ((mkRat (753671) 1000000), 1), ((mkRat (21107) 40000), (mkRat (426561) 500000)), ((mkRat (411471) 1000000), (mkRat (817143) 1000000))]
theorem bittt_node_rmppppStage0Cut12_checked : fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0CutBox11 bittt_node_rmppppStage0CutData12 = some bittt_node_rmppppStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0Input bittt_node_rmppppStage0.coordinate.updates = some bittt_node_rmppppStage0.coordinate.final := by
  let chunks := bittt_node_rmppppStage0CutData1 ++ (bittt_node_rmppppStage0CutData2 ++ (bittt_node_rmppppStage0CutData3 ++ (bittt_node_rmppppStage0CutData4 ++ (bittt_node_rmppppStage0CutData5 ++ (bittt_node_rmppppStage0CutData6 ++ (bittt_node_rmppppStage0CutData7 ++ (bittt_node_rmppppStage0CutData8 ++ (bittt_node_rmppppStage0CutData9 ++ (bittt_node_rmppppStage0CutData10 ++ (bittt_node_rmppppStage0CutData11 ++ (bittt_node_rmppppStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppStage0CutBox12 = bittt_node_rmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0Input updates = some bittt_node_rmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmppppStage0Cut11_checked (bittt_node_rmppppStage0Cut12_checked)))))))))))))

theorem bittt_node_rmppppStage0Coordinate_checked :
    bittt_node_rmppppStage0.coordinate.check .bittt bittt_node_rmppppStage0Input bittt_node_rmppppStage0Facts5 bittt_node_rmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppStage0Factors_checked bittt_node_rmppppStage0Cuts_checked

theorem bittt_node_rmppppStage0_checked : bittt_node_rmppppStage0.check .bittt bittt_node_rmppppStage0Input (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppStage0Signs_checked bittt_node_rmppppStage0Area_checked (bittt_node_rmppppStage0Records_eq ▸ bittt_node_rmppppStage0Coordinate_checked)

def bittt_node_rmppppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (768899) 1000000)), ((mkRat (279) 1000), (mkRat (888303) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843811) 1000000)), ((mkRat (590287) 1000000), (mkRat (87443) 100000)), ((mkRat (753671) 1000000), 1), ((mkRat (21107) 40000), (mkRat (426561) 500000)), ((mkRat (411471) 1000000), (mkRat (817143) 1000000))]

def bittt_node_rmppppStage1Facts0 : List SFact := (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmppppStage1SignData1 : List SignStep := (bittt_node_rmppppStage1.signs.drop 0).take 8
def bittt_node_rmppppStage1Facts1 : List SFact := bittt_node_rmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage1Facts0
theorem bittt_node_rmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts0 bittt_node_rmppppStage1SignData1 = some bittt_node_rmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmppppStage1SignData2 : List SignStep := (bittt_node_rmppppStage1.signs.drop 8).take 8
def bittt_node_rmppppStage1Facts2 : List SFact := bittt_node_rmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage1Facts1
theorem bittt_node_rmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts1 bittt_node_rmppppStage1SignData2 = some bittt_node_rmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmppppStage1SignData3 : List SignStep := (bittt_node_rmppppStage1.signs.drop 16).take 8
def bittt_node_rmppppStage1Facts3 : List SFact := bittt_node_rmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage1Facts2
theorem bittt_node_rmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts2 bittt_node_rmppppStage1SignData3 = some bittt_node_rmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmppppStage1SignData4 : List SignStep := (bittt_node_rmppppStage1.signs.drop 24).take 8
def bittt_node_rmppppStage1Facts4 : List SFact := bittt_node_rmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage1Facts3
theorem bittt_node_rmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts3 bittt_node_rmppppStage1SignData4 = some bittt_node_rmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmppppStage1SignData5 : List SignStep := (bittt_node_rmppppStage1.signs.drop 32).take 5
def bittt_node_rmppppStage1Facts5 : List SFact := bittt_node_rmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppStage1Facts4
theorem bittt_node_rmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts4 bittt_node_rmppppStage1SignData5 = some bittt_node_rmppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts0 bittt_node_rmppppStage1.signs = some bittt_node_rmppppStage1Facts5 := by
  let chunks := bittt_node_rmppppStage1SignData1 ++ (bittt_node_rmppppStage1SignData2 ++ (bittt_node_rmppppStage1SignData3 ++ (bittt_node_rmppppStage1SignData4 ++ (bittt_node_rmppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts0 steps = some bittt_node_rmppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmppppStage1Signs1_checked (replaySigns_compose bittt_node_rmppppStage1Signs2_checked (replaySigns_compose bittt_node_rmppppStage1Signs3_checked (replaySigns_compose bittt_node_rmppppStage1Signs4_checked (bittt_node_rmppppStage1Signs5_checked)))))

theorem bittt_node_rmppppStage1Seeds0_checked :
    (listSlice bittt_node_rmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Seeds1_checked :
    (listSlice bittt_node_rmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Seeds2_checked :
    (listSlice bittt_node_rmppppStage1.area.seeds (16,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Seeds_checked : bittt_node_rmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage1Seeds0_checked, bittt_node_rmppppStage1Seeds1_checked, bittt_node_rmppppStage1Seeds2_checked]

def bittt_node_rmppppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (17314318021) 100000000000))⟩,
    ⟨35, true, ((mkRat (204236428929) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨12, true, ((mkRat (359143) 1000000))⟩,
    ⟨56, true, ((mkRat (111411) 1000000))⟩,
    ⟨16, true, ((mkRat (297411) 1000000))⟩]
theorem bittt_node_rmppppStage1Records_eq : bittt_node_rmppppStage1Records = bittt_node_rmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppStage1Area0_checked :
    bittt_node_rmppppStage1.area.checkSlice .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records (0,3) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Area_checked :
    bittt_node_rmppppStage1.area.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppStage1Records [(0, 3)] bittt_node_rmppppStage1Records_eq (by decide +kernel) bittt_node_rmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage1Area0_checked]

theorem bittt_node_rmppppStage1Factors0_checked :
    (listSlice bittt_node_rmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Factors1_checked :
    (listSlice bittt_node_rmppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Factors2_checked :
    (listSlice bittt_node_rmppppStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppStage1Factors_checked : bittt_node_rmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppStage1Factors0_checked, bittt_node_rmppppStage1Factors1_checked, bittt_node_rmppppStage1Factors2_checked]

def bittt_node_rmppppStage1CutData1 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmppppStage1CutBox1 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (764719) 1000000)), ((mkRat (279) 1000), (mkRat (885869) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843787) 1000000)), ((mkRat (590287) 1000000), (mkRat (43717) 50000)), ((mkRat (753671) 1000000), 1), ((mkRat (21107) 40000), (mkRat (426561) 500000)), ((mkRat (411471) 1000000), (mkRat (817143) 1000000))]
theorem bittt_node_rmppppStage1Cut1_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1Input bittt_node_rmppppStage1CutData1 = some bittt_node_rmppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmppppStage1CutData2 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmppppStage1CutBox2 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (108211) 500000)), ((mkRat (231101) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (885869) 1000000)), ((mkRat (60969) 500000), (mkRat (304317) 500000)), ((mkRat (801843) 1000000), 1), ((mkRat (98137) 200000), (mkRat (843787) 1000000)), ((mkRat (590287) 1000000), (mkRat (43717) 50000)), ((mkRat (753671) 1000000), 1), ((mkRat (529859) 1000000), (mkRat (170511) 200000)), ((mkRat (207647) 500000), (mkRat (816661) 1000000))]
theorem bittt_node_rmppppStage1Cut2_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox1 bittt_node_rmppppStage1CutData2 = some bittt_node_rmppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmppppStage1CutData3 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmppppStage1CutBox3 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (896613) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (885869) 1000000)), ((mkRat (15481) 125000), (mkRat (592653) 1000000)), ((mkRat (400931) 500000), 1), ((mkRat (98137) 200000), (mkRat (843787) 1000000)), ((mkRat (590287) 1000000), (mkRat (43717) 50000)), ((mkRat (753671) 1000000), 1), ((mkRat (529859) 1000000), (mkRat (170511) 200000)), ((mkRat (207647) 500000), (mkRat (816661) 1000000))]
theorem bittt_node_rmppppStage1Cut3_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox2 bittt_node_rmppppStage1CutData3 = some bittt_node_rmppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmppppStage1CutData4 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmppppStage1CutBox4 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (103723) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (15481) 125000), (mkRat (592653) 1000000)), ((mkRat (400931) 500000), 1), ((mkRat (98137) 200000), (mkRat (843787) 1000000)), ((mkRat (590287) 1000000), (mkRat (43717) 50000)), ((mkRat (376847) 500000), 1), ((mkRat (530247) 1000000), (mkRat (170511) 200000)), ((mkRat (415999) 1000000), (mkRat (816661) 1000000))]
theorem bittt_node_rmppppStage1Cut4_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox3 bittt_node_rmppppStage1CutData4 = some bittt_node_rmppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmppppStage1CutData5 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmppppStage1CutBox5 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (15481) 125000), (mkRat (589539) 1000000)), ((mkRat (400931) 500000), 1), ((mkRat (98137) 200000), (mkRat (843787) 1000000)), ((mkRat (590287) 1000000), (mkRat (874319) 1000000)), ((mkRat (376847) 500000), 1), ((mkRat (530247) 1000000), (mkRat (106557) 125000)), ((mkRat (415999) 1000000), (mkRat (816577) 1000000))]
theorem bittt_node_rmppppStage1Cut5_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox4 bittt_node_rmppppStage1CutData5 = some bittt_node_rmppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmppppStage1CutData6 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmppppStage1CutBox6 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (49409) 125000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (15481) 125000), (mkRat (589539) 1000000)), ((mkRat (400931) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (376847) 500000), 1), ((mkRat (265171) 500000), (mkRat (106557) 125000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppStage1Cut6_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox5 bittt_node_rmppppStage1CutData6 = some bittt_node_rmppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmppppStage1CutData7 : List Cut := (bittt_node_rmppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmppppStage1CutBox7 : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppStage1Cut7_checked : fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1CutBox6 bittt_node_rmppppStage1CutData7 = some bittt_node_rmppppStage1CutBox7 := by
  decide +kernel

theorem bittt_node_rmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1Input bittt_node_rmppppStage1.coordinate.updates = some bittt_node_rmppppStage1.coordinate.final := by
  let chunks := bittt_node_rmppppStage1CutData1 ++ (bittt_node_rmppppStage1CutData2 ++ (bittt_node_rmppppStage1CutData3 ++ (bittt_node_rmppppStage1CutData4 ++ (bittt_node_rmppppStage1CutData5 ++ (bittt_node_rmppppStage1CutData6 ++ (bittt_node_rmppppStage1CutData7))))))
  have hUpdates : chunks = bittt_node_rmppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppStage1CutBox7 = bittt_node_rmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1Input updates = some bittt_node_rmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmppppStage1Cut6_checked (bittt_node_rmppppStage1Cut7_checked))))))))

theorem bittt_node_rmppppStage1Coordinate_checked :
    bittt_node_rmppppStage1.coordinate.check .bittt bittt_node_rmppppStage1Input bittt_node_rmppppStage1Facts5 bittt_node_rmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppStage1Factors_checked bittt_node_rmppppStage1Cuts_checked

theorem bittt_node_rmppppStage1_checked : bittt_node_rmppppStage1.check .bittt bittt_node_rmppppStage1Input (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppStage1Signs_checked bittt_node_rmppppStage1Area_checked (bittt_node_rmppppStage1Records_eq ▸ bittt_node_rmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
