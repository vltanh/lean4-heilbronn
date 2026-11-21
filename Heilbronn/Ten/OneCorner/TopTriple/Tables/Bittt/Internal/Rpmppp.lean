module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpppStage0 : Stage :=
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
    .plucker ⟨5, 0, 1, 4, 6⟩ ((0, 4, 5), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), true),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 0, 4, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 4, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 7) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (2, 3, 7) true .box, ((mkRat (605873461) 1000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (709690549) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000)))], #[⟨.relation (.fan (0, 2, 7) 5), [31, 16, 10], ⟨areaIndex (0, 2, 5), false, ((mkRat (4351) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 7, 18, 2, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 12, 7, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 12, 7, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [41, 43, 19, 3, 32], ⟨areaIndex (2, 4, 8), true, ((mkRat (95079) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [42, 4, 7, 11, 0, 13, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 6 7), [9, 18, 27, 7, 10, 17, 39], ⟨areaIndex (0, 6, 7), true, ((mkRat (34199) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [45, 4, 8], ⟨areaIndex (0, 2, 4), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [18, 7, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [19, 7, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [47], ⟨areaIndex (0, 1, 3), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 3, 7, true⟩, [31, 16, 10, 4, 33, 37], ⟨areaIndex (3, 5, 7), false, ((mkRat (715753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 4, 8, true⟩, [31, 16, 10, 4, 49, 44, 25], ⟨areaIndex (4, 5, 8), true, ((mkRat (49841) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 2, true⟩, [51, 27, 23, 21, 30, 40, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (795659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 4, true⟩, [51, 27, 23, 21, 7, 8, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (43107) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 52, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (23607) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 4, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 4) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 4, 8) false .box), ((mkRat (394577) 500000))⟩, ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 8), areaIndex (2, 3, 8), areaIndex (2, 4, 8), (mkRat (20164) 15625)⟩, [19, 38], ⟨areaIndex (2, 4, 8), true, ((mkRat (125567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [53, 15, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (609659) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [7, 27, 18, 9, 48, 21, 33], ⟨areaIndex (4, 5, 6), true, ((mkRat (6341) 40000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [7, 28, 19, 46, 49, 23, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (8469) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 8, true⟩, [53, 15, 9, 4, 49, 56, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (24631) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [39, 58, 21, 17, 50, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (6493) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 2, true⟩, [51, 27, 23, 21, 30, 57, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (39221) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 60, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (24217) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [62, 15, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (29921) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 8, true⟩, [62, 15, 9, 4, 49, 56, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (25111) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 2, true⟩, [51, 27, 23, 21, 30, 64, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (782959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 65, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (121397) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [66, 15, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (596959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 8, true⟩, [66, 15, 9, 4, 49, 56, 67], ⟨areaIndex (4, 5, 8), true, ((mkRat (62901) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 2, true⟩, [51, 27, 23, 21, 30, 68, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (78277) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 69, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (121429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [70, 15, 9], ⟨areaIndex (0, 2, 5), false, ((mkRat (59677) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 8, true⟩, [70, 15, 9, 4, 49, 56, 71], ⟨areaIndex (4, 5, 8), true, ((mkRat (125827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 0, 2, true⟩, [51, 27, 23, 21, 30, 72, 31], ⟨areaIndex (0, 2, 6), false, ((mkRat (156549) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 73, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (15179) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 8, true⟩, [74, 15, 9, 4, 49, 56, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (125829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 6, 4, 8, true⟩, [51, 27, 23, 21, 19, 76, 25], ⟨areaIndex (4, 6, 8), true, ((mkRat (121433) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 7) true, [((mkRat (-279) 1000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 50 (0, 1, 3) false, [((mkRat (-71071) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 22 (3, 5, 7) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 5 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 61 (0, 1, 6) false, [((mkRat (-6493) 50000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 24 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 20 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 58 (4, 5, 6) true, [((mkRat (-6341) 40000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 10 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 54 (0, 4, 6) false, [((mkRat (-43107) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 46 (0, 6, 7) true, [((mkRat (-34199) 250000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [5, 6] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.relation (.quad (1, 5, 3, 4) [6] false), [((mkRat (551) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [2, 3]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 11 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 77 (4, 6, 8) true, [((mkRat (-121433) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 59 (4, 6, 7) true, [((mkRat (-8469) 62500), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (316269) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (71071) 250000))⟩,
    ⟨2, 4, false, ((mkRat (674269) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (279) 1000))⟩,
    ⟨4, 6, true, ((mkRat (6493) 50000))⟩,
    ⟨5, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨6, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨7, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨8, 4, true, ((mkRat (115851) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (143861) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (169029) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (120741) 500000))⟩,
    ⟨12, 6, true, ((mkRat (10809) 31250))⟩,
    ⟨13, 0, true, ((mkRat (316269) 1000000))⟩,
    ⟨14, 9, true, ((mkRat (73047) 125000))⟩,
    ⟨15, 5, false, ((mkRat (762687) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (737971) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (846123) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨6, 13, false, ((mkRat (893621) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (150957) 500000))⟩,
    ⟨7, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨18, 7, false, ((mkRat (817747) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (341181) 1000000))⟩,
    ⟨5, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨6, 13, false, ((mkRat (177849) 200000))⟩,
    ⟨7, 12, true, ((mkRat (30629) 100000))⟩,
    ⟨7, 13, true, ((mkRat (306297) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (341181) 1000000))⟩],
    [((mkRat (341181) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (817747) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]⟩⟩

def bittt_node_rpmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (21499) 250000)),
    .box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 6) false ((mkRat (-3811507997) 226750000000)),
    .box (0, 4, 9) false ((mkRat (2338291901) 45350000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 6), [], 0, ((0, 4, 5), false)⟩ 0 2 true,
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
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (16394226859) 25000000000)),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((0, 5, 7), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((0, 5, 8), true),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((0, 5, 9), true),
    .plucker ⟨5, 0, 6, 7, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), true),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), true),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 1, 4, 5, 7⟩ ((1, 6, 7), true),
    .plucker ⟨6, 1, 4, 5, 8⟩ ((1, 6, 8), true),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (33281) 50000))),
    (.cap (0, 5, 7) true .box, ((mkRat (13467556051) 25000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (176233655221) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (10171121783) 12500000000)))], #[⟨.relation (.six 3 4 0 5 6 7), [5, 10, 20, 2, 6, 9, 27], ⟨areaIndex (0, 6, 7), true, ((mkRat (18099) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [10, 2, 24], ⟨areaIndex (0, 4, 7), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5, 6] false), [22], ⟨areaIndex (0, 3, 9), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 2, true⟩, [24, 13, 30, 3, 22, 23], ⟨areaIndex (0, 2, 6), false, ((mkRat (698753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [28, 18, 14, 11, 2, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (146699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [33, 8, 5, 0, 34, 7, 17], ⟨areaIndex (4, 5, 9), true, ((mkRat (100147) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [18, 35, 21], ⟨areaIndex (4, 5, 7), true, ((mkRat (286147) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 14 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 19 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 11 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (0, 3, 9) true, [((mkRat (-170789) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 36 (4, 5, 7) true, [((mkRat (-286147) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 16 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 12 (3, 5, 9) false, [((mkRat (-279) 1000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 30 (0, 6, 7) true, [((mkRat (-18099) 125000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5, 6] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 5, 6, 7, 4), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2641) 5000)), ⟨.record 5, (mkRat (93) 1000)⟩, ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 16, (mkRat (279) 1000)⟩, ⟨.record 4, (mkRat (93) 1000)⟩, ⟨.record 26, (mkRat (13467556051) 25000000000)⟩, ⟨.record 31, (mkRat (4547) 15625)⟩, ⟨.record 29, (mkRat (10171121783) 12500000000)⟩⟩, true, ⟨.record 25, (mkRat (33281) 50000)⟩⟩, [((mkRat (323761) 250000), [3, 5]), ((mkRat (-33281) 50000), [3, 9]), ((mkRat (-323761) 250000), [4]), ((mkRat (323761) 250000), [4, 9]), ((mkRat (-323761) 250000), [5, 8]), ((mkRat (33281) 50000), [8])]⟩,
    ⟨.endpoint 1 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 15 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 5 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩],
    [⟨0, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨1, 13, false, ((mkRat (885627) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (77477) 250000))⟩,
    ⟨2, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨3, 13, true, ((mkRat (370399) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (170871) 250000))⟩,
    ⟨5, 7, false, ((mkRat (659537) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (428751) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (44369) 125000))⟩,
    ⟨8, 13, true, ((mkRat (116573) 250000))⟩,
    ⟨9, 5, false, ((mkRat (592179) 1000000))⟩,
    ⟨10, 1, true, ((mkRat (26439) 62500))⟩,
    ⟨0, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨1, 13, false, ((mkRat (176527) 200000))⟩,
    ⟨2, 12, true, ((mkRat (3129) 10000))⟩,
    ⟨11, 12, false, ((mkRat (848963) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (191059) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (658359) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (26439) 62500))⟩,
    ⟨8, 13, true, ((mkRat (58437) 125000))⟩,
    ⟨9, 5, false, ((mkRat (34163) 62500))⟩,
    ⟨10, 1, true, ((mkRat (21189) 50000))⟩,
    ⟨1, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (156691) 500000))⟩,
    ⟨11, 12, false, ((mkRat (848807) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (957) 5000))⟩,
    ⟨13, 0, true, ((mkRat (21189) 50000))⟩,
    ⟨8, 13, true, ((mkRat (46769) 100000))⟩,
    ⟨9, 5, false, ((mkRat (545903) 1000000))⟩],
    [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]⟩⟩

def bittt_node_rpmpppStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmpppStage0Facts0 : List SFact := (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmpppStage0SignData1 : List SignStep := (bittt_node_rpmpppStage0.signs.drop 0).take 8
def bittt_node_rpmpppStage0Facts1 : List SFact := bittt_node_rpmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage0Facts0
theorem bittt_node_rpmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts0 bittt_node_rpmpppStage0SignData1 = some bittt_node_rpmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpppStage0SignData2 : List SignStep := (bittt_node_rpmpppStage0.signs.drop 8).take 8
def bittt_node_rpmpppStage0Facts2 : List SFact := bittt_node_rpmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage0Facts1
theorem bittt_node_rpmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts1 bittt_node_rpmpppStage0SignData2 = some bittt_node_rpmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpppStage0SignData3 : List SignStep := (bittt_node_rpmpppStage0.signs.drop 16).take 8
def bittt_node_rpmpppStage0Facts3 : List SFact := bittt_node_rpmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage0Facts2
theorem bittt_node_rpmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts2 bittt_node_rpmpppStage0SignData3 = some bittt_node_rpmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpppStage0SignData4 : List SignStep := (bittt_node_rpmpppStage0.signs.drop 24).take 8
def bittt_node_rpmpppStage0Facts4 : List SFact := bittt_node_rpmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage0Facts3
theorem bittt_node_rpmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts3 bittt_node_rpmpppStage0SignData4 = some bittt_node_rpmpppStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts0 bittt_node_rpmpppStage0.signs = some bittt_node_rpmpppStage0Facts4 := by
  let chunks := bittt_node_rpmpppStage0SignData1 ++ (bittt_node_rpmpppStage0SignData2 ++ (bittt_node_rpmpppStage0SignData3 ++ (bittt_node_rpmpppStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts0 steps = some bittt_node_rpmpppStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpppStage0Signs3_checked (bittt_node_rpmpppStage0Signs4_checked))))

theorem bittt_node_rpmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Seeds_checked : bittt_node_rpmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage0Seeds0_checked, bittt_node_rpmpppStage0Seeds1_checked, bittt_node_rpmpppStage0Seeds2_checked, bittt_node_rpmpppStage0Seeds3_checked, bittt_node_rpmpppStage0Seeds4_checked]

def bittt_node_rpmpppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨257, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (22557383) 28343750))⟩,
    ⟨237, false, ((mkRat (605873461) 1000000000))⟩,
    ⟨238, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨25, false, ((mkRat (4351) 6250))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨48, true, ((mkRat (65267) 500000))⟩,
    ⟨248, true, ((mkRat (95079) 1000000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨67, true, ((mkRat (34199) 250000))⟩,
    ⟨24, true, ((mkRat (71071) 250000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨48, true, ((mkRat (154313) 1000000))⟩,
    ⟨13, true, ((mkRat (71071) 250000))⟩,
    ⟨357, false, ((mkRat (715753) 1000000))⟩,
    ⟨458, true, ((mkRat (49841) 500000))⟩,
    ⟨26, false, ((mkRat (795659) 1000000))⟩,
    ⟨46, true, ((mkRat (43107) 200000))⟩,
    ⟨468, true, ((mkRat (23607) 200000))⟩,
    ⟨248, true, ((mkRat (125567) 1000000))⟩,
    ⟨25, false, ((mkRat (609659) 1000000))⟩,
    ⟨456, true, ((mkRat (6341) 40000))⟩,
    ⟨467, true, ((mkRat (8469) 62500))⟩,
    ⟨458, true, ((mkRat (24631) 200000))⟩,
    ⟨16, true, ((mkRat (6493) 50000))⟩,
    ⟨26, false, ((mkRat (39221) 50000))⟩,
    ⟨468, true, ((mkRat (24217) 200000))⟩,
    ⟨25, false, ((mkRat (29921) 50000))⟩,
    ⟨458, true, ((mkRat (25111) 200000))⟩,
    ⟨26, false, ((mkRat (782959) 1000000))⟩,
    ⟨468, true, ((mkRat (121397) 1000000))⟩,
    ⟨25, false, ((mkRat (596959) 1000000))⟩,
    ⟨458, true, ((mkRat (62901) 500000))⟩,
    ⟨26, false, ((mkRat (78277) 100000))⟩,
    ⟨468, true, ((mkRat (121429) 1000000))⟩,
    ⟨25, false, ((mkRat (59677) 100000))⟩,
    ⟨458, true, ((mkRat (125827) 1000000))⟩,
    ⟨26, false, ((mkRat (156549) 200000))⟩,
    ⟨468, true, ((mkRat (15179) 125000))⟩,
    ⟨458, true, ((mkRat (125829) 1000000))⟩,
    ⟨468, true, ((mkRat (121433) 1000000))⟩]
theorem bittt_node_rpmpppStage0Records_eq : bittt_node_rpmpppStage0Records = bittt_node_rpmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppStage0Area0_checked :
    bittt_node_rpmpppStage0.area.checkSlice .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Area1_checked :
    bittt_node_rpmpppStage0.area.checkSlice .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Area2_checked :
    bittt_node_rpmpppStage0.area.checkSlice .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Area3_checked :
    bittt_node_rpmpppStage0.area.checkSlice .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records (36,2) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Area_checked :
    bittt_node_rpmpppStage0.area.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 2)] bittt_node_rpmpppStage0Records_eq (by decide +kernel) bittt_node_rpmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage0Area0_checked, bittt_node_rpmpppStage0Area1_checked, bittt_node_rpmpppStage0Area2_checked, bittt_node_rpmpppStage0Area3_checked]

theorem bittt_node_rpmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Factors2_checked :
    (listSlice bittt_node_rpmpppStage0.coordinate.factors (16,3)).all (CoordinateFactor.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage0Factors_checked : bittt_node_rpmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage0Factors0_checked, bittt_node_rpmpppStage0Factors1_checked, bittt_node_rpmpppStage0Factors2_checked]

def bittt_node_rpmpppStage0CutData1 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpppStage0CutBox1 : Box := [((mkRat (71071) 250000), 1), ((mkRat (316269) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (6493) 50000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0CutData1 = some bittt_node_rpmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpppStage0CutData2 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpppStage0CutBox2 : Box := [((mkRat (71071) 250000), 1), ((mkRat (316269) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (115851) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (6493) 50000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0CutBox1 bittt_node_rpmpppStage0CutData2 = some bittt_node_rpmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpppStage0CutData3 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpppStage0CutBox3 : Box := [((mkRat (316269) 1000000), 1), ((mkRat (316269) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0CutBox2 bittt_node_rpmpppStage0CutData3 = some bittt_node_rpmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpppStage0CutData4 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpppStage0CutBox4 : Box := [((mkRat (316269) 1000000), 1), ((mkRat (316269) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (846123) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (893611) 1000000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0CutBox3 bittt_node_rpmpppStage0CutData4 = some bittt_node_rpmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpppStage0CutData5 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpppStage0CutBox5 : Box := [((mkRat (316269) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (817747) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (150957) 500000), (mkRat (893611) 1000000)), ((mkRat (75481) 250000), (mkRat (893621) 1000000))]
theorem bittt_node_rpmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0CutBox4 bittt_node_rpmpppStage0CutData5 = some bittt_node_rpmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpppStage0CutData6 : List Cut := (bittt_node_rpmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpppStage0CutBox6 : Box := [((mkRat (341181) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (817747) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]
theorem bittt_node_rpmpppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0CutBox5 bittt_node_rpmpppStage0CutData6 = some bittt_node_rpmpppStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0.coordinate.updates = some bittt_node_rpmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpppStage0CutData1 ++ (bittt_node_rpmpppStage0CutData2 ++ (bittt_node_rpmpppStage0CutData3 ++ (bittt_node_rpmpppStage0CutData4 ++ (bittt_node_rpmpppStage0CutData5 ++ (bittt_node_rpmpppStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpppStage0CutBox6 = bittt_node_rpmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0Input updates = some bittt_node_rpmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpppStage0Cut5_checked (bittt_node_rpmpppStage0Cut6_checked)))))))

theorem bittt_node_rpmpppStage0Coordinate_checked :
    bittt_node_rpmpppStage0.coordinate.check .bittt bittt_node_rpmpppStage0Input bittt_node_rpmpppStage0Facts4 bittt_node_rpmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpppStage0Factors_checked bittt_node_rpmpppStage0Cuts_checked

theorem bittt_node_rpmpppStage0_checked : bittt_node_rpmpppStage0.check .bittt bittt_node_rpmpppStage0Input (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpppStage0Signs_checked bittt_node_rpmpppStage0Area_checked (bittt_node_rpmpppStage0Records_eq ▸ bittt_node_rpmpppStage0Coordinate_checked)

def bittt_node_rpmpppStage1Input : Box := [((mkRat (341181) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (817747) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (30629) 100000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (177849) 200000))]

def bittt_node_rpmpppStage1Facts0 : List SFact := (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmpppStage1SignData1 : List SignStep := (bittt_node_rpmpppStage1.signs.drop 0).take 8
def bittt_node_rpmpppStage1Facts1 : List SFact := bittt_node_rpmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage1Facts0
theorem bittt_node_rpmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts0 bittt_node_rpmpppStage1SignData1 = some bittt_node_rpmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpppStage1SignData2 : List SignStep := (bittt_node_rpmpppStage1.signs.drop 8).take 8
def bittt_node_rpmpppStage1Facts2 : List SFact := bittt_node_rpmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage1Facts1
theorem bittt_node_rpmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts1 bittt_node_rpmpppStage1SignData2 = some bittt_node_rpmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpppStage1SignData3 : List SignStep := (bittt_node_rpmpppStage1.signs.drop 16).take 8
def bittt_node_rpmpppStage1Facts3 : List SFact := bittt_node_rpmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage1Facts2
theorem bittt_node_rpmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts2 bittt_node_rpmpppStage1SignData3 = some bittt_node_rpmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpppStage1SignData4 : List SignStep := (bittt_node_rpmpppStage1.signs.drop 24).take 8
def bittt_node_rpmpppStage1Facts4 : List SFact := bittt_node_rpmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage1Facts3
theorem bittt_node_rpmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts3 bittt_node_rpmpppStage1SignData4 = some bittt_node_rpmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpppStage1SignData5 : List SignStep := (bittt_node_rpmpppStage1.signs.drop 32).take 8
def bittt_node_rpmpppStage1Facts5 : List SFact := bittt_node_rpmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpppStage1Facts4
theorem bittt_node_rpmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts4 bittt_node_rpmpppStage1SignData5 = some bittt_node_rpmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts0 bittt_node_rpmpppStage1.signs = some bittt_node_rpmpppStage1Facts5 := by
  let chunks := bittt_node_rpmpppStage1SignData1 ++ (bittt_node_rpmpppStage1SignData2 ++ (bittt_node_rpmpppStage1SignData3 ++ (bittt_node_rpmpppStage1SignData4 ++ (bittt_node_rpmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts0 steps = some bittt_node_rpmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpppStage1Signs4_checked (bittt_node_rpmpppStage1Signs5_checked)))))

theorem bittt_node_rpmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpppStage1.area.seeds (24,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Seeds_checked : bittt_node_rpmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage1Seeds0_checked, bittt_node_rpmpppStage1Seeds1_checked, bittt_node_rpmpppStage1Seeds2_checked, bittt_node_rpmpppStage1Seeds3_checked]

def bittt_node_rpmpppStage1Records : Array Endpoint := #[⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨249, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨45, false, ((mkRat (33281) 50000))⟩,
    ⟨57, false, ((mkRat (13467556051) 25000000000))⟩,
    ⟨345, false, ((mkRat (176233655221) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨457, false, ((mkRat (10171121783) 12500000000))⟩,
    ⟨67, true, ((mkRat (18099) 125000))⟩,
    ⟨47, true, ((mkRat (4547) 15625))⟩,
    ⟨39, true, ((mkRat (170789) 500000))⟩,
    ⟨26, false, ((mkRat (698753) 1000000))⟩,
    ⟨49, true, ((mkRat (146699) 1000000))⟩,
    ⟨459, true, ((mkRat (100147) 1000000))⟩,
    ⟨457, true, ((mkRat (286147) 1000000))⟩]
theorem bittt_node_rpmpppStage1Records_eq : bittt_node_rpmpppStage1Records = bittt_node_rpmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpppStage1Area0_checked :
    bittt_node_rpmpppStage1.area.checkSlice .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 bittt_node_rpmpppStage1Records (0,7) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Area_checked :
    bittt_node_rpmpppStage1.area.check .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpppStage1Records [(0, 7)] bittt_node_rpmpppStage1Records_eq (by decide +kernel) bittt_node_rpmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage1Area0_checked]

theorem bittt_node_rpmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 bittt_node_rpmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Factors1_checked :
    (listSlice bittt_node_rpmpppStage1.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 bittt_node_rpmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpppStage1Factors_checked : bittt_node_rpmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 bittt_node_rpmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpppStage1Factors0_checked, bittt_node_rpmpppStage1Factors1_checked]

def bittt_node_rpmpppStage1CutData1 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpppStage1CutBox1 : Box := [((mkRat (341181) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (737971) 1000000)), ((mkRat (10809) 31250), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (817747) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (370399) 1000000), (mkRat (885627) 1000000))]
theorem bittt_node_rpmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1CutData1 = some bittt_node_rpmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpppStage1CutData2 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpppStage1CutBox2 : Box := [((mkRat (341181) 1000000), 1), ((mkRat (341181) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (170871) 250000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (659537) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (77477) 250000), (mkRat (442811) 500000)), ((mkRat (116573) 250000), (mkRat (885627) 1000000))]
theorem bittt_node_rpmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1CutBox1 bittt_node_rpmpppStage1CutData2 = some bittt_node_rpmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpppStage1CutData3 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpppStage1CutBox3 : Box := [((mkRat (341181) 1000000), 1), ((mkRat (26439) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (169029) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (592179) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (659537) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (441077) 500000)), ((mkRat (116573) 250000), (mkRat (176527) 200000))]
theorem bittt_node_rpmpppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1CutBox2 bittt_node_rpmpppStage1CutData3 = some bittt_node_rpmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpppStage1CutData4 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpppStage1CutBox4 : Box := [((mkRat (26439) 62500), 1), ((mkRat (26439) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (191059) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (592179) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (3129) 10000), (mkRat (848963) 1000000)), ((mkRat (58437) 125000), (mkRat (176527) 200000))]
theorem bittt_node_rpmpppStage1Cut4_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1CutBox3 bittt_node_rpmpppStage1CutData4 = some bittt_node_rpmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpppStage1CutData5 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpppStage1CutBox5 : Box := [((mkRat (26439) 62500), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (191059) 1000000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (34163) 62500)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (58437) 125000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppStage1Cut5_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1CutBox4 bittt_node_rpmpppStage1CutData5 = some bittt_node_rpmpppStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpppStage1CutData6 : List Cut := (bittt_node_rpmpppStage1.coordinate.updates.drop 25).take 4
def bittt_node_rpmpppStage1CutBox6 : Box := [((mkRat (21189) 50000), 1), ((mkRat (21189) 50000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (957) 5000), (mkRat (674269) 1000000)), ((mkRat (93) 1000), (mkRat (545903) 1000000)), ((mkRat (44369) 125000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (658359) 1000000)), ((mkRat (603343) 1000000), 1), ((mkRat (73047) 125000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (848807) 1000000)), ((mkRat (46769) 100000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmpppStage1Cut6_checked : fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1CutBox5 bittt_node_rpmpppStage1CutData6 = some bittt_node_rpmpppStage1CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1.coordinate.updates = some bittt_node_rpmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpppStage1CutData1 ++ (bittt_node_rpmpppStage1CutData2 ++ (bittt_node_rpmpppStage1CutData3 ++ (bittt_node_rpmpppStage1CutData4 ++ (bittt_node_rpmpppStage1CutData5 ++ (bittt_node_rpmpppStage1CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpppStage1CutBox6 = bittt_node_rpmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1Input updates = some bittt_node_rpmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpppStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpppStage1Cut5_checked (bittt_node_rpmpppStage1Cut6_checked)))))))

theorem bittt_node_rpmpppStage1Coordinate_checked :
    bittt_node_rpmpppStage1.coordinate.check .bittt bittt_node_rpmpppStage1Input bittt_node_rpmpppStage1Facts5 bittt_node_rpmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpppStage1Factors_checked bittt_node_rpmpppStage1Cuts_checked

theorem bittt_node_rpmpppStage1_checked : bittt_node_rpmpppStage1.check .bittt bittt_node_rpmpppStage1Input (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpppStage1Signs_checked bittt_node_rpmpppStage1Area_checked (bittt_node_rpmpppStage1Records_eq ▸ bittt_node_rpmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
