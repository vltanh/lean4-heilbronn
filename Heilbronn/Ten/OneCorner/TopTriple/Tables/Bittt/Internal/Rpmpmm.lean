module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmStage0 : Stage :=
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
    .plucker ⟨5, 1, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (822649) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [13, 0, 8, 4, 28], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [11, 5, 18, 4, 29], ⟨areaIndex (0, 4, 6), true, ((mkRat (21051) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [32, 2, 4, 7, 0, 9, 25], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [34, 2, 5], ⟨areaIndex (0, 2, 4), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [12, 4, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [35], ⟨areaIndex (0, 1, 3), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [26, 34, 5, 2, 36, 10, 12], ⟨areaIndex (3, 5, 7), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [29, 18, 15, 11, 37, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (1791) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [30, 23, 17, 14, 29, 31], ⟨areaIndex (4, 5, 9), false, ((mkRat (350937) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [40, 24, 21, 18, 12, 38, 16], ⟨areaIndex (3, 6, 7), true, ((mkRat (24147) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 35 (0, 2, 4) true, [((mkRat (-71071) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 37 (0, 1, 3) false, [((mkRat (-71071) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 19 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 41 (3, 6, 7) false, [((mkRat (-24147) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 39 (0, 1, 6) false, [((mkRat (-1791) 15625), []), (1, [0, 6])]⟩,
    ⟨.endpoint 16 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 23 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 6 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 20 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 33 (0, 4, 6) false, [((mkRat (-21051) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 22 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩],
    [⟨0, 1, true, ((mkRat (71071) 250000))⟩,
    ⟨1, 0, true, ((mkRat (71071) 250000))⟩,
    ⟨2, 5, false, ((mkRat (134853) 200000))⟩,
    ⟨3, 1, true, ((mkRat (307607) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (279) 1000))⟩,
    ⟨4, 6, false, ((mkRat (850379) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (1791) 15625))⟩,
    ⟨6, 12, false, ((mkRat (8989) 10000))⟩,
    ⟨7, 13, false, ((mkRat (449457) 500000))⟩,
    ⟨8, 12, true, ((mkRat (296621) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (59327) 200000))⟩,
    ⟨9, 4, true, ((mkRat (7143) 62500))⟩,
    ⟨10, 12, true, ((mkRat (20149) 50000))⟩,
    ⟨11, 6, true, ((mkRat (65601) 500000))⟩,
    ⟨12, 0, true, ((mkRat (307607) 1000000))⟩,
    ⟨2, 5, false, ((mkRat (82083) 125000))⟩,
    ⟨6, 12, false, ((mkRat (893611) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (882153) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (75481) 250000))⟩,
    ⟨13, 13, false, ((mkRat (857191) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (28997) 250000))⟩,
    ⟨10, 12, true, ((mkRat (404227) 1000000))⟩,
    ⟨2, 5, false, ((mkRat (327629) 500000))⟩,
    ⟨6, 12, false, ((mkRat (444619) 500000))⟩,
    ⟨8, 13, true, ((mkRat (306297) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (857029) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (327629) 500000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404227) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (857029) 1000000))]⟩⟩

def bittt_node_rpmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14332983371) 226750000000)),
    .box (0, 3, 9) true ((mkRat (1461154189) 28343750000)),
    .box (0, 4, 9) false ((mkRat (-13455433029) 226750000000)),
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
    .plucker ⟨5, 1, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 1, 4, 5⟩ ((0, 4, 6), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (91710381881) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [11, 0, 6, 2, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [9, 3, 15, 2, 25], ⟨areaIndex (0, 4, 6), true, ((mkRat (53521) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [28, 1, 2, 5, 0, 7, 21], ⟨areaIndex (2, 4, 5), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [10, 2, 23], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 7, false⟩, [22, 30, 3, 1, 31, 8, 10], ⟨areaIndex (3, 5, 7), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, true⟩, [26, 19, 14, 12, 25, 27], ⟨areaIndex (4, 5, 9), false, ((mkRat (345853) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 3, 7, false⟩, [33, 20, 18, 15, 10, 32, 13], ⟨areaIndex (3, 6, 7), true, ((mkRat (121143) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 34 (3, 6, 7) false, [((mkRat (-121143) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 13 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 12 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (0, 4, 6) false, [((mkRat (-53521) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 4 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 17 (4, 5, 9) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 16 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩],
    [⟨0, 6, false, ((mkRat (849529) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (442811) 500000))⟩,
    ⟨2, 13, true, ((mkRat (309913) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (132989) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (110329) 125000))⟩,
    ⟨2, 13, true, ((mkRat (312903) 1000000))⟩,
    ⟨4, 4, true, ((mkRat (116171) 1000000))⟩,
    ⟨5, 12, true, ((mkRat (404259) 1000000))⟩,
    ⟨6, 5, false, ((mkRat (655107) 1000000))⟩,
    ⟨1, 12, false, ((mkRat (441077) 500000))⟩,
    ⟨2, 13, true, ((mkRat (313381) 1000000))⟩],
    [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]⟩⟩

def bittt_node_rpmpmmStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rpmpmmStage0Facts0 : List SFact := (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmpmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmStage0Facts1 : List SFact := bittt_node_rpmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage0Facts0
theorem bittt_node_rpmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts0 bittt_node_rpmpmmStage0SignData1 = some bittt_node_rpmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmStage0Facts2 : List SFact := bittt_node_rpmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage0Facts1
theorem bittt_node_rpmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts1 bittt_node_rpmpmmStage0SignData2 = some bittt_node_rpmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmStage0Facts3 : List SFact := bittt_node_rpmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage0Facts2
theorem bittt_node_rpmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts2 bittt_node_rpmpmmStage0SignData3 = some bittt_node_rpmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmStage0.signs.drop 24).take 6
def bittt_node_rpmpmmStage0Facts4 : List SFact := bittt_node_rpmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage0Facts3
theorem bittt_node_rpmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts3 bittt_node_rpmpmmStage0SignData4 = some bittt_node_rpmpmmStage0Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts0 bittt_node_rpmpmmStage0.signs = some bittt_node_rpmpmmStage0Facts4 := by
  let chunks := bittt_node_rpmpmmStage0SignData1 ++ (bittt_node_rpmpmmStage0SignData2 ++ (bittt_node_rpmpmmStage0SignData3 ++ (bittt_node_rpmpmmStage0SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts0 steps = some bittt_node_rpmpmmStage0Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmStage0Signs3_checked (bittt_node_rpmpmmStage0Signs4_checked))))

theorem bittt_node_rpmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Seeds_checked : bittt_node_rpmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage0Seeds0_checked, bittt_node_rpmpmmStage0Seeds1_checked, bittt_node_rpmpmmStage0Seeds2_checked, bittt_node_rpmpmmStage0Seeds3_checked]

def bittt_node_rpmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (822649) 1000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (21051) 200000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨24, true, ((mkRat (71071) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨13, true, ((mkRat (71071) 250000))⟩,
    ⟨357, true, ((mkRat (29081) 250000))⟩,
    ⟨16, true, ((mkRat (1791) 15625))⟩,
    ⟨459, false, ((mkRat (350937) 500000))⟩,
    ⟨367, true, ((mkRat (24147) 200000))⟩]
theorem bittt_node_rpmpmmStage0Records_eq : bittt_node_rpmpmmStage0Records = bittt_node_rpmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmStage0Area0_checked :
    bittt_node_rpmpmmStage0.area.checkSlice .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 bittt_node_rpmpmmStage0Records (0,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Area_checked :
    bittt_node_rpmpmmStage0.area.check .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmStage0Records [(0, 10)] bittt_node_rpmpmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage0Area0_checked]

theorem bittt_node_rpmpmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 bittt_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmStage0.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 bittt_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Factors_checked : bittt_node_rpmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 bittt_node_rpmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage0Factors0_checked, bittt_node_rpmpmmStage0Factors1_checked]

def bittt_node_rpmpmmStage0CutData1 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmStage0CutBox1 : Box := [((mkRat (71071) 250000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (134853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rpmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0CutData1 = some bittt_node_rpmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmStage0CutData2 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmStage0CutBox2 : Box := [((mkRat (71071) 250000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (134853) 200000)), ((mkRat (1791) 15625), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (296621) 1000000), (mkRat (8989) 10000)), ((mkRat (145119) 500000), (mkRat (449457) 500000))]
theorem bittt_node_rpmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0CutBox1 bittt_node_rpmpmmStage0CutData2 = some bittt_node_rpmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmStage0CutData3 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmStage0CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7143) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (134853) 200000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (20149) 50000), (mkRat (8989) 10000)), ((mkRat (59327) 200000), (mkRat (449457) 500000))]
theorem bittt_node_rpmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0CutBox2 bittt_node_rpmpmmStage0CutData3 = some bittt_node_rpmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmStage0CutData4 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmStage0CutBox4 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (7143) 62500), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (82083) 125000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (20149) 50000), (mkRat (893611) 1000000)), ((mkRat (75481) 250000), (mkRat (857191) 1000000))]
theorem bittt_node_rpmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0CutBox3 bittt_node_rpmpmmStage0CutData4 = some bittt_node_rpmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmStage0CutData5 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmStage0CutBox5 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (327629) 500000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404227) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (857191) 1000000))]
theorem bittt_node_rpmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0CutBox4 bittt_node_rpmpmmStage0CutData5 = some bittt_node_rpmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmStage0CutData6 : List Cut := (bittt_node_rpmpmmStage0.coordinate.updates.drop 25).take 1
def bittt_node_rpmpmmStage0CutBox6 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (327629) 500000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404227) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0CutBox5 bittt_node_rpmpmmStage0CutData6 = some bittt_node_rpmpmmStage0CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0.coordinate.updates = some bittt_node_rpmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmStage0CutData1 ++ (bittt_node_rpmpmmStage0CutData2 ++ (bittt_node_rpmpmmStage0CutData3 ++ (bittt_node_rpmpmmStage0CutData4 ++ (bittt_node_rpmpmmStage0CutData5 ++ (bittt_node_rpmpmmStage0CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmStage0CutBox6 = bittt_node_rpmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0Input updates = some bittt_node_rpmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmStage0Cut5_checked (bittt_node_rpmpmmStage0Cut6_checked)))))))

theorem bittt_node_rpmpmmStage0Coordinate_checked :
    bittt_node_rpmpmmStage0.coordinate.check .bittt bittt_node_rpmpmmStage0Input bittt_node_rpmpmmStage0Facts4 bittt_node_rpmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmStage0Factors_checked bittt_node_rpmpmmStage0Cuts_checked

theorem bittt_node_rpmpmmStage0_checked : bittt_node_rpmpmmStage0.check .bittt bittt_node_rpmpmmStage0Input (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmStage0Signs_checked bittt_node_rpmpmmStage0Area_checked (bittt_node_rpmpmmStage0Records_eq ▸ bittt_node_rpmpmmStage0Coordinate_checked)

def bittt_node_rpmpmmStage1Input : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (327629) 500000)), ((mkRat (65601) 500000), (mkRat (850379) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404227) 1000000), (mkRat (444619) 500000)), ((mkRat (306297) 1000000), (mkRat (857029) 1000000))]

def bittt_node_rpmpmmStage1Facts0 : List SFact := (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))

def bittt_node_rpmpmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmStage1Facts1 : List SFact := bittt_node_rpmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage1Facts0
theorem bittt_node_rpmpmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts0 bittt_node_rpmpmmStage1SignData1 = some bittt_node_rpmpmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmStage1Facts2 : List SFact := bittt_node_rpmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage1Facts1
theorem bittt_node_rpmpmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts1 bittt_node_rpmpmmStage1SignData2 = some bittt_node_rpmpmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmStage1Facts3 : List SFact := bittt_node_rpmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage1Facts2
theorem bittt_node_rpmpmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts2 bittt_node_rpmpmmStage1SignData3 = some bittt_node_rpmpmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmStage1.signs.drop 24).take 7
def bittt_node_rpmpmmStage1Facts4 : List SFact := bittt_node_rpmpmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmStage1Facts3
theorem bittt_node_rpmpmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts3 bittt_node_rpmpmmStage1SignData4 = some bittt_node_rpmpmmStage1Facts4 := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts0 bittt_node_rpmpmmStage1.signs = some bittt_node_rpmpmmStage1Facts4 := by
  let chunks := bittt_node_rpmpmmStage1SignData1 ++ (bittt_node_rpmpmmStage1SignData2 ++ (bittt_node_rpmpmmStage1SignData3 ++ (bittt_node_rpmpmmStage1SignData4)))
  have hSteps : chunks = bittt_node_rpmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts0 steps = some bittt_node_rpmpmmStage1Facts4)
    hSteps (replaySigns_compose bittt_node_rpmpmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmStage1Signs3_checked (bittt_node_rpmpmmStage1Signs4_checked))))

theorem bittt_node_rpmpmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmStage1.area.seeds (24,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Seeds_checked : bittt_node_rpmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage1Seeds0_checked, bittt_node_rpmpmmStage1Seeds1_checked, bittt_node_rpmpmmStage1Seeds2_checked, bittt_node_rpmpmmStage1Seeds3_checked]

def bittt_node_rpmpmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (91710381881) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨46, true, ((mkRat (53521) 500000))⟩,
    ⟨245, true, ((mkRat (24571) 250000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨357, true, ((mkRat (29081) 250000))⟩,
    ⟨459, false, ((mkRat (345853) 500000))⟩,
    ⟨367, true, ((mkRat (121143) 1000000))⟩]
theorem bittt_node_rpmpmmStage1Records_eq : bittt_node_rpmpmmStage1Records = bittt_node_rpmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmStage1Area0_checked :
    bittt_node_rpmpmmStage1.area.checkSlice .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 bittt_node_rpmpmmStage1Records (0,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Area_checked :
    bittt_node_rpmpmmStage1.area.check .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmStage1Records [(0, 7)] bittt_node_rpmpmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage1Area0_checked]

theorem bittt_node_rpmpmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 bittt_node_rpmpmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Factors_checked : bittt_node_rpmpmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 bittt_node_rpmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmStage1Factors0_checked]

def bittt_node_rpmpmmStage1CutData1 : List Cut := (bittt_node_rpmpmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmStage1CutBox1 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (28997) 250000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (327629) 500000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404227) 1000000), (mkRat (110329) 125000)), ((mkRat (309913) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1CutData1 = some bittt_node_rpmpmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmStage1CutData2 : List Cut := (bittt_node_rpmpmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmStage1CutBox2 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (312903) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1CutBox1 bittt_node_rpmpmmStage1CutData2 = some bittt_node_rpmpmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmStage1CutData3 : List Cut := (bittt_node_rpmpmmStage1.coordinate.updates.drop 10).take 1
def bittt_node_rpmpmmStage1CutBox3 : Box := [((mkRat (307607) 1000000), 1), ((mkRat (307607) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (116171) 1000000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (655107) 1000000)), ((mkRat (132989) 1000000), (mkRat (849529) 1000000)), ((mkRat (279) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (404259) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (857029) 1000000))]
theorem bittt_node_rpmpmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1CutBox2 bittt_node_rpmpmmStage1CutData3 = some bittt_node_rpmpmmStage1CutBox3 := by
  decide +kernel

theorem bittt_node_rpmpmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1.coordinate.updates = some bittt_node_rpmpmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmStage1CutData1 ++ (bittt_node_rpmpmmStage1CutData2 ++ (bittt_node_rpmpmmStage1CutData3))
  have hUpdates : chunks = bittt_node_rpmpmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmStage1CutBox3 = bittt_node_rpmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1Input updates = some bittt_node_rpmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmStage1Cut2_checked (bittt_node_rpmpmmStage1Cut3_checked))))

theorem bittt_node_rpmpmmStage1Coordinate_checked :
    bittt_node_rpmpmmStage1.coordinate.check .bittt bittt_node_rpmpmmStage1Input bittt_node_rpmpmmStage1Facts4 bittt_node_rpmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmStage1Factors_checked bittt_node_rpmpmmStage1Cuts_checked

theorem bittt_node_rpmpmmStage1_checked : bittt_node_rpmpmmStage1.check .bittt bittt_node_rpmpmmStage1Input (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmStage1Signs_checked bittt_node_rpmpmmStage1Area_checked (bittt_node_rpmpmmStage1Records_eq ▸ bittt_node_rpmpmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
