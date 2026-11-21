module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmpStage0 : Stage :=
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
    .plucker ⟨5, 0, 1, 7, 8⟩ ((0, 5, 7), false),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨5, 1, 6, 7, 9⟩ ((5, 7, 9), true),
    .plucker ⟨5, 1, 6, 8, 9⟩ ((5, 8, 9), true),
    .plucker ⟨6, 0, 2, 3, 5⟩ ((0, 3, 6), true),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 1, 4, 5, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 3, 5, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 3, 5, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 3, 5, 9⟩ ((0, 7, 9), true),
    .plucker ⟨7, 2, 3, 5, 9⟩ ((2, 7, 9), true),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 2, 3, 5, 9⟩ ((2, 8, 9), true)],
   ⟨[(.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (1, 3, 8) true .box, ((mkRat (221270161) 250000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (709690549) 1000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (121173827) 200000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (822649) 1000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (822649) 1000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (4, 5, 8) 6), [46, 19, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [46, 26, 30], ⟨areaIndex (4, 5, 9), false, ((mkRat (343763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [46, 26, 22], ⟨areaIndex (5, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 13, 1, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [26, 19, 21, 23, 47], ⟨areaIndex (4, 5, 9), true, ((mkRat (69079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 51, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (47037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 19, 29, 46], ⟨areaIndex (5, 6, 7), true, ((mkRat (20451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 51, 27, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (29217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 7, 8, 9⟩), [20, 30, 51, 29, 46], ⟨areaIndex (5, 7, 9), true, ((mkRat (72117) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [13, 6, 20, 50, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (121047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [14, 7, 21, 4, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (120029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 57, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (121363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 7⟩), [25, 28, 23, 55, 48], ⟨areaIndex (6, 7, 9), true, ((mkRat (129) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [52, 28, 23, 30, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (100929) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [57, 25, 30, 13, 16, 24, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (153301) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 14, 5, 4, 54, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (169683) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [13, 30, 25, 57, 15, 58, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (2433) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [14, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (145507) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [12, 62, 54], ⟨areaIndex (3, 4, 5), true, ((mkRat (6387) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 63, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (21357) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (723) 2500))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [52, 23, 60], ⟨areaIndex (4, 6, 8), true, ((mkRat (288003) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [53, 28, 59], ⟨areaIndex (5, 7, 9), true, ((mkRat (59691) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 60], ⟨areaIndex (5, 8, 9), true, ((mkRat (286929) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 7, 4, 1) [5, 6, 9] false), [31], ⟨areaIndex (0, 4, 7), true, ((mkRat (154889) 250000))⟩⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6, 9] false), [31], ⟨areaIndex (0, 4, 8), true, ((mkRat (154889) 250000))⟩⟩,
    ⟨.relation (.quad (0, 8, 4, 1) [5, 6, 9] false), [37], ⟨areaIndex (0, 1, 4), true, ((mkRat (97967) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (8, 4, 1, 5) [6, 9] true 1)) ⟨areaIndex (4, 5, 8), areaIndex (1, 4, 8), areaIndex (1, 5, 8), (mkRat (53103) 62500)⟩, [21, 41], ⟨areaIndex (1, 5, 8), true, ((mkRat (2489) 12500))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 8, 7) [6, 9] false 2)) ⟨areaIndex (4, 5, 7), areaIndex (4, 5, 8), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [20, 46], ⟨areaIndex (5, 7, 8), true, ((mkRat (140221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 1, false⟩, [32, 74, 7, 0, 32], ⟨areaIndex (0, 1, 5), false, ((mkRat (295017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 4, false⟩, [32, 74, 7, 0, 31, 41], ⟨areaIndex (1, 4, 5), false, ((mkRat (248037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 7, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (715747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 5, false⟩, [43, 52, 61, 15, 65, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (143897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 4, 8, true⟩, [45, 69, 25, 79, 21, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (94723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [78, 27, 68, 54, 31, 76, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (702277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [78, 27, 68, 54, 77, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (482967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 7, false⟩, [78, 27, 68, 54, 66, 56, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (136601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [78, 27, 68, 54, 78], ⟨areaIndex (4, 5, 6), false, ((mkRat (41843) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [78, 27, 68, 54, 78], ⟨areaIndex (4, 6, 8), false, ((mkRat (238331) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [78, 70, 80, 79, 66, 56, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (39283) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [78, 70, 80, 79, 78], ⟨areaIndex (4, 5, 9), false, ((mkRat (66819) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [78, 70, 80, 79, 78], ⟨areaIndex (5, 8, 9), false, ((mkRat (477127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [85, 60, 80, 23, 54, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (82217) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [88, 60, 28, 27, 21, 89], ⟨areaIndex (4, 5, 6), true, ((mkRat (167323) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 3, 0, 1, 4), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 3) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 7) true .box), ((mkRat (19729) 25000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (22557383) 28343750))⟩⟩) ⟨areaIndex (3, 4, 7), areaIndex (1, 4, 7), areaIndex (1, 3, 7), (mkRat (20164) 15625)⟩, [66, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (2403) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [81, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (516277) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [12, 62, 90], ⟨areaIndex (3, 4, 5), true, ((mkRat (215003) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 86, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (76483) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [78, 90, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (7116) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [78, 80, 89], ⟨areaIndex (5, 8, 9), false, ((mkRat (45659) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 8⟩), [94, 21, 93, 24, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (371223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [80, 90, 21, 23, 95], ⟨areaIndex (4, 5, 9), true, ((mkRat (176519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 98, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (98411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 90, 75, 78], ⟨areaIndex (5, 6, 7), true, ((mkRat (61477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 98, 27, 96], ⟨areaIndex (4, 5, 6), true, ((mkRat (17731) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [67, 28, 23, 100, 84], ⟨areaIndex (6, 7, 9), true, ((mkRat (57253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [97, 7, 21, 64, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (286289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [99, 28, 23, 70, 87], ⟨areaIndex (6, 8, 9), true, ((mkRat (1676) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 97, 5, 64, 101, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (49653) 250000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [94, 70, 25, 103, 15, 75, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (2609) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [94, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (4027) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [97, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (383237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 106, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (2467) 6250))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [105, 17, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (96153) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [78, 101, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (445437) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [99, 78, 98], ⟨areaIndex (5, 8, 9), false, ((mkRat (440817) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 102], ⟨areaIndex (4, 6, 7), true, ((mkRat (150253) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [99, 23, 104], ⟨areaIndex (4, 6, 8), true, ((mkRat (11947) 40000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 104], ⟨areaIndex (5, 8, 9), true, ((mkRat (18329) 62500))⟩⟩,
    ⟨.support (.relation (.supportQuad (5, 4, 8, 7) [6, 9] false 2)) ⟨areaIndex (4, 5, 7), areaIndex (4, 5, 8), areaIndex (5, 7, 8), (mkRat (897) 1000)⟩, [20, 78], ⟨areaIndex (5, 7, 8), true, ((mkRat (140233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [81, 10, 5, 0, 31, 82], ⟨areaIndex (1, 4, 5), false, ((mkRat (51043) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [81, 10, 5, 0, 107, 91, 83], ⟨areaIndex (3, 5, 7), true, ((mkRat (154917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [78, 27, 114, 101, 31, 92, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (83393) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [78, 27, 114, 101, 117, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (444721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [78, 27, 114, 101, 78], ⟨areaIndex (4, 5, 6), false, ((mkRat (40509) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [78, 115, 99, 98, 109, 118, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (225137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [78, 115, 99, 98, 78], ⟨areaIndex (4, 5, 9), false, ((mkRat (40509) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [111, 104, 99, 23, 101, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (184069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [112, 104, 28, 27, 21, 124], ⟨areaIndex (4, 5, 6), true, ((mkRat (185247) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [119, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (60143) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [12, 105, 125], ⟨areaIndex (3, 4, 5), true, ((mkRat (476859) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 122, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (411137) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [78, 125, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (7) 16))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [78, 99, 124], ⟨areaIndex (5, 8, 9), false, ((mkRat (433267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 5, 7, 8⟩), [128, 21, 127, 24, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (1603) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [99, 125, 21, 23, 129], ⟨areaIndex (4, 5, 9), true, ((mkRat (189193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 132, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (24961) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 125, 116, 78], ⟨areaIndex (5, 6, 7), true, ((mkRat (31617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 132, 27, 130], ⟨areaIndex (4, 5, 6), true, ((mkRat (7583) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [113, 28, 23, 134, 121], ⟨areaIndex (6, 7, 9), true, ((mkRat (12253) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [128, 6, 20, 107, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (451) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [131, 7, 21, 108, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (183547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [133, 28, 23, 115, 123], ⟨areaIndex (6, 8, 9), true, ((mkRat (112811) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [138, 25, 115, 128, 110, 24, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (46309) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 131, 5, 108, 135, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (227423) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 115, 23, 138, 15, 27, 78], ⟨areaIndex (3, 6, 9), true, ((mkRat (48943) 500000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [128, 115, 25, 138, 15, 116, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (117187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [128, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (5729) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [131, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (103191) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 143, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (210187) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 140, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (424389) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [141, 142, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (418309) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [78, 135, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (108293) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [133, 78, 132], ⟨areaIndex (5, 8, 9), false, ((mkRat (42671) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 136], ⟨areaIndex (4, 6, 7), true, ((mkRat (30853) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [133, 23, 139], ⟨areaIndex (4, 6, 8), true, ((mkRat (61131) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 139], ⟨areaIndex (5, 8, 9), true, ((mkRat (298811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [119, 10, 5, 0, 31, 120], ⟨areaIndex (1, 4, 5), false, ((mkRat (376831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [78, 27, 152, 135, 31, 126, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (162143) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [78, 27, 152, 135, 154, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (429337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [78, 27, 152, 135, 78], ⟨areaIndex (4, 5, 6), false, ((mkRat (79273) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [78, 153, 133, 132, 146, 137, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (49631) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [78, 153, 133, 132, 78], ⟨areaIndex (4, 5, 9), false, ((mkRat (79273) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [149, 139, 133, 23, 135, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (96347) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [150, 139, 28, 27, 21, 160], ⟨areaIndex (4, 5, 6), true, ((mkRat (193251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [155, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (115643) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 158, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (86831) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [78, 161, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (53687) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [78, 133, 160], ⟨areaIndex (5, 8, 9), false, ((mkRat (423209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [133, 161, 21, 23, 164], ⟨areaIndex (4, 5, 9), true, ((mkRat (97599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 166, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (100523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 161, 116, 78], ⟨areaIndex (5, 6, 7), true, ((mkRat (128037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 166, 27, 165], ⟨areaIndex (4, 5, 6), true, ((mkRat (977) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [151, 28, 23, 168, 157], ⟨areaIndex (6, 7, 9), true, ((mkRat (3201) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [163, 6, 20, 144, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (62107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [147, 7, 21, 145, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (394563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [44, 37, 147, 7, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (922299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 172, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (70719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [167, 28, 23, 153, 159], ⟨areaIndex (6, 8, 9), true, ((mkRat (366) 3125))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [172, 25, 153, 163, 148, 24, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (31199) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 147, 5, 145, 169, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (239771) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 153, 23, 172, 15, 27, 78], ⟨areaIndex (3, 6, 9), true, ((mkRat (3193) 31250))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [163, 153, 25, 172, 15, 174, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (15681) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [163, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (77367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [147, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (436403) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 179, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (13653) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 176, 167], ⟨areaIndex (3, 4, 8), true, ((mkRat (88623) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [177, 178, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (434947) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [78, 169, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (427347) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 8, 9)), [167, 78, 166], ⟨areaIndex (5, 8, 9), false, ((mkRat (210013) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (7851) 25000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [167, 23, 175], ⟨areaIndex (4, 6, 8), true, ((mkRat (310643) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 175], ⟨areaIndex (5, 8, 9), true, ((mkRat (3789) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [155, 10, 5, 0, 31, 156], ⟨areaIndex (1, 4, 5), false, ((mkRat (72783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 7, 0, 34, 38, 183], ⟨areaIndex (3, 4, 5), false, ((mkRat (409757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 7, 0, 173, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (102643) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [78, 27, 188, 169, 31, 162, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (637717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [78, 27, 188, 169, 190, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (84427) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [78, 27, 188, 169, 191, 192], ⟨areaIndex (3, 5, 6), false, ((mkRat (232273) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [78, 27, 188, 169, 78], ⟨areaIndex (4, 5, 6), false, ((mkRat (39013) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [78, 189, 167, 166, 182, 171, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (260469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [78, 189, 167, 166, 78], ⟨areaIndex (4, 5, 9), false, ((mkRat (39013) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [185, 175, 167, 23, 169, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (3078) 15625))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [186, 175, 28, 27, 21, 199], ⟨areaIndex (4, 5, 6), true, ((mkRat (98639) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [193, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (451717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 197, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (446469) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [78, 200, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (425469) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [78, 167, 199], ⟨areaIndex (5, 8, 9), false, ((mkRat (52279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 202, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (144617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [167, 200, 21, 23, 203], ⟨areaIndex (4, 5, 9), true, ((mkRat (39661) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 206, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (50437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [172, 5, 3, 27, 195], ⟨areaIndex (0, 5, 8), true, ((mkRat (97607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 200, 174, 78], ⟨areaIndex (5, 6, 7), true, ((mkRat (64579) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 206, 27, 204], ⟨areaIndex (4, 5, 6), true, ((mkRat (198417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [187, 28, 23, 209, 196], ⟨areaIndex (6, 7, 9), true, ((mkRat (132063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [202, 6, 20, 180, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (26621) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [183, 208, 21, 181, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (419003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [192, 37, 183, 208, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (915057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [18, 72, 24, 181, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (68601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 213, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (144613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [207, 28, 23, 189, 198], ⟨areaIndex (6, 8, 9), true, ((mkRat (120381) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 205, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (100037) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [213, 25, 189, 202, 184, 24, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (32631) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 183, 5, 181, 210, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (49813) 200000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 189, 23, 213, 15, 27, 78], ⟨areaIndex (3, 6, 9), true, ((mkRat (13239) 125000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [202, 189, 25, 213, 15, 216, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (262313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 208], ⟨areaIndex (1, 5, 8), false, ((mkRat (691547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [202, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (160891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [183, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (455129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 222, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (448313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 219, 207], ⟨areaIndex (3, 4, 8), true, ((mkRat (227461) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [220, 221, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (447977) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 211], ⟨areaIndex (4, 6, 7), true, ((mkRat (318063) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [207, 23, 217], ⟨areaIndex (4, 6, 8), true, ((mkRat (62851) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 217], ⟨areaIndex (5, 8, 9), true, ((mkRat (306381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [193, 10, 5, 0, 31, 194], ⟨areaIndex (1, 4, 5), false, ((mkRat (357699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 208, 0, 34, 38, 227], ⟨areaIndex (3, 4, 5), false, ((mkRat (817249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 208, 0, 214, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (101909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 208, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (357299) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [43, 207, 219, 15, 2, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (12413) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [235, 27, 230, 210, 31, 201, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (63043) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [235, 27, 230, 210, 232, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (417883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, true⟩, [235, 27, 230, 210, 232, 223], ⟨areaIndex (1, 5, 6), false, ((mkRat (171991) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [235, 27, 230, 210, 233, 234], ⟨areaIndex (3, 5, 6), false, ((mkRat (457303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [235, 27, 230, 210, 235], ⟨areaIndex (4, 5, 6), false, ((mkRat (307343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [235, 27, 230, 210, 235], ⟨areaIndex (4, 6, 8), false, ((mkRat (423181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 7, false⟩, [235, 231, 207, 206, 71, 6, 215], ⟨areaIndex (0, 7, 9), true, ((mkRat (13241) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [235, 231, 207, 206, 226, 212, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (269789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [235, 231, 207, 206, 235], ⟨areaIndex (4, 5, 9), false, ((mkRat (307343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [235, 231, 207, 206, 235], ⟨areaIndex (5, 8, 9), false, ((mkRat (415419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [242, 217, 207, 23, 210, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (199813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [246, 217, 28, 27, 21, 247], ⟨areaIndex (4, 5, 6), true, ((mkRat (100049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [237, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (44443) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [25, 236, 243], ⟨areaIndex (0, 4, 7), true, ((mkRat (622633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 244, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (455789) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [235, 248, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (843) 2000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [235, 207, 247], ⟨areaIndex (5, 8, 9), false, ((mkRat (413911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 251, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (72833) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [207, 248, 21, 23, 252], ⟨areaIndex (4, 5, 9), true, ((mkRat (50253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 255, 25, 21, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (5059) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [220, 0, 218, 5, 239], ⟨areaIndex (0, 3, 5), true, ((mkRat (5899) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [213, 5, 257, 27, 240], ⟨areaIndex (0, 5, 8), true, ((mkRat (20881) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 248, 216, 235], ⟨areaIndex (5, 6, 7), true, ((mkRat (130813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 255, 27, 253], ⟨areaIndex (4, 5, 6), true, ((mkRat (25137) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [229, 28, 23, 259, 241], ⟨areaIndex (6, 7, 9), true, ((mkRat (67913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [251, 6, 20, 224, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (275987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [227, 258, 21, 225, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (219937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [234, 37, 227, 258, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (901951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [18, 72, 24, 225, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (27927) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 263, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (5893) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [256, 28, 23, 231, 245], ⟨areaIndex (6, 8, 9), true, ((mkRat (4933) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 254, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (20027) 200000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [263, 25, 231, 251, 228, 24, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (270121) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 227, 5, 225, 260, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (16023) 62500))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 231, 23, 263, 15, 27, 235], ⟨areaIndex (3, 6, 9), true, ((mkRat (109223) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [251, 231, 25, 263, 15, 266, 235], ⟨areaIndex (3, 7, 9), true, ((mkRat (271837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 258], ⟨areaIndex (1, 5, 8), false, ((mkRat (684749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [251, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (165551) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [227, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (58367) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 272, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (457837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 269, 256], ⟨areaIndex (3, 4, 8), true, ((mkRat (464301) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [270, 271, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (458591) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 261], ⟨areaIndex (4, 6, 7), true, ((mkRat (160913) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [256, 23, 267], ⟨areaIndex (4, 6, 8), true, ((mkRat (63501) 200000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [259, 28, 261], ⟨areaIndex (5, 7, 9), true, ((mkRat (359639) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 267], ⟨areaIndex (5, 8, 9), true, ((mkRat (12373) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [237, 10, 5, 0, 31, 238], ⟨areaIndex (1, 4, 5), false, ((mkRat (353957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 258, 0, 34, 38, 277], ⟨areaIndex (3, 4, 5), false, ((mkRat (814753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 258, 0, 264, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (201217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 7, false⟩, [32, 74, 258, 0, 36, 40, 24], ⟨areaIndex (4, 5, 7), false, ((mkRat (410747) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 258, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (712901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 4, 8, true⟩, [286, 281, 25, 255, 21, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (50661) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [287, 27, 280, 260, 31, 249, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (624623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [287, 27, 280, 260, 283, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (207319) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, true⟩, [287, 27, 280, 260, 283, 273], ⟨areaIndex (1, 5, 6), false, ((mkRat (33663) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [287, 27, 280, 260, 284, 285], ⟨areaIndex (3, 5, 6), false, ((mkRat (224549) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [287, 27, 280, 260, 287], ⟨areaIndex (4, 5, 6), false, ((mkRat (75599) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [287, 27, 280, 260, 287], ⟨areaIndex (4, 6, 8), false, ((mkRat (83761) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 7, false⟩, [287, 282, 288, 255, 250, 6, 265], ⟨areaIndex (0, 7, 9), true, ((mkRat (67191) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [287, 282, 288, 255, 276, 262, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (69327) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [287, 282, 288, 255, 287], ⟨areaIndex (4, 5, 9), false, ((mkRat (151127) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [287, 282, 288, 255, 287], ⟨areaIndex (5, 8, 9), false, ((mkRat (410567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [294, 267, 288, 23, 260, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (202761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [298, 267, 28, 27, 21, 299], ⟨areaIndex (4, 5, 6), true, ((mkRat (20313) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [289, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (438623) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 296, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (115827) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 269, 288], ⟨areaIndex (3, 4, 8), true, ((mkRat (464443) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [287, 300, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (416771) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [287, 288, 299], ⟨areaIndex (5, 8, 9), false, ((mkRat (204409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 302, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (146513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 72, 288, 2, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (199133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [288, 300, 21, 23, 304], ⟨areaIndex (4, 5, 9), true, ((mkRat (40849) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 308, 25, 21, 286], ⟨areaIndex (4, 8, 9), true, ((mkRat (12711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [270, 0, 268, 5, 291], ⟨areaIndex (0, 3, 5), true, ((mkRat (9849) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [263, 5, 310, 27, 292], ⟨areaIndex (0, 5, 8), true, ((mkRat (22297) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 300, 266, 287], ⟨areaIndex (5, 6, 7), true, ((mkRat (4141) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 308, 27, 305], ⟨areaIndex (4, 5, 6), true, ((mkRat (204337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [279, 28, 23, 312, 293], ⟨areaIndex (6, 7, 9), true, ((mkRat (8733) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [302, 6, 20, 274, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (35429) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [303, 311, 21, 275, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (227489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [285, 37, 303, 311, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (883397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [18, 72, 24, 275, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (141169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 316, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (18661) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [309, 28, 23, 282, 297], ⟨areaIndex (6, 8, 9), true, ((mkRat (126463) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 306, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (50107) 500000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [316, 25, 282, 302, 278, 24, 286], ⟨areaIndex (3, 8, 9), true, ((mkRat (277877) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 303, 5, 275, 313, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (262147) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 282, 23, 316, 15, 27, 287], ⟨areaIndex (3, 6, 9), true, ((mkRat (111837) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [302, 282, 25, 316, 15, 319, 287], ⟨areaIndex (3, 7, 9), true, ((mkRat (55971) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 311], ⟨areaIndex (1, 5, 8), false, ((mkRat (677669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [302, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (338621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [303, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (476457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 307, 295], ⟨areaIndex (0, 4, 7), true, ((mkRat (78511) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 325, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (93171) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 322, 309], ⟨areaIndex (3, 4, 8), true, ((mkRat (94513) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [323, 324, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (58373) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 314], ⟨areaIndex (4, 6, 7), true, ((mkRat (10179) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [309, 23, 320], ⟨areaIndex (4, 6, 8), true, ((mkRat (321151) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [312, 28, 314], ⟨areaIndex (5, 7, 9), true, ((mkRat (9131) 25000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 320], ⟨areaIndex (5, 8, 9), true, ((mkRat (312463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [289, 10, 5, 0, 31, 290], ⟨areaIndex (1, 4, 5), false, ((mkRat (87771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 311, 0, 34, 38, 331], ⟨areaIndex (3, 4, 5), false, ((mkRat (812313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 311, 0, 317, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (791393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 7, false⟩, [32, 74, 311, 0, 36, 40, 24], ⟨areaIndex (4, 5, 7), false, ((mkRat (819463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 311, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (355567) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 4, 8, true⟩, [340, 335, 25, 308, 21, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (5097) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [341, 27, 334, 313, 31, 301, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (154779) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [341, 27, 334, 313, 337, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (205787) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, true⟩, [341, 27, 334, 313, 337, 326], ⟨areaIndex (1, 5, 6), false, ((mkRat (164461) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [341, 27, 334, 313, 338, 339], ⟨areaIndex (3, 5, 6), false, ((mkRat (439459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [341, 27, 334, 313, 341], ⟨areaIndex (4, 5, 6), false, ((mkRat (296983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [341, 27, 334, 313, 341], ⟨areaIndex (4, 6, 8), false, ((mkRat (413797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 7, false⟩, [341, 336, 342, 308, 329, 6, 318], ⟨areaIndex (0, 7, 9), true, ((mkRat (68389) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [341, 336, 342, 308, 330, 315, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (2273) 8000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [341, 336, 342, 308, 341], ⟨areaIndex (4, 5, 9), false, ((mkRat (296731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [341, 336, 342, 308, 341], ⟨areaIndex (5, 8, 9), false, ((mkRat (404949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [348, 320, 342, 23, 313, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (206313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [352, 320, 28, 27, 21, 353], ⟨areaIndex (4, 5, 6), true, ((mkRat (51691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [343, 10, 5], ⟨areaIndex (0, 1, 5), false, ((mkRat (108279) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 350, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (3761) 8000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 322, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (472817) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [341, 354, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (41137) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [341, 342, 353], ⟨areaIndex (5, 8, 9), false, ((mkRat (402881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 356, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (1841) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 72, 342, 2, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (199857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [342, 354, 21, 23, 358], ⟨areaIndex (4, 5, 9), true, ((mkRat (52033) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 362, 25, 21, 340], ⟨areaIndex (4, 8, 9), true, ((mkRat (51191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [323, 0, 321, 5, 345], ⟨areaIndex (0, 3, 5), true, ((mkRat (51227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [316, 5, 364, 27, 346], ⟨areaIndex (0, 5, 8), true, ((mkRat (23593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 354, 319, 341], ⟨areaIndex (5, 6, 7), true, ((mkRat (26833) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 362, 27, 359], ⟨areaIndex (4, 5, 6), true, ((mkRat (41649) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [333, 28, 23, 366, 347], ⟨areaIndex (6, 7, 9), true, ((mkRat (28803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [356, 6, 20, 327, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (28951) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [357, 365, 21, 328, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (467817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [339, 37, 357, 365, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (430799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [18, 72, 24, 328, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (71203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 370, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (37739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [363, 28, 23, 336, 351], ⟨areaIndex (6, 8, 9), true, ((mkRat (65009) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 360, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (20057) 200000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [370, 25, 336, 356, 332, 24, 340], ⟨areaIndex (3, 8, 9), true, ((mkRat (285349) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 357, 5, 328, 367, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (267699) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 336, 23, 370, 15, 27, 341], ⟨areaIndex (3, 6, 9), true, ((mkRat (28551) 250000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [356, 336, 25, 370, 15, 373, 341], ⟨areaIndex (3, 7, 9), true, ((mkRat (4492) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 365], ⟨areaIndex (1, 5, 8), false, ((mkRat (671189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [356, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (172719) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [357, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (484831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 361, 349], ⟨areaIndex (0, 4, 7), true, ((mkRat (317401) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 379, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (29593) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 376, 363], ⟨areaIndex (3, 4, 8), true, ((mkRat (480731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [377, 378, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (474903) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [25, 23, 368], ⟨areaIndex (4, 6, 7), true, ((mkRat (66003) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [363, 23, 374], ⟨areaIndex (4, 6, 8), true, ((mkRat (1627) 5000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [366, 28, 368], ⟨areaIndex (5, 7, 9), true, ((mkRat (18559) 50000))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 374], ⟨areaIndex (5, 8, 9), true, ((mkRat (158009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [343, 10, 5, 0, 31, 344], ⟨areaIndex (1, 4, 5), false, ((mkRat (2787) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 365, 0, 34, 38, 385], ⟨areaIndex (3, 4, 5), false, ((mkRat (25313) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 365, 0, 371, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (98309) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 7, false⟩, [32, 74, 365, 0, 36, 40, 24], ⟨areaIndex (4, 5, 7), false, ((mkRat (204401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 365, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (709517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 4, 8, true⟩, [394, 389, 25, 362, 21, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (51307) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, false⟩, [395, 27, 388, 367, 31, 355, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (122667) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 4, false⟩, [395, 27, 388, 367, 391, 41], ⟨areaIndex (1, 4, 6), false, ((mkRat (408363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, true⟩, [395, 27, 388, 367, 391, 380], ⟨areaIndex (1, 5, 6), false, ((mkRat (64211) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [395, 27, 388, 367, 392, 393], ⟨areaIndex (3, 5, 6), false, ((mkRat (86323) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 5, true⟩, [395, 27, 388, 367, 395], ⟨areaIndex (4, 5, 6), false, ((mkRat (291117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [395, 27, 388, 367, 395], ⟨areaIndex (4, 6, 8), false, ((mkRat (25517) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 7, false⟩, [395, 27, 388, 367, 20, 373], ⟨areaIndex (5, 6, 7), true, ((mkRat (16909) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 7, false⟩, [395, 390, 396, 362, 383, 6, 372], ⟨areaIndex (0, 7, 9), true, ((mkRat (34881) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [395, 390, 396, 362, 384, 369, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (290889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 4, 5, true⟩, [395, 390, 396, 362, 395], ⟨areaIndex (4, 5, 9), false, ((mkRat (58177) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [395, 390, 396, 362, 395], ⟨areaIndex (5, 8, 9), false, ((mkRat (398771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [402, 374, 396, 23, 367, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (8417) 40000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [407, 374, 28, 27, 21, 408], ⟨areaIndex (4, 5, 6), true, ((mkRat (105463) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 405, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (476889) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 376, 396], ⟨areaIndex (3, 4, 8), true, ((mkRat (480963) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [395, 409, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (405591) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 9), [395, 396, 408], ⟨areaIndex (5, 8, 9), false, ((mkRat (198239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 410, 1, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (74021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 72, 396, 2, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (100323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [396, 409, 21, 23, 412], ⟨areaIndex (4, 5, 9), true, ((mkRat (106247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 416, 25, 21, 394], ⟨areaIndex (4, 8, 9), true, ((mkRat (10311) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [377, 0, 375, 5, 399], ⟨areaIndex (0, 3, 5), true, ((mkRat (106593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [369, 5, 418, 403, 400], ⟨areaIndex (0, 5, 7), true, ((mkRat (95787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [370, 5, 418, 27, 400], ⟨areaIndex (0, 5, 8), true, ((mkRat (15471) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 7, 8⟩), [20, 27, 409, 373, 395], ⟨areaIndex (5, 6, 7), true, ((mkRat (67921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [21, 28, 416, 27, 413], ⟨areaIndex (4, 5, 6), true, ((mkRat (26579) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 9⟩), [387, 28, 23, 421, 401], ⟨areaIndex (6, 7, 9), true, ((mkRat (74411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [410, 419, 20, 381, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (148229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [411, 420, 21, 382, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (239697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [393, 37, 411, 420, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (170067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [18, 72, 24, 382, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (71747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 425, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (7623) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 4, 5, 6, 8⟩), [417, 28, 23, 390, 406], ⟨areaIndex (6, 8, 9), true, ((mkRat (134001) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 414, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (25089) 250000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [425, 25, 390, 410, 386, 24, 394], ⟨areaIndex (3, 8, 9), true, ((mkRat (146437) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [2, 27, 411, 5, 382, 422, 37], ⟨areaIndex (3, 5, 6), true, ((mkRat (136651) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 3 4 7), [36, 393, 2, 428, 410, 420, 21], ⟨areaIndex (0, 3, 7), false, ((mkRat (821869) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 9), [12, 390, 23, 425, 15, 27, 395], ⟨areaIndex (3, 6, 9), true, ((mkRat (3639) 31250))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [410, 390, 25, 425, 15, 428, 395], ⟨areaIndex (3, 7, 9), true, ((mkRat (147613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 420], ⟨areaIndex (1, 5, 8), false, ((mkRat (332693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [410, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (176101) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [411, 2, 37], ⟨areaIndex (0, 3, 8), true, ((mkRat (492977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 415, 404], ⟨areaIndex (0, 4, 7), true, ((mkRat (80307) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 435, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (240613) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 431, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (61123) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [432, 434, 28], ⟨areaIndex (3, 5, 9), true, ((mkRat (1931) 4000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [417, 23, 429], ⟨areaIndex (4, 6, 8), true, ((mkRat (330111) 1000000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 9)), [421, 28, 423], ⟨areaIndex (5, 7, 9), true, ((mkRat (5901) 15625))⟩⟩,
    ⟨.relation (.affine (5, 6, 8, 9)), [27, 28, 429], ⟨areaIndex (5, 8, 9), true, ((mkRat (320001) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (8, 5, 1, 4) [6, 9] false 1)) ⟨areaIndex (4, 5, 8), areaIndex (1, 5, 8), areaIndex (1, 4, 8), (mkRat (53103) 62500)⟩, [21, 436], ⟨areaIndex (1, 4, 8), true, ((mkRat (75253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 4, false⟩, [397, 10, 5, 0, 31, 398], ⟨areaIndex (1, 4, 5), false, ((mkRat (172771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 4, true⟩, [32, 74, 420, 0, 34, 38, 441], ⟨areaIndex (3, 4, 5), false, ((mkRat (40393) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 3, 8, true⟩, [32, 74, 420, 0, 426, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (78393) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 7, false⟩, [32, 74, 420, 0, 36, 40, 24], ⟨areaIndex (4, 5, 7), false, ((mkRat (40797) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 4, 8, false⟩, [32, 74, 420, 0, 37, 41], ⟨areaIndex (4, 5, 8), false, ((mkRat (177017) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [43, 417, 431, 15, 2, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (201227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 4, 8, true⟩, [450, 444, 25, 416, 21, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (103321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, true⟩, [451, 27, 443, 422, 447, 436], ⟨areaIndex (1, 5, 6), false, ((mkRat (62633) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 5, false⟩, [451, 27, 443, 422, 448, 449], ⟨areaIndex (3, 5, 6), false, ((mkRat (424039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [451, 27, 443, 422, 451], ⟨areaIndex (4, 6, 8), false, ((mkRat (100609) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 5, 7, false⟩, [451, 27, 443, 422, 20, 428], ⟨areaIndex (5, 6, 7), true, ((mkRat (27387) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 0, 7, false⟩, [451, 445, 453, 416, 439, 419, 427], ⟨areaIndex (0, 7, 9), true, ((mkRat (357163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 3, 7, false⟩, [451, 445, 453, 416, 440, 424, 18], ⟨areaIndex (3, 7, 9), true, ((mkRat (298141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 9, 5, 8, true⟩, [451, 445, 453, 416, 451], ⟨areaIndex (5, 8, 9), false, ((mkRat (392253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 4, 5, false⟩, [456, 429, 453, 23, 422, 21], ⟨areaIndex (4, 5, 9), true, ((mkRat (214969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 8, 9), 6, 4, 5, false⟩, [460, 429, 28, 27, 21, 461], ⟨areaIndex (4, 5, 6), true, ((mkRat (215509) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [25, 452, 458], ⟨areaIndex (0, 4, 7), true, ((mkRat (65139) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [15, 459, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (484141) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [15, 431, 453], ⟨areaIndex (3, 4, 8), true, ((mkRat (97839) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [451, 462, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (399559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 464, 1, 433], ⟨areaIndex (2, 3, 4), true, ((mkRat (29923) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [15, 72, 453, 2, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (100737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [24, 9, 20, 446, 451], ⟨areaIndex (1, 4, 7), true, ((mkRat (15973) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [453, 462, 21, 23, 466], ⟨areaIndex (4, 5, 9), true, ((mkRat (217261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [24, 470, 25, 21, 450], ⟨areaIndex (4, 8, 9), true, ((mkRat (12983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [432, 0, 430, 5, 454], ⟨areaIndex (0, 3, 5), true, ((mkRat (27741) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 7⟩), [424, 5, 472, 457, 455], ⟨areaIndex (0, 5, 7), true, ((mkRat (25213) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [425, 5, 472, 27, 455], ⟨areaIndex (0, 5, 8), true, ((mkRat (32369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 5⟩), [464, 473, 20, 437, 36], ⟨areaIndex (3, 5, 7), true, ((mkRat (304603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 5⟩), [465, 474, 21, 438, 37], ⟨areaIndex (3, 5, 8), true, ((mkRat (122713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 5, 7⟩), [18, 21, 476, 24, 43], ⟨areaIndex (5, 7, 8), true, ((mkRat (153949) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 9, 467, 0, 2, 8, 33], ⟨areaIndex (1, 3, 5), true, ((mkRat (50251) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [464, 0, 463, 478, 437, 9, 34], ⟨areaIndex (1, 5, 7), true, ((mkRat (28899) 200000))⟩⟩,
    ⟨.relation (.six 4 7 3 5 8 9), [476, 25, 445, 464, 442, 24, 450], ⟨areaIndex (3, 8, 9), true, ((mkRat (300843) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 7 9), [464, 445, 25, 476, 15, 477, 451], ⟨areaIndex (3, 7, 9), true, ((mkRat (30349) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [478, 472, 0], ⟨areaIndex (0, 1, 3), true, ((mkRat (152233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [479, 0, 473], ⟨areaIndex (0, 1, 7), true, ((mkRat (338347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [74, 0, 474], ⟨areaIndex (0, 1, 8), true, ((mkRat (105399) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [32, 0, 474], ⟨areaIndex (1, 5, 8), false, ((mkRat (329839) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [464, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (179727) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [25, 468, 458], ⟨areaIndex (0, 4, 7), true, ((mkRat (651637) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [15, 481, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (48949) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [15, 480, 471], ⟨areaIndex (3, 4, 8), true, ((mkRat (497707) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (8, 5, 1, 4) [6, 9] false 1)) ⟨areaIndex (4, 5, 8), areaIndex (1, 5, 8), areaIndex (1, 4, 8), (mkRat (53103) 62500)⟩, [21, 485], ⟨areaIndex (1, 4, 8), true, ((mkRat (155169) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 486 (0, 3, 7) true, [((mkRat (-179727) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 482 (0, 1, 3) false, [((mkRat (-152233) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 487 (0, 4, 7) false, [((mkRat (-651637) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 483 (0, 1, 7) false, [((mkRat (-338347) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 72 (0, 4, 8) false, [((mkRat (-154889) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 484 (0, 1, 8) false, [((mkRat (-105399) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 73 (0, 1, 4) false, [((mkRat (-97967) 500000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 488 (3, 4, 7) false, [((mkRat (-148949) 100000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 489 (3, 4, 8) false, [((mkRat (-1497707) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 24 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 469 (1, 4, 7) false, [((mkRat (-15973) 100000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 490 (1, 4, 8) false, [((mkRat (-155169) 1000000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 8 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 475 (3, 5, 7) false, [((mkRat (-304603) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (4, 5, 8) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩],
    [⟨0, 9, true, ((mkRat (103891) 250000))⟩,
    ⟨1, 0, true, ((mkRat (152233) 500000))⟩,
    ⟨2, 8, true, ((mkRat (172571) 250000))⟩,
    ⟨3, 0, true, ((mkRat (338347) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (337833) 500000))⟩,
    ⟨5, 0, true, ((mkRat (119479) 250000))⟩,
    ⟨6, 0, true, ((mkRat (486887) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (97967) 500000))⟩,
    ⟨7, 2, false, ((mkRat (17087) 62500))⟩,
    ⟨7, 3, false, ((mkRat (379733) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (10501) 12500))⟩,
    ⟨7, 9, true, ((mkRat (87721) 125000))⟩,
    ⟨8, 3, false, ((mkRat (66683) 200000))⟩,
    ⟨8, 10, true, ((mkRat (744673) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (21123) 25000))⟩,
    ⟨9, 9, false, ((mkRat (34579) 40000))⟩,
    ⟨10, 0, false, ((mkRat (909547) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (818159) 1000000))⟩,
    ⟨12, 4, true, ((mkRat (113669) 1000000))⟩,
    ⟨13, 4, false, ((mkRat (772661) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (3951) 6250))⟩,
    ⟨14, 4, false, ((mkRat (605169) 1000000))⟩],
    [((mkRat (486887) 1000000), (mkRat (818159) 1000000)), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (17087) 62500)), ((mkRat (97967) 500000), (mkRat (66683) 200000)), ((mkRat (113669) 1000000), (mkRat (605169) 1000000)), ((mkRat (93) 1000), (mkRat (3951) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10501) 12500), 1), ((mkRat (87721) 125000), (mkRat (34579) 40000)), ((mkRat (744673) 1000000), (mkRat (441077) 500000)), ((mkRat (21123) 25000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]⟩⟩

def bittt_node_rmmpmpEnd : CoordinateLeaf := ⟨bittt_node_rmmpmpStage0, 15⟩

def bittt_node_rmmpmpStage0Input : Box := [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]

def bittt_node_rmmpmpStage0Facts0 : List SFact := (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))

def bittt_node_rmmpmpStage0SignData1 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 0).take 8
def bittt_node_rmmpmpStage0Facts1 : List SFact := bittt_node_rmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts0
theorem bittt_node_rmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts0 bittt_node_rmmpmpStage0SignData1 = some bittt_node_rmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpmpStage0SignData2 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 8).take 8
def bittt_node_rmmpmpStage0Facts2 : List SFact := bittt_node_rmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts1
theorem bittt_node_rmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts1 bittt_node_rmmpmpStage0SignData2 = some bittt_node_rmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpmpStage0SignData3 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 16).take 8
def bittt_node_rmmpmpStage0Facts3 : List SFact := bittt_node_rmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts2
theorem bittt_node_rmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts2 bittt_node_rmmpmpStage0SignData3 = some bittt_node_rmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpmpStage0SignData4 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 24).take 8
def bittt_node_rmmpmpStage0Facts4 : List SFact := bittt_node_rmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts3
theorem bittt_node_rmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts3 bittt_node_rmmpmpStage0SignData4 = some bittt_node_rmmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpmpStage0SignData5 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 32).take 8
def bittt_node_rmmpmpStage0Facts5 : List SFact := bittt_node_rmmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts4
theorem bittt_node_rmmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts4 bittt_node_rmmpmpStage0SignData5 = some bittt_node_rmmpmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpmpStage0SignData6 : List SignStep := (bittt_node_rmmpmpStage0.signs.drop 40).take 2
def bittt_node_rmmpmpStage0Facts6 : List SFact := bittt_node_rmmpmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmpStage0Facts5
theorem bittt_node_rmmpmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts5 bittt_node_rmmpmpStage0SignData6 = some bittt_node_rmmpmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts0 bittt_node_rmmpmpStage0.signs = some bittt_node_rmmpmpStage0Facts6 := by
  let chunks := bittt_node_rmmpmpStage0SignData1 ++ (bittt_node_rmmpmpStage0SignData2 ++ (bittt_node_rmmpmpStage0SignData3 ++ (bittt_node_rmmpmpStage0SignData4 ++ (bittt_node_rmmpmpStage0SignData5 ++ (bittt_node_rmmpmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts0 steps = some bittt_node_rmmpmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmpmpStage0Signs4_checked (replaySigns_compose bittt_node_rmmpmpStage0Signs5_checked (bittt_node_rmmpmpStage0Signs6_checked))))))

theorem bittt_node_rmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmpmpStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Seeds_checked : bittt_node_rmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmpStage0Seeds0_checked, bittt_node_rmmpmpStage0Seeds1_checked, bittt_node_rmmpmpStage0Seeds2_checked, bittt_node_rmmpmpStage0Seeds3_checked, bittt_node_rmmpmpStage0Seeds4_checked, bittt_node_rmmpmpStage0Seeds5_checked]

def bittt_node_rmmpmpStage0Records : Array Endpoint := #[⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨458, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (22557383) 28343750))⟩,
    ⟨138, false, ((mkRat (221270161) 250000000))⟩,
    ⟨147, false, ((mkRat (709690549) 1000000000))⟩,
    ⟨148, false, ((mkRat (121173827) 200000000))⟩,
    ⟨234, false, ((mkRat (22557383) 28343750))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (822649) 1000000))⟩,
    ⟨457, false, ((mkRat (822649) 1000000))⟩,
    ⟨458, false, ((mkRat (357881339) 500000000))⟩,
    ⟨468, false, ((mkRat (529763) 1000000))⟩,
    ⟨459, false, ((mkRat (343763) 1000000))⟩,
    ⟨589, false, ((mkRat (529763) 1000000))⟩,
    ⟨37, true, ((mkRat (65267) 500000))⟩,
    ⟨459, true, ((mkRat (69079) 500000))⟩,
    ⟨489, true, ((mkRat (47037) 500000))⟩,
    ⟨567, true, ((mkRat (20451) 200000))⟩,
    ⟨456, true, ((mkRat (29217) 200000))⟩,
    ⟨579, true, ((mkRat (72117) 250000))⟩,
    ⟨357, true, ((mkRat (121047) 1000000))⟩,
    ⟨358, true, ((mkRat (120029) 500000))⟩,
    ⟨578, true, ((mkRat (121363) 1000000))⟩,
    ⟨679, true, ((mkRat (129) 1250))⟩,
    ⟨689, true, ((mkRat (100929) 1000000))⟩,
    ⟨389, true, ((mkRat (153301) 1000000))⟩,
    ⟨356, true, ((mkRat (169683) 1000000))⟩,
    ⟨379, true, ((mkRat (2433) 15625))⟩,
    ⟨38, true, ((mkRat (145507) 500000))⟩,
    ⟨345, true, ((mkRat (6387) 15625))⟩,
    ⟨347, true, ((mkRat (21357) 62500))⟩,
    ⟨467, true, ((mkRat (723) 2500))⟩,
    ⟨468, true, ((mkRat (288003) 1000000))⟩,
    ⟨579, true, ((mkRat (59691) 200000))⟩,
    ⟨589, true, ((mkRat (286929) 1000000))⟩,
    ⟨47, true, ((mkRat (154889) 250000))⟩,
    ⟨48, true, ((mkRat (154889) 250000))⟩,
    ⟨14, true, ((mkRat (97967) 500000))⟩,
    ⟨158, true, ((mkRat (2489) 12500))⟩,
    ⟨578, true, ((mkRat (140221) 1000000))⟩,
    ⟨15, false, ((mkRat (295017) 500000))⟩,
    ⟨145, false, ((mkRat (248037) 500000))⟩,
    ⟨458, false, ((mkRat (715747) 1000000))⟩,
    ⟨459, true, ((mkRat (143897) 1000000))⟩,
    ⟨489, true, ((mkRat (94723) 1000000))⟩,
    ⟨16, false, ((mkRat (702277) 1000000))⟩,
    ⟨146, false, ((mkRat (482967) 1000000))⟩,
    ⟨367, true, ((mkRat (136601) 1000000))⟩,
    ⟨456, false, ((mkRat (41843) 125000))⟩,
    ⟨468, false, ((mkRat (238331) 500000))⟩,
    ⟨379, true, ((mkRat (39283) 200000))⟩,
    ⟨459, false, ((mkRat (66819) 200000))⟩,
    ⟨589, false, ((mkRat (477127) 1000000))⟩,
    ⟨459, true, ((mkRat (82217) 500000))⟩,
    ⟨456, true, ((mkRat (167323) 1000000))⟩,
    ⟨137, true, ((mkRat (2403) 15625))⟩,
    ⟨15, false, ((mkRat (516277) 1000000))⟩,
    ⟨345, true, ((mkRat (215003) 500000))⟩,
    ⟨347, true, ((mkRat (76483) 200000))⟩,
    ⟨468, false, ((mkRat (7116) 15625))⟩,
    ⟨589, false, ((mkRat (45659) 100000))⟩,
    ⟨348, true, ((mkRat (371223) 1000000))⟩,
    ⟨459, true, ((mkRat (176519) 1000000))⟩,
    ⟨489, true, ((mkRat (98411) 1000000))⟩,
    ⟨567, true, ((mkRat (61477) 500000))⟩,
    ⟨456, true, ((mkRat (17731) 100000))⟩,
    ⟨679, true, ((mkRat (57253) 500000))⟩,
    ⟨358, true, ((mkRat (286289) 1000000))⟩,
    ⟨689, true, ((mkRat (1676) 15625))⟩,
    ⟨356, true, ((mkRat (49653) 250000))⟩,
    ⟨379, true, ((mkRat (2609) 12500))⟩,
    ⟨37, true, ((mkRat (4027) 15625))⟩,
    ⟨38, true, ((mkRat (383237) 1000000))⟩,
    ⟨347, true, ((mkRat (2467) 6250))⟩,
    ⟨359, true, ((mkRat (96153) 250000))⟩,
    ⟨468, false, ((mkRat (445437) 1000000))⟩,
    ⟨589, false, ((mkRat (440817) 1000000))⟩,
    ⟨467, true, ((mkRat (150253) 500000))⟩,
    ⟨468, true, ((mkRat (11947) 40000))⟩,
    ⟨589, true, ((mkRat (18329) 62500))⟩,
    ⟨578, true, ((mkRat (140233) 1000000))⟩,
    ⟨145, false, ((mkRat (51043) 125000))⟩,
    ⟨357, true, ((mkRat (154917) 1000000))⟩,
    ⟨16, false, ((mkRat (83393) 125000))⟩,
    ⟨146, false, ((mkRat (444721) 1000000))⟩,
    ⟨456, false, ((mkRat (40509) 125000))⟩,
    ⟨379, true, ((mkRat (225137) 1000000))⟩,
    ⟨459, false, ((mkRat (40509) 125000))⟩,
    ⟨459, true, ((mkRat (184069) 1000000))⟩,
    ⟨456, true, ((mkRat (185247) 1000000))⟩,
    ⟨15, false, ((mkRat (60143) 125000))⟩,
    ⟨345, true, ((mkRat (476859) 1000000))⟩,
    ⟨347, true, ((mkRat (411137) 1000000))⟩,
    ⟨468, false, ((mkRat (7) 16))⟩,
    ⟨589, false, ((mkRat (433267) 1000000))⟩,
    ⟨348, true, ((mkRat (1603) 4000))⟩,
    ⟨459, true, ((mkRat (189193) 1000000))⟩,
    ⟨489, true, ((mkRat (24961) 250000))⟩,
    ⟨567, true, ((mkRat (31617) 250000))⟩,
    ⟨456, true, ((mkRat (7583) 40000))⟩,
    ⟨679, true, ((mkRat (12253) 100000))⟩,
    ⟨357, true, ((mkRat (451) 2000))⟩,
    ⟨358, true, ((mkRat (183547) 500000))⟩,
    ⟨689, true, ((mkRat (112811) 1000000))⟩,
    ⟨389, true, ((mkRat (46309) 200000))⟩,
    ⟨356, true, ((mkRat (227423) 1000000))⟩,
    ⟨369, true, ((mkRat (48943) 500000))⟩,
    ⟨379, true, ((mkRat (117187) 500000))⟩,
    ⟨37, true, ((mkRat (5729) 20000))⟩,
    ⟨38, true, ((mkRat (103191) 250000))⟩,
    ⟨347, true, ((mkRat (210187) 500000))⟩,
    ⟨348, true, ((mkRat (424389) 1000000))⟩,
    ⟨359, true, ((mkRat (418309) 1000000))⟩,
    ⟨468, false, ((mkRat (108293) 250000))⟩,
    ⟨589, false, ((mkRat (42671) 100000))⟩,
    ⟨467, true, ((mkRat (30853) 100000))⟩,
    ⟨468, true, ((mkRat (61131) 200000))⟩,
    ⟨589, true, ((mkRat (298811) 1000000))⟩,
    ⟨145, false, ((mkRat (376831) 1000000))⟩,
    ⟨16, false, ((mkRat (162143) 250000))⟩,
    ⟨146, false, ((mkRat (429337) 1000000))⟩,
    ⟨456, false, ((mkRat (79273) 250000))⟩,
    ⟨379, true, ((mkRat (49631) 200000))⟩,
    ⟨459, false, ((mkRat (79273) 250000))⟩,
    ⟨459, true, ((mkRat (96347) 500000))⟩,
    ⟨456, true, ((mkRat (193251) 1000000))⟩,
    ⟨15, false, ((mkRat (115643) 250000))⟩,
    ⟨347, true, ((mkRat (86831) 200000))⟩,
    ⟨468, false, ((mkRat (53687) 125000))⟩,
    ⟨589, false, ((mkRat (423209) 1000000))⟩,
    ⟨459, true, ((mkRat (97599) 500000))⟩,
    ⟨489, true, ((mkRat (100523) 1000000))⟩,
    ⟨567, true, ((mkRat (128037) 1000000))⟩,
    ⟨456, true, ((mkRat (977) 5000))⟩,
    ⟨679, true, ((mkRat (3201) 25000))⟩,
    ⟨357, true, ((mkRat (62107) 250000))⟩,
    ⟨358, true, ((mkRat (394563) 1000000))⟩,
    ⟨38, false, ((mkRat (922299) 1000000))⟩,
    ⟨578, true, ((mkRat (70719) 500000))⟩,
    ⟨689, true, ((mkRat (366) 3125))⟩,
    ⟨389, true, ((mkRat (31199) 125000))⟩,
    ⟨356, true, ((mkRat (239771) 1000000))⟩,
    ⟨369, true, ((mkRat (3193) 31250))⟩,
    ⟨379, true, ((mkRat (15681) 62500))⟩,
    ⟨37, true, ((mkRat (77367) 250000))⟩,
    ⟨38, true, ((mkRat (436403) 1000000))⟩,
    ⟨347, true, ((mkRat (13653) 31250))⟩,
    ⟨348, true, ((mkRat (88623) 200000))⟩,
    ⟨359, true, ((mkRat (434947) 1000000))⟩,
    ⟨468, false, ((mkRat (427347) 1000000))⟩,
    ⟨589, false, ((mkRat (210013) 500000))⟩,
    ⟨467, true, ((mkRat (7851) 25000))⟩,
    ⟨468, true, ((mkRat (310643) 1000000))⟩,
    ⟨589, true, ((mkRat (3789) 12500))⟩,
    ⟨145, false, ((mkRat (72783) 200000))⟩,
    ⟨345, false, ((mkRat (409757) 500000))⟩,
    ⟨358, false, ((mkRat (102643) 125000))⟩,
    ⟨16, false, ((mkRat (637717) 1000000))⟩,
    ⟨146, false, ((mkRat (84427) 200000))⟩,
    ⟨356, false, ((mkRat (232273) 500000))⟩,
    ⟨456, false, ((mkRat (39013) 125000))⟩,
    ⟨379, true, ((mkRat (260469) 1000000))⟩,
    ⟨459, false, ((mkRat (39013) 125000))⟩,
    ⟨459, true, ((mkRat (3078) 15625))⟩,
    ⟨456, true, ((mkRat (98639) 500000))⟩,
    ⟨15, false, ((mkRat (451717) 1000000))⟩,
    ⟨347, true, ((mkRat (446469) 1000000))⟩,
    ⟨468, false, ((mkRat (425469) 1000000))⟩,
    ⟨589, false, ((mkRat (52279) 125000))⟩,
    ⟨234, true, ((mkRat (144617) 1000000))⟩,
    ⟨459, true, ((mkRat (39661) 200000))⟩,
    ⟨489, true, ((mkRat (50437) 500000))⟩,
    ⟨58, true, ((mkRat (97607) 1000000))⟩,
    ⟨567, true, ((mkRat (64579) 500000))⟩,
    ⟨456, true, ((mkRat (198417) 1000000))⟩,
    ⟨679, true, ((mkRat (132063) 1000000))⟩,
    ⟨357, true, ((mkRat (26621) 100000))⟩,
    ⟨358, true, ((mkRat (419003) 1000000))⟩,
    ⟨38, false, ((mkRat (915057) 1000000))⟩,
    ⟨78, true, ((mkRat (68601) 500000))⟩,
    ⟨578, true, ((mkRat (144613) 1000000))⟩,
    ⟨689, true, ((mkRat (120381) 1000000))⟩,
    ⟨135, true, ((mkRat (100037) 1000000))⟩,
    ⟨389, true, ((mkRat (32631) 125000))⟩,
    ⟨356, true, ((mkRat (49813) 200000))⟩,
    ⟨369, true, ((mkRat (13239) 125000))⟩,
    ⟨379, true, ((mkRat (262313) 1000000))⟩,
    ⟨158, false, ((mkRat (691547) 1000000))⟩,
    ⟨37, true, ((mkRat (160891) 500000))⟩,
    ⟨38, true, ((mkRat (455129) 1000000))⟩,
    ⟨347, true, ((mkRat (448313) 1000000))⟩,
    ⟨348, true, ((mkRat (227461) 500000))⟩,
    ⟨359, true, ((mkRat (447977) 1000000))⟩,
    ⟨467, true, ((mkRat (318063) 1000000))⟩,
    ⟨468, true, ((mkRat (62851) 200000))⟩,
    ⟨589, true, ((mkRat (306381) 1000000))⟩,
    ⟨145, false, ((mkRat (357699) 1000000))⟩,
    ⟨345, false, ((mkRat (817249) 1000000))⟩,
    ⟨358, false, ((mkRat (101909) 125000))⟩,
    ⟨458, false, ((mkRat (357299) 500000))⟩,
    ⟨49, true, ((mkRat (12413) 62500))⟩,
    ⟨16, false, ((mkRat (63043) 100000))⟩,
    ⟨146, false, ((mkRat (417883) 1000000))⟩,
    ⟨156, false, ((mkRat (171991) 500000))⟩,
    ⟨356, false, ((mkRat (457303) 1000000))⟩,
    ⟨456, false, ((mkRat (307343) 1000000))⟩,
    ⟨468, false, ((mkRat (423181) 1000000))⟩,
    ⟨79, true, ((mkRat (13241) 40000))⟩,
    ⟨379, true, ((mkRat (269789) 1000000))⟩,
    ⟨459, false, ((mkRat (307343) 1000000))⟩,
    ⟨589, false, ((mkRat (415419) 1000000))⟩,
    ⟨459, true, ((mkRat (199813) 1000000))⟩,
    ⟨456, true, ((mkRat (100049) 500000))⟩,
    ⟨15, false, ((mkRat (44443) 100000))⟩,
    ⟨47, true, ((mkRat (622633) 1000000))⟩,
    ⟨347, true, ((mkRat (455789) 1000000))⟩,
    ⟨468, false, ((mkRat (843) 2000))⟩,
    ⟨589, false, ((mkRat (413911) 1000000))⟩,
    ⟨234, true, ((mkRat (72833) 500000))⟩,
    ⟨459, true, ((mkRat (50253) 250000))⟩,
    ⟨489, true, ((mkRat (5059) 50000))⟩,
    ⟨35, true, ((mkRat (5899) 62500))⟩,
    ⟨58, true, ((mkRat (20881) 200000))⟩,
    ⟨567, true, ((mkRat (130813) 1000000))⟩,
    ⟨456, true, ((mkRat (25137) 125000))⟩,
    ⟨679, true, ((mkRat (67913) 500000))⟩,
    ⟨357, true, ((mkRat (275987) 1000000))⟩,
    ⟨358, true, ((mkRat (219937) 500000))⟩,
    ⟨38, false, ((mkRat (901951) 1000000))⟩,
    ⟨78, true, ((mkRat (27927) 200000))⟩,
    ⟨578, true, ((mkRat (5893) 40000))⟩,
    ⟨689, true, ((mkRat (4933) 40000))⟩,
    ⟨135, true, ((mkRat (20027) 200000))⟩,
    ⟨389, true, ((mkRat (270121) 1000000))⟩,
    ⟨356, true, ((mkRat (16023) 62500))⟩,
    ⟨369, true, ((mkRat (109223) 1000000))⟩,
    ⟨379, true, ((mkRat (271837) 1000000))⟩,
    ⟨158, false, ((mkRat (684749) 1000000))⟩,
    ⟨37, true, ((mkRat (165551) 500000))⟩,
    ⟨38, true, ((mkRat (58367) 125000))⟩,
    ⟨347, true, ((mkRat (457837) 1000000))⟩,
    ⟨348, true, ((mkRat (464301) 1000000))⟩,
    ⟨359, true, ((mkRat (458591) 1000000))⟩,
    ⟨467, true, ((mkRat (160913) 500000))⟩,
    ⟨468, true, ((mkRat (63501) 200000))⟩,
    ⟨579, true, ((mkRat (359639) 1000000))⟩,
    ⟨589, true, ((mkRat (12373) 40000))⟩,
    ⟨145, false, ((mkRat (353957) 1000000))⟩,
    ⟨345, false, ((mkRat (814753) 1000000))⟩,
    ⟨358, false, ((mkRat (201217) 250000))⟩,
    ⟨457, false, ((mkRat (410747) 500000))⟩,
    ⟨458, false, ((mkRat (712901) 1000000))⟩,
    ⟨489, true, ((mkRat (50661) 500000))⟩,
    ⟨16, false, ((mkRat (624623) 1000000))⟩,
    ⟨146, false, ((mkRat (207319) 500000))⟩,
    ⟨156, false, ((mkRat (33663) 100000))⟩,
    ⟨356, false, ((mkRat (224549) 500000))⟩,
    ⟨456, false, ((mkRat (75599) 250000))⟩,
    ⟨468, false, ((mkRat (83761) 200000))⟩,
    ⟨79, true, ((mkRat (67191) 200000))⟩,
    ⟨379, true, ((mkRat (69327) 250000))⟩,
    ⟨459, false, ((mkRat (151127) 500000))⟩,
    ⟨589, false, ((mkRat (410567) 1000000))⟩,
    ⟨459, true, ((mkRat (202761) 1000000))⟩,
    ⟨456, true, ((mkRat (20313) 100000))⟩,
    ⟨15, false, ((mkRat (438623) 1000000))⟩,
    ⟨347, true, ((mkRat (115827) 250000))⟩,
    ⟨348, true, ((mkRat (464443) 1000000))⟩,
    ⟨468, false, ((mkRat (416771) 1000000))⟩,
    ⟨589, false, ((mkRat (204409) 500000))⟩,
    ⟨234, true, ((mkRat (146513) 1000000))⟩,
    ⟨49, true, ((mkRat (199133) 1000000))⟩,
    ⟨459, true, ((mkRat (40849) 200000))⟩,
    ⟨489, true, ((mkRat (12711) 125000))⟩,
    ⟨35, true, ((mkRat (9849) 100000))⟩,
    ⟨58, true, ((mkRat (22297) 200000))⟩,
    ⟨567, true, ((mkRat (4141) 31250))⟩,
    ⟨456, true, ((mkRat (204337) 1000000))⟩,
    ⟨679, true, ((mkRat (8733) 62500))⟩,
    ⟨357, true, ((mkRat (35429) 125000))⟩,
    ⟨358, true, ((mkRat (227489) 500000))⟩,
    ⟨38, false, ((mkRat (883397) 1000000))⟩,
    ⟨78, true, ((mkRat (141169) 1000000))⟩,
    ⟨578, true, ((mkRat (18661) 125000))⟩,
    ⟨689, true, ((mkRat (126463) 1000000))⟩,
    ⟨135, true, ((mkRat (50107) 500000))⟩,
    ⟨389, true, ((mkRat (277877) 1000000))⟩,
    ⟨356, true, ((mkRat (262147) 1000000))⟩,
    ⟨369, true, ((mkRat (111837) 1000000))⟩,
    ⟨379, true, ((mkRat (55971) 200000))⟩,
    ⟨158, false, ((mkRat (677669) 1000000))⟩,
    ⟨37, true, ((mkRat (338621) 1000000))⟩,
    ⟨38, true, ((mkRat (476457) 1000000))⟩,
    ⟨47, true, ((mkRat (78511) 125000))⟩,
    ⟨347, true, ((mkRat (93171) 200000))⟩,
    ⟨348, true, ((mkRat (94513) 200000))⟩,
    ⟨359, true, ((mkRat (58373) 125000))⟩,
    ⟨467, true, ((mkRat (10179) 31250))⟩,
    ⟨468, true, ((mkRat (321151) 1000000))⟩,
    ⟨579, true, ((mkRat (9131) 25000))⟩,
    ⟨589, true, ((mkRat (312463) 1000000))⟩,
    ⟨145, false, ((mkRat (87771) 250000))⟩,
    ⟨345, false, ((mkRat (812313) 1000000))⟩,
    ⟨358, false, ((mkRat (791393) 1000000))⟩,
    ⟨457, false, ((mkRat (819463) 1000000))⟩,
    ⟨458, false, ((mkRat (355567) 500000))⟩,
    ⟨489, true, ((mkRat (5097) 50000))⟩,
    ⟨16, false, ((mkRat (154779) 250000))⟩,
    ⟨146, false, ((mkRat (205787) 500000))⟩,
    ⟨156, false, ((mkRat (164461) 500000))⟩,
    ⟨356, false, ((mkRat (439459) 1000000))⟩,
    ⟨456, false, ((mkRat (296983) 1000000))⟩,
    ⟨468, false, ((mkRat (413797) 1000000))⟩,
    ⟨79, true, ((mkRat (68389) 200000))⟩,
    ⟨379, true, ((mkRat (2273) 8000))⟩,
    ⟨459, false, ((mkRat (296731) 1000000))⟩,
    ⟨589, false, ((mkRat (404949) 1000000))⟩,
    ⟨459, true, ((mkRat (206313) 1000000))⟩,
    ⟨456, true, ((mkRat (51691) 250000))⟩,
    ⟨15, false, ((mkRat (108279) 250000))⟩,
    ⟨347, true, ((mkRat (3761) 8000))⟩,
    ⟨348, true, ((mkRat (472817) 1000000))⟩,
    ⟨468, false, ((mkRat (41137) 100000))⟩,
    ⟨589, false, ((mkRat (402881) 1000000))⟩,
    ⟨234, true, ((mkRat (1841) 12500))⟩,
    ⟨49, true, ((mkRat (199857) 1000000))⟩,
    ⟨459, true, ((mkRat (52033) 250000))⟩,
    ⟨489, true, ((mkRat (51191) 500000))⟩,
    ⟨35, true, ((mkRat (51227) 500000))⟩,
    ⟨58, true, ((mkRat (23593) 200000))⟩,
    ⟨567, true, ((mkRat (26833) 200000))⟩,
    ⟨456, true, ((mkRat (41649) 200000))⟩,
    ⟨679, true, ((mkRat (28803) 200000))⟩,
    ⟨357, true, ((mkRat (28951) 100000))⟩,
    ⟨358, true, ((mkRat (467817) 1000000))⟩,
    ⟨38, false, ((mkRat (430799) 500000))⟩,
    ⟨78, true, ((mkRat (71203) 500000))⟩,
    ⟨578, true, ((mkRat (37739) 250000))⟩,
    ⟨689, true, ((mkRat (65009) 500000))⟩,
    ⟨135, true, ((mkRat (20057) 200000))⟩,
    ⟨389, true, ((mkRat (285349) 1000000))⟩,
    ⟨356, true, ((mkRat (267699) 1000000))⟩,
    ⟨369, true, ((mkRat (28551) 250000))⟩,
    ⟨379, true, ((mkRat (4492) 15625))⟩,
    ⟨158, false, ((mkRat (671189) 1000000))⟩,
    ⟨37, true, ((mkRat (172719) 500000))⟩,
    ⟨38, true, ((mkRat (484831) 1000000))⟩,
    ⟨47, true, ((mkRat (317401) 500000))⟩,
    ⟨347, true, ((mkRat (29593) 62500))⟩,
    ⟨348, true, ((mkRat (480731) 1000000))⟩,
    ⟨359, true, ((mkRat (474903) 1000000))⟩,
    ⟨467, true, ((mkRat (66003) 200000))⟩,
    ⟨468, true, ((mkRat (1627) 5000))⟩,
    ⟨579, true, ((mkRat (18559) 50000))⟩,
    ⟨589, true, ((mkRat (158009) 500000))⟩,
    ⟨145, false, ((mkRat (2787) 8000))⟩,
    ⟨345, false, ((mkRat (25313) 31250))⟩,
    ⟨358, false, ((mkRat (98309) 125000))⟩,
    ⟨457, false, ((mkRat (204401) 250000))⟩,
    ⟨458, false, ((mkRat (709517) 1000000))⟩,
    ⟨489, true, ((mkRat (51307) 500000))⟩,
    ⟨16, false, ((mkRat (122667) 200000))⟩,
    ⟨146, false, ((mkRat (408363) 1000000))⟩,
    ⟨156, false, ((mkRat (64211) 200000))⟩,
    ⟨356, false, ((mkRat (86323) 200000))⟩,
    ⟨456, false, ((mkRat (291117) 1000000))⟩,
    ⟨468, false, ((mkRat (25517) 62500))⟩,
    ⟨567, true, ((mkRat (16909) 125000))⟩,
    ⟨79, true, ((mkRat (34881) 100000))⟩,
    ⟨379, true, ((mkRat (290889) 1000000))⟩,
    ⟨459, false, ((mkRat (58177) 200000))⟩,
    ⟨589, false, ((mkRat (398771) 1000000))⟩,
    ⟨459, true, ((mkRat (8417) 40000))⟩,
    ⟨456, true, ((mkRat (105463) 500000))⟩,
    ⟨347, true, ((mkRat (476889) 1000000))⟩,
    ⟨348, true, ((mkRat (480963) 1000000))⟩,
    ⟨468, false, ((mkRat (405591) 1000000))⟩,
    ⟨589, false, ((mkRat (198239) 500000))⟩,
    ⟨234, true, ((mkRat (74021) 500000))⟩,
    ⟨49, true, ((mkRat (100323) 500000))⟩,
    ⟨459, true, ((mkRat (106247) 500000))⟩,
    ⟨489, true, ((mkRat (10311) 100000))⟩,
    ⟨35, true, ((mkRat (106593) 1000000))⟩,
    ⟨57, true, ((mkRat (95787) 1000000))⟩,
    ⟨58, true, ((mkRat (15471) 125000))⟩,
    ⟨567, true, ((mkRat (67921) 500000))⟩,
    ⟨456, true, ((mkRat (26579) 125000))⟩,
    ⟨679, true, ((mkRat (74411) 500000))⟩,
    ⟨357, true, ((mkRat (148229) 500000))⟩,
    ⟨358, true, ((mkRat (239697) 500000))⟩,
    ⟨38, false, ((mkRat (170067) 200000))⟩,
    ⟨78, true, ((mkRat (71747) 500000))⟩,
    ⟨578, true, ((mkRat (7623) 50000))⟩,
    ⟨689, true, ((mkRat (134001) 1000000))⟩,
    ⟨135, true, ((mkRat (25089) 250000))⟩,
    ⟨389, true, ((mkRat (146437) 500000))⟩,
    ⟨356, true, ((mkRat (136651) 500000))⟩,
    ⟨37, false, ((mkRat (821869) 1000000))⟩,
    ⟨369, true, ((mkRat (3639) 31250))⟩,
    ⟨379, true, ((mkRat (147613) 500000))⟩,
    ⟨158, false, ((mkRat (332693) 500000))⟩,
    ⟨37, true, ((mkRat (176101) 500000))⟩,
    ⟨38, true, ((mkRat (492977) 1000000))⟩,
    ⟨47, true, ((mkRat (80307) 125000))⟩,
    ⟨347, true, ((mkRat (240613) 500000))⟩,
    ⟨348, true, ((mkRat (61123) 125000))⟩,
    ⟨359, true, ((mkRat (1931) 4000))⟩,
    ⟨468, true, ((mkRat (330111) 1000000))⟩,
    ⟨579, true, ((mkRat (5901) 15625))⟩,
    ⟨589, true, ((mkRat (320001) 1000000))⟩,
    ⟨148, true, ((mkRat (75253) 500000))⟩,
    ⟨145, false, ((mkRat (172771) 500000))⟩,
    ⟨345, false, ((mkRat (40393) 50000))⟩,
    ⟨358, false, ((mkRat (78393) 100000))⟩,
    ⟨457, false, ((mkRat (40797) 50000))⟩,
    ⟨458, false, ((mkRat (177017) 250000))⟩,
    ⟨49, true, ((mkRat (201227) 1000000))⟩,
    ⟨489, true, ((mkRat (103321) 1000000))⟩,
    ⟨156, false, ((mkRat (62633) 200000))⟩,
    ⟨356, false, ((mkRat (424039) 1000000))⟩,
    ⟨468, false, ((mkRat (100609) 250000))⟩,
    ⟨567, true, ((mkRat (27387) 200000))⟩,
    ⟨79, true, ((mkRat (357163) 1000000))⟩,
    ⟨379, true, ((mkRat (298141) 1000000))⟩,
    ⟨589, false, ((mkRat (392253) 1000000))⟩,
    ⟨459, true, ((mkRat (214969) 1000000))⟩,
    ⟨456, true, ((mkRat (215509) 1000000))⟩,
    ⟨47, true, ((mkRat (65139) 100000))⟩,
    ⟨347, true, ((mkRat (484141) 1000000))⟩,
    ⟨348, true, ((mkRat (97839) 200000))⟩,
    ⟨468, false, ((mkRat (399559) 1000000))⟩,
    ⟨234, true, ((mkRat (29923) 200000))⟩,
    ⟨49, true, ((mkRat (100737) 500000))⟩,
    ⟨147, true, ((mkRat (15973) 100000))⟩,
    ⟨459, true, ((mkRat (217261) 1000000))⟩,
    ⟨489, true, ((mkRat (12983) 125000))⟩,
    ⟨35, true, ((mkRat (27741) 250000))⟩,
    ⟨57, true, ((mkRat (25213) 250000))⟩,
    ⟨58, true, ((mkRat (32369) 250000))⟩,
    ⟨357, true, ((mkRat (304603) 1000000))⟩,
    ⟨358, true, ((mkRat (122713) 250000))⟩,
    ⟨578, true, ((mkRat (153949) 1000000))⟩,
    ⟨135, true, ((mkRat (50251) 500000))⟩,
    ⟨157, true, ((mkRat (28899) 200000))⟩,
    ⟨389, true, ((mkRat (300843) 1000000))⟩,
    ⟨379, true, ((mkRat (30349) 100000))⟩,
    ⟨13, true, ((mkRat (152233) 500000))⟩,
    ⟨17, true, ((mkRat (338347) 1000000))⟩,
    ⟨18, true, ((mkRat (105399) 250000))⟩,
    ⟨158, false, ((mkRat (329839) 500000))⟩,
    ⟨37, true, ((mkRat (179727) 500000))⟩,
    ⟨47, true, ((mkRat (651637) 1000000))⟩,
    ⟨347, true, ((mkRat (48949) 100000))⟩,
    ⟨348, true, ((mkRat (497707) 1000000))⟩,
    ⟨148, true, ((mkRat (155169) 1000000))⟩]
theorem bittt_node_rmmpmpStage0Records_eq : bittt_node_rmmpmpStage0Records = bittt_node_rmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmpStage0Area0_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area1_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area2_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area3_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area4_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area5_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area6_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area7_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area8_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area9_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area10_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area11_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area12_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area13_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area14_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area15_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area16_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area17_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area18_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area19_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area20_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area21_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area22_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area23_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area24_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area25_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area26_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area27_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area28_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area29_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area30_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area31_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area32_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area33_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area34_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area35_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area36_checked :
    bittt_node_rmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Area_checked :
    bittt_node_rmmpmpStage0.area.check .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12)] bittt_node_rmmpmpStage0Records_eq (by decide +kernel) bittt_node_rmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmpStage0Area0_checked, bittt_node_rmmpmpStage0Area1_checked, bittt_node_rmmpmpStage0Area2_checked, bittt_node_rmmpmpStage0Area3_checked, bittt_node_rmmpmpStage0Area4_checked, bittt_node_rmmpmpStage0Area5_checked, bittt_node_rmmpmpStage0Area6_checked, bittt_node_rmmpmpStage0Area7_checked, bittt_node_rmmpmpStage0Area8_checked, bittt_node_rmmpmpStage0Area9_checked, bittt_node_rmmpmpStage0Area10_checked, bittt_node_rmmpmpStage0Area11_checked, bittt_node_rmmpmpStage0Area12_checked, bittt_node_rmmpmpStage0Area13_checked, bittt_node_rmmpmpStage0Area14_checked, bittt_node_rmmpmpStage0Area15_checked, bittt_node_rmmpmpStage0Area16_checked, bittt_node_rmmpmpStage0Area17_checked, bittt_node_rmmpmpStage0Area18_checked, bittt_node_rmmpmpStage0Area19_checked, bittt_node_rmmpmpStage0Area20_checked, bittt_node_rmmpmpStage0Area21_checked, bittt_node_rmmpmpStage0Area22_checked, bittt_node_rmmpmpStage0Area23_checked, bittt_node_rmmpmpStage0Area24_checked, bittt_node_rmmpmpStage0Area25_checked, bittt_node_rmmpmpStage0Area26_checked, bittt_node_rmmpmpStage0Area27_checked, bittt_node_rmmpmpStage0Area28_checked, bittt_node_rmmpmpStage0Area29_checked, bittt_node_rmmpmpStage0Area30_checked, bittt_node_rmmpmpStage0Area31_checked, bittt_node_rmmpmpStage0Area32_checked, bittt_node_rmmpmpStage0Area33_checked, bittt_node_rmmpmpStage0Area34_checked, bittt_node_rmmpmpStage0Area35_checked, bittt_node_rmmpmpStage0Area36_checked]

theorem bittt_node_rmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Factors_checked : bittt_node_rmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmpStage0Factors0_checked, bittt_node_rmmpmpStage0Factors1_checked]

def bittt_node_rmmpmpStage0CutData1 : List Cut := (bittt_node_rmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmpStage0CutBox1 : Box := [((mkRat (338347) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172571) 250000), 1), ((mkRat (103891) 250000), (mkRat (11027) 12500)), ((mkRat (337833) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0CutData1 = some bittt_node_rmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpmpStage0CutData2 : List Cut := (bittt_node_rmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmpStage0CutBox2 : Box := [((mkRat (486887) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (17087) 62500)), ((mkRat (97967) 500000), (mkRat (379733) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (172571) 250000), 1), ((mkRat (103891) 250000), (mkRat (11027) 12500)), ((mkRat (337833) 500000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0CutBox1 bittt_node_rmmpmpStage0CutData2 = some bittt_node_rmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpmpStage0CutData3 : List Cut := (bittt_node_rmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmpStage0CutBox3 : Box := [((mkRat (486887) 1000000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (17087) 62500)), ((mkRat (97967) 500000), (mkRat (66683) 200000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10501) 12500), 1), ((mkRat (87721) 125000), (mkRat (11027) 12500)), ((mkRat (744673) 1000000), (mkRat (441077) 500000)), ((mkRat (21123) 25000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0CutBox2 bittt_node_rmmpmpStage0CutData3 = some bittt_node_rmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpmpStage0CutData4 : List Cut := (bittt_node_rmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmpStage0CutBox4 : Box := [((mkRat (486887) 1000000), (mkRat (818159) 1000000)), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (17087) 62500)), ((mkRat (97967) 500000), (mkRat (66683) 200000)), ((mkRat (113669) 1000000), (mkRat (772661) 1000000)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10501) 12500), 1), ((mkRat (87721) 125000), (mkRat (34579) 40000)), ((mkRat (744673) 1000000), (mkRat (441077) 500000)), ((mkRat (21123) 25000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0CutBox3 bittt_node_rmmpmpStage0CutData4 = some bittt_node_rmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpmpStage0CutData5 : List Cut := (bittt_node_rmmpmpStage0.coordinate.updates.drop 20).take 2
def bittt_node_rmmpmpStage0CutBox5 : Box := [((mkRat (486887) 1000000), (mkRat (818159) 1000000)), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (17087) 62500)), ((mkRat (97967) 500000), (mkRat (66683) 200000)), ((mkRat (113669) 1000000), (mkRat (605169) 1000000)), ((mkRat (93) 1000), (mkRat (3951) 6250)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10501) 12500), 1), ((mkRat (87721) 125000), (mkRat (34579) 40000)), ((mkRat (744673) 1000000), (mkRat (441077) 500000)), ((mkRat (21123) 25000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))]
theorem bittt_node_rmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0CutBox4 bittt_node_rmmpmpStage0CutData5 = some bittt_node_rmmpmpStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0.coordinate.updates = some bittt_node_rmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmpmpStage0CutData1 ++ (bittt_node_rmmpmpStage0CutData2 ++ (bittt_node_rmmpmpStage0CutData3 ++ (bittt_node_rmmpmpStage0CutData4 ++ (bittt_node_rmmpmpStage0CutData5))))
  have hUpdates : chunks = bittt_node_rmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmpStage0CutBox5 = bittt_node_rmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0Input updates = some bittt_node_rmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpmpStage0Cut4_checked (bittt_node_rmmpmpStage0Cut5_checked))))))

theorem bittt_node_rmmpmpStage0Coordinate_checked :
    bittt_node_rmmpmpStage0.coordinate.check .bittt bittt_node_rmmpmpStage0Input bittt_node_rmmpmpStage0Facts6 bittt_node_rmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmpStage0Factors_checked bittt_node_rmmpmpStage0Cuts_checked

theorem bittt_node_rmmpmpStage0_checked : bittt_node_rmmpmpStage0.check .bittt bittt_node_rmmpmpStage0Input (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmpStage0Signs_checked bittt_node_rmmpmpStage0Area_checked (bittt_node_rmmpmpStage0Records_eq ▸ bittt_node_rmmpmpStage0Coordinate_checked)

theorem bittt_node_rmmpmpEnd_checked : bittt_node_rmmpmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmpmpStage0_checked
  decide +kernel

def bittt_node_rmmpmp : Branch :=
  .coordinateEnd bittt_node_rmmpmpEnd

theorem bittt_node_rmmpmp_checked : bittt_node_rmmpmp.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true := by
  change bittt_node_rmmpmpEnd.check .bittt [((mkRat (279) 1000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (407) 500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (14511) 50000), (mkRat (905297) 1000000)), ((mkRat (145119) 500000), (mkRat (181063) 200000))] (Bracket.fact (9, 5, 6) true :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))) = true
  rw [bittt_node_rmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
