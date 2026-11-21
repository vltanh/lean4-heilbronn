module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1910725329) 45350000000)),
    .box (0, 4, 9) false ((mkRat (1742809847) 226750000000)),
    .box (2, 5, 7) false ((mkRat (8475698781) 125000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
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
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (166397) 500000))),
    (.floor (0, 2, 9) true, ((mkRat (52145658257) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (739824113) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (124750766973) 200000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (90828040103) 113375000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (66328916068639) 113375000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [49, 31, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (348077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [52, 43, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [55, 45, 20], ⟨areaIndex (0, 4, 6), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 17, 55], ⟨areaIndex (0, 1, 5), true, ((mkRat (53041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 13, 5, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (259147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 9, 10, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 20, 9, 11, 55], ⟨areaIndex (0, 3, 6), true, ((mkRat (121787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [24, 64, 30, 0, 61], ⟨areaIndex (1, 3, 5), true, ((mkRat (106883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [38, 0, 68, 67, 51], ⟨areaIndex (1, 3, 6), true, ((mkRat (52417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 8, 43, 7, 60], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 29, 70, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [43, 3, 72, 21, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (3881) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 21, 43, 14, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (76589) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 69, 10, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (9027) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [71, 17, 25, 70, 75, 14, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (174387) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [75, 20, 38, 3, 30, 70, 56], ⟨areaIndex (1, 3, 6), true, ((mkRat (154687) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [76, 20, 44, 70, 38, 14, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (159153) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 64, 14, 75, 70, 25, 50], ⟨areaIndex (1, 5, 9), true, ((mkRat (16217) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [37, 2, 14, 77, 70, 26, 50], ⟨areaIndex (1, 6, 9), true, ((mkRat (153137) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [75, 13, 66, 28, 64, 36, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (12041) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [71, 15, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [36, 15, 13, 38, 8, 82, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (2423) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [37, 15, 14, 38, 70, 82, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (23391) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [30, 64, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (146041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [80, 49, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (636017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 7, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 67, 15], ⟨areaIndex (0, 3, 5), true, ((mkRat (307787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [82, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (71071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [81, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (35291) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [15, 20, 84], ⟨areaIndex (0, 5, 9), true, ((mkRat (69891) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (169589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 75, 88, 64, 90, 28, 92], ⟨areaIndex (4, 5, 8), true, ((mkRat (7323) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 77, 67, 85, 14, 29, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (92983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [86, 30, 15, 64, 7, 71, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (47097) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [86, 30, 15, 64, 14, 29, 94], ⟨areaIndex (4, 5, 9), true, ((mkRat (39277) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [49, 80, 20, 85, 0, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (139073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [49, 80, 20, 85, 1, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (1513) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 95, 10, 88, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (331433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 95, 10, 88, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (121807) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [50, 95, 10, 88, 70, 55], ⟨areaIndex (0, 5, 9), false, ((mkRat (55169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [99, 38, 15, 97, 3, 72, 79], ⟨areaIndex (1, 6, 9), true, ((mkRat (37573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [99, 38, 15, 97, 14, 37, 96], ⟨areaIndex (4, 6, 9), true, ((mkRat (19901) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 21, 70, 1, 71, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (51247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [98, 82, 15, 10, 8, 92, 39], ⟨areaIndex (3, 5, 8), true, ((mkRat (355643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [98, 82, 15, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (6889) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [55, 96, 91, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (106143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [55, 96, 91, 10, 5, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (120439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [55, 103, 20, 89, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (157711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [101, 84, 20, 15, 4, 32, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (62177) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 73, 72, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (875057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 74, 43, 37, 4, 5, 65], ⟨areaIndex (0, 2, 9), true, ((mkRat (9109) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [60, 74, 43, 37, 50, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 74, 43, 37, 99, 10, 100], ⟨areaIndex (0, 5, 9), false, ((mkRat (108367) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 74, 43, 37, 38, 82, 83], ⟨areaIndex (5, 6, 9), true, ((mkRat (1521) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 108, 107], ⟨areaIndex (0, 1, 2), true, ((mkRat (159791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [111, 102, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (37137) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 109, 15], ⟨areaIndex (0, 3, 5), true, ((mkRat (343711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [93, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (16623) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [113, 103, 20], ⟨areaIndex (0, 4, 6), false, ((mkRat (109811) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [15, 20, 115], ⟨areaIndex (0, 5, 9), true, ((mkRat (17709) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [110, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (155177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 121, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (27017) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 119, 5, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (132081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [5, 121, 112, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (128229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [7, 20, 70, 89, 113], ⟨areaIndex (0, 3, 6), true, ((mkRat (159951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [92, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (66269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 104, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (25249) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [74, 3, 104, 21, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (160393) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 77, 10, 120], ⟨areaIndex (1, 3, 5), true, ((mkRat (36781) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 115, 1, 102, 10, 120], ⟨areaIndex (1, 5, 9), true, ((mkRat (8293) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [130, 20, 38, 3, 30, 70, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (184849) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [95, 20, 82, 70, 38, 14, 114], ⟨areaIndex (3, 4, 6), true, ((mkRat (195643) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [118, 23, 38, 116, 126, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (95567) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 125, 7, 22, 1, 122, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (123797) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 106, 21, 38, 20, 105, 99], ⟨areaIndex (6, 8, 9), true, ((mkRat (13063) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [127, 134, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (49627) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [92, 134, 119, 38, 8, 137, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (16671) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [30, 123, 134], ⟨areaIndex (0, 1, 6), true, ((mkRat (59327) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [135, 125, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (172513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 126, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (174259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [137, 10, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (287821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [134, 20, 115], ⟨areaIndex (0, 5, 9), true, ((mkRat (285911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 136], ⟨areaIndex (0, 8, 9), true, ((mkRat (36313) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 128, 129], ⟨areaIndex (1, 3, 8), true, ((mkRat (354389) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (36313) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 130, 141, 123, 119, 28, 92], ⟨areaIndex (4, 5, 8), true, ((mkRat (163641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 132, 126, 139, 14, 104, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (51403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [117, 30, 134, 123, 7, 127, 133], ⟨areaIndex (3, 4, 5), true, ((mkRat (254439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [117, 30, 134, 123, 14, 104, 148], ⟨areaIndex (4, 5, 9), true, ((mkRat (53457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 149, 10, 141, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (80489) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 149, 10, 141, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (94287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [50, 149, 10, 141, 70, 113], ⟨areaIndex (0, 5, 9), false, ((mkRat (527623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [151, 38, 134, 126, 3, 128, 131], ⟨areaIndex (1, 6, 9), true, ((mkRat (40551) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [151, 38, 134, 126, 14, 37, 150], ⟨areaIndex (4, 6, 9), true, ((mkRat (26227) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 144, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (14481) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 144, 70, 1, 127, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (10493) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [120, 137, 134, 10, 8, 92, 146], ⟨areaIndex (3, 5, 8), true, ((mkRat (371917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [120, 137, 134, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 150, 143, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (1693) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 150, 143, 10, 140, 112], ⟨areaIndex (0, 2, 5), true, ((mkRat (133403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [113, 150, 143, 10, 50, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (534451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 155, 20, 142, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (40197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 155, 20, 142, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (538249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [153, 115, 20, 134, 4, 122, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (131311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 129, 128, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (437273) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [59, 38, 34, 165, 4, 151], ⟨areaIndex (0, 3, 6), false, ((mkRat (106103) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 74, 43, 37, 4, 140, 124], ⟨areaIndex (0, 2, 9), true, ((mkRat (29597) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 74, 43, 37, 151, 10, 152], ⟨areaIndex (0, 5, 9), false, ((mkRat (262877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 74, 43, 37, 38, 137, 138], ⟨areaIndex (5, 6, 9), true, ((mkRat (99057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 161, 160], ⟨areaIndex (0, 1, 2), true, ((mkRat (66951) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [30, 160, 134], ⟨areaIndex (0, 1, 6), true, ((mkRat (296919) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [166, 154, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (578791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [135, 161, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (1751) 5000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 163, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (69871) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [147, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (349641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [134, 20, 170], ⟨areaIndex (0, 5, 9), true, ((mkRat (35953) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [165, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (317311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 177, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (54271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 176, 174, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (277959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [178, 10, 135, 175, 162], ⟨areaIndex (0, 2, 5), true, ((mkRat (136137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 157, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (101573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 144, 43, 14, 156], ⟨areaIndex (4, 8, 9), true, ((mkRat (158067) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 132, 10, 164], ⟨areaIndex (1, 3, 5), true, ((mkRat (192809) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 170, 1, 154, 10, 164], ⟨areaIndex (1, 5, 9), true, ((mkRat (86029) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [145, 20, 43, 172, 182, 19, 167], ⟨areaIndex (1, 8, 9), true, ((mkRat (10311) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [184, 20, 38, 3, 30, 70, 169], ⟨areaIndex (1, 3, 6), true, ((mkRat (96039) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [149, 20, 137, 70, 38, 14, 169], ⟨areaIndex (3, 4, 6), true, ((mkRat (205347) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [175, 23, 38, 171, 163, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (613) 6250))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [127, 181, 7, 22, 1, 178, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (31373) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 159, 144, 38, 20, 158, 151], ⟨areaIndex (6, 8, 9), true, ((mkRat (55937) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [127, 189, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (99587) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [92, 189, 176, 38, 8, 192, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (136073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [30, 179, 189], ⟨areaIndex (0, 1, 6), true, ((mkRat (149811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [190, 181, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (354629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 163, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (87967) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [192, 10, 189], ⟨areaIndex (0, 4, 6), true, ((mkRat (290667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [189, 20, 170], ⟨areaIndex (0, 5, 9), true, ((mkRat (290137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 191], ⟨areaIndex (0, 8, 9), true, ((mkRat (148937) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 182, 186], ⟨areaIndex (1, 3, 8), true, ((mkRat (359549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (344067) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 191], ⟨areaIndex (3, 6, 8), true, ((mkRat (148937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 184, 196, 179, 176, 28, 201], ⟨areaIndex (4, 5, 8), true, ((mkRat (84867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 187, 163, 194, 14, 157, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (210357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [173, 30, 189, 179, 7, 127, 188], ⟨areaIndex (3, 4, 5), true, ((mkRat (129777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [173, 30, 189, 179, 14, 157, 204], ⟨areaIndex (4, 5, 9), true, ((mkRat (27419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 205, 10, 196, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (638797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 205, 10, 196, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (467173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [50, 205, 10, 196, 70, 113], ⟨areaIndex (0, 5, 9), false, ((mkRat (523283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [207, 38, 189, 163, 3, 182, 185], ⟨areaIndex (1, 6, 9), true, ((mkRat (205563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [207, 38, 189, 163, 14, 37, 206], ⟨areaIndex (4, 6, 9), true, ((mkRat (2123) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 199, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (57187) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 199, 70, 1, 127, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (105233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [164, 192, 189, 10, 8, 201, 202], ⟨areaIndex (3, 5, 8), true, ((mkRat (189791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [164, 192, 189, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 206, 198, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (5441) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 206, 198, 10, 195, 168], ⟨areaIndex (0, 2, 5), true, ((mkRat (138697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 211, 20, 197, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (80731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 211, 20, 197, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (107153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [209, 170, 20, 189, 4, 178, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (26573) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 186, 182, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (174893) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [59, 38, 34, 220, 4, 207], ⟨areaIndex (0, 3, 6), false, ((mkRat (420923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 183, 43, 37, 4, 195, 180], ⟨areaIndex (0, 2, 9), true, ((mkRat (6041) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 183, 43, 37, 207, 10, 208], ⟨areaIndex (0, 5, 9), false, ((mkRat (104283) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 183, 43, 37, 38, 192, 193], ⟨areaIndex (5, 6, 9), true, ((mkRat (24863) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 217, 216], ⟨areaIndex (0, 1, 2), true, ((mkRat (340517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [30, 216, 189], ⟨areaIndex (0, 1, 6), true, ((mkRat (2999) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [221, 210, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (287951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [190, 217, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (357189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 218, 189], ⟨areaIndex (0, 3, 5), true, ((mkRat (176271) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [203, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (177867) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [189, 20, 225], ⟨areaIndex (0, 5, 9), true, ((mkRat (72633) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [220, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (63773) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 232, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (108863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 231, 229, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (283423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [229, 232, 223, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (35021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [201, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (133089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 213, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (25411) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 199, 43, 14, 212], ⟨areaIndex (4, 8, 9), true, ((mkRat (80651) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 187, 10, 219], ⟨areaIndex (1, 3, 5), true, ((mkRat (194957) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 225, 1, 210, 10, 219], ⟨areaIndex (1, 5, 9), true, ((mkRat (43353) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [200, 20, 43, 227, 238, 19, 222], ⟨areaIndex (1, 8, 9), true, ((mkRat (84079) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [240, 20, 38, 3, 30, 70, 224], ⟨areaIndex (1, 3, 6), true, ((mkRat (194059) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [205, 20, 192, 70, 38, 14, 224], ⟨areaIndex (3, 4, 6), true, ((mkRat (6503) 31250))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [230, 23, 38, 226, 218, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (49599) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [237, 236, 7, 22, 1, 233, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (126237) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 215, 199, 38, 20, 214, 207], ⟨areaIndex (6, 8, 9), true, ((mkRat (7189) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [237, 245, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (9979) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [201, 245, 231, 38, 8, 248, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (68829) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [246, 236, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (359321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 218, 245], ⟨areaIndex (0, 3, 5), true, ((mkRat (17683) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [248, 10, 245], ⟨areaIndex (0, 4, 6), true, ((mkRat (72997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [245, 20, 225], ⟨areaIndex (0, 5, 9), true, ((mkRat (5833) 20000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 247], ⟨areaIndex (0, 8, 9), true, ((mkRat (9407) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 239], ⟨areaIndex (3, 4, 8), true, ((mkRat (173651) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 247], ⟨areaIndex (3, 6, 8), true, ((mkRat (9407) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 240, 251, 234, 231, 28, 255], ⟨areaIndex (4, 5, 8), true, ((mkRat (34381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [228, 30, 245, 234, 7, 237, 244], ⟨areaIndex (3, 4, 5), true, ((mkRat (261109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [228, 30, 245, 234, 14, 213, 211], ⟨areaIndex (4, 5, 9), true, ((mkRat (220549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 258, 10, 251, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (318621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 258, 10, 251, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (465877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [260, 38, 245, 218, 3, 238, 241], ⟨areaIndex (1, 6, 9), true, ((mkRat (206277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [260, 38, 245, 218, 14, 37, 259], ⟨areaIndex (4, 6, 9), true, ((mkRat (53257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 254, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (7109) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 254, 70, 1, 237, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (52767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [219, 248, 245, 10, 8, 255, 256], ⟨areaIndex (3, 5, 8), true, ((mkRat (382787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [219, 248, 245, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (56377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 259, 253, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (108987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 259, 253, 10, 250, 223], ⟨areaIndex (0, 2, 5), true, ((mkRat (70649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 263, 20, 252, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (80887) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 263, 20, 252, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (535037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [224, 225, 20, 245, 4, 233, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (26657) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 242, 238, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (174891) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 239, 43, 37, 4, 250, 235], ⟨areaIndex (0, 2, 9), true, ((mkRat (30469) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 239, 43, 37, 260, 10, 261], ⟨areaIndex (0, 5, 9), false, ((mkRat (104019) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 239, 43, 37, 38, 248, 249], ⟨areaIndex (5, 6, 9), true, ((mkRat (24921) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 269, 268], ⟨areaIndex (0, 1, 2), true, ((mkRat (68657) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [273, 262, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (287589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [246, 269, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (72107) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 270, 245], ⟨areaIndex (0, 3, 5), true, ((mkRat (88493) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [257, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (71581) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [245, 20, 276], ⟨areaIndex (0, 5, 9), true, ((mkRat (145941) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [272, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (63857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 282, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (109013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 281, 279, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (285969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [279, 282, 274, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (35491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [255, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (133453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 265, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (25429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [239, 3, 265, 254, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (42717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 254, 43, 14, 264], ⟨areaIndex (4, 8, 9), true, ((mkRat (162711) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 243, 10, 271], ⟨areaIndex (1, 3, 5), true, ((mkRat (195567) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 276, 1, 262, 10, 271], ⟨areaIndex (1, 5, 9), true, ((mkRat (43453) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [291, 20, 38, 3, 30, 70, 275], ⟨areaIndex (1, 3, 6), true, ((mkRat (194661) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [258, 20, 248, 70, 38, 14, 275], ⟨areaIndex (3, 4, 6), true, ((mkRat (10449) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [280, 23, 38, 277, 270, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (99721) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [287, 286, 7, 22, 1, 283, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (63289) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 267, 254, 38, 20, 266, 260], ⟨areaIndex (6, 8, 9), true, ((mkRat (116251) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [287, 295, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (12487) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [255, 295, 281, 38, 8, 298, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (138443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [296, 286, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (180771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 270, 295], ⟨areaIndex (0, 3, 5), true, ((mkRat (70899) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [298, 10, 295], ⟨areaIndex (0, 4, 6), true, ((mkRat (292617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [295, 20, 276], ⟨areaIndex (0, 5, 9), true, ((mkRat (58481) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 297], ⟨areaIndex (0, 8, 9), true, ((mkRat (302251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (348711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 297], ⟨areaIndex (3, 6, 8), true, ((mkRat (302251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 291, 301, 284, 281, 28, 305], ⟨areaIndex (4, 5, 8), true, ((mkRat (86341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [278, 30, 295, 284, 7, 287, 294], ⟨areaIndex (3, 4, 5), true, ((mkRat (130847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [278, 30, 295, 284, 14, 265, 263], ⟨areaIndex (4, 5, 9), true, ((mkRat (44211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 308, 10, 301, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (636657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 308, 10, 301, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (46539) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [310, 38, 295, 270, 3, 288, 292], ⟨areaIndex (1, 6, 9), true, ((mkRat (206553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [310, 38, 295, 270, 14, 37, 309], ⟨areaIndex (4, 6, 9), true, ((mkRat (21333) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 304, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (567493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 304, 70, 1, 287, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (1057) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [271, 298, 295, 10, 8, 305, 306], ⟨areaIndex (3, 5, 8), true, ((mkRat (384053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [271, 298, 295, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (56401) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 309, 303, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (10907) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 309, 303, 10, 300, 274], ⟨areaIndex (0, 2, 5), true, ((mkRat (142539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 313, 20, 302, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (161923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 313, 20, 302, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (106947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [275, 276, 20, 295, 4, 283, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (66731) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 289, 288, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (218611) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 290, 43, 37, 4, 300, 285], ⟨areaIndex (0, 2, 9), true, ((mkRat (38241) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 290, 43, 37, 310, 10, 311], ⟨areaIndex (0, 5, 9), false, ((mkRat (519599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 290, 43, 37, 38, 298, 299], ⟨areaIndex (5, 6, 9), true, ((mkRat (499) 5000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 319, 318], ⟨areaIndex (0, 1, 2), true, ((mkRat (344609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [323, 312, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (574891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [296, 319, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (362117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 320, 295], ⟨areaIndex (0, 3, 5), true, ((mkRat (88661) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [307, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (179341) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [295, 20, 326], ⟨areaIndex (0, 5, 9), true, ((mkRat (292521) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [322, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (159731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 332, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (109083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 331, 329, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (5743) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [329, 332, 324, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (142857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [305, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (33403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 315, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (20351) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [290, 3, 315, 304, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (34449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 304, 43, 14, 314], ⟨areaIndex (4, 8, 9), true, ((mkRat (2551) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 293, 10, 321], ⟨areaIndex (1, 3, 5), true, ((mkRat (97891) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 326, 1, 312, 10, 321], ⟨areaIndex (1, 5, 9), true, ((mkRat (173979) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [341, 20, 38, 3, 30, 70, 325], ⟨areaIndex (1, 3, 6), true, ((mkRat (38977) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [308, 20, 298, 70, 38, 14, 325], ⟨areaIndex (3, 4, 6), true, ((mkRat (52331) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [330, 23, 38, 327, 320, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (9997) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [337, 336, 7, 22, 1, 333, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (7921) 62500))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 317, 304, 38, 20, 316, 310], ⟨areaIndex (6, 8, 9), true, ((mkRat (116729) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [337, 345, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (19989) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [305, 345, 331, 38, 8, 348, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (6939) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [346, 336, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (362593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 320, 345], ⟨areaIndex (0, 3, 5), true, ((mkRat (354893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [348, 10, 345], ⟨areaIndex (0, 4, 6), true, ((mkRat (58583) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [345, 20, 326], ⟨areaIndex (0, 5, 9), true, ((mkRat (29277) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 347], ⟨areaIndex (0, 8, 9), true, ((mkRat (302729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 340], ⟨areaIndex (3, 4, 8), true, ((mkRat (21829) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 347], ⟨areaIndex (3, 6, 8), true, ((mkRat (302729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 341, 351, 334, 331, 28, 355], ⟨areaIndex (4, 5, 8), true, ((mkRat (172969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [328, 30, 345, 334, 7, 337, 344], ⟨areaIndex (3, 4, 5), true, ((mkRat (52387) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [328, 30, 345, 334, 14, 315, 313], ⟨areaIndex (4, 5, 9), true, ((mkRat (221291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 358, 10, 351, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (9944) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 358, 10, 351, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (465189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [360, 38, 345, 320, 3, 338, 342], ⟨areaIndex (1, 6, 9), true, ((mkRat (51669) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [360, 38, 345, 320, 14, 37, 359], ⟨areaIndex (4, 6, 9), true, ((mkRat (42693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 354, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (113403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 354, 70, 1, 337, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (10577) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [321, 348, 345, 10, 8, 355, 356], ⟨areaIndex (3, 5, 8), true, ((mkRat (384559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [321, 348, 345, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 359, 353, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (109111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 359, 353, 10, 350, 324], ⟨areaIndex (0, 2, 5), true, ((mkRat (14313) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 363, 20, 352, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (80997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 363, 20, 352, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (2673) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [325, 326, 20, 345, 4, 333, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (133533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 339, 338, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (874439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 340, 43, 37, 4, 350, 335], ⟨areaIndex (0, 2, 9), true, ((mkRat (76627) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 340, 43, 37, 360, 10, 361], ⟨areaIndex (0, 5, 9), false, ((mkRat (103879) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 340, 43, 37, 38, 348, 349], ⟨areaIndex (5, 6, 9), true, ((mkRat (1997) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 369, 368], ⟨areaIndex (0, 1, 2), true, ((mkRat (345241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [373, 362, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (574763) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [346, 369, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (181433) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 370, 345], ⟨areaIndex (0, 3, 5), true, ((mkRat (88741) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [357, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (358969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [345, 20, 376], ⟨areaIndex (0, 5, 9), true, ((mkRat (14641) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [372, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (319533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 382, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (27279) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 381, 379, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (287701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [379, 382, 374, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (143279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [355, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (66837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 365, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (101771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [340, 3, 365, 354, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (86393) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 354, 43, 14, 364], ⟨areaIndex (4, 8, 9), true, ((mkRat (4087) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 343, 10, 371], ⟨areaIndex (1, 3, 5), true, ((mkRat (19587) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 376, 1, 362, 10, 371], ⟨areaIndex (1, 5, 9), true, ((mkRat (174053) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [391, 20, 38, 3, 30, 70, 375], ⟨areaIndex (1, 3, 6), true, ((mkRat (97489) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [358, 20, 348, 70, 38, 14, 375], ⟨areaIndex (3, 4, 6), true, ((mkRat (209469) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [380, 23, 38, 377, 370, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (100089) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [387, 386, 7, 22, 1, 383, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (15851) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 367, 354, 38, 20, 366, 360], ⟨areaIndex (6, 8, 9), true, ((mkRat (2923) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [387, 395, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (99967) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [355, 395, 381, 38, 8, 398, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (3473) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [396, 386, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363087) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 370, 395], ⟨areaIndex (0, 3, 5), true, ((mkRat (355083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [398, 10, 395], ⟨areaIndex (0, 4, 6), true, ((mkRat (4579) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [395, 20, 376], ⟨areaIndex (0, 5, 9), true, ((mkRat (292939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 397], ⟨areaIndex (0, 8, 9), true, ((mkRat (7573) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 390], ⟨areaIndex (3, 4, 8), true, ((mkRat (8737) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 397], ⟨areaIndex (3, 6, 8), true, ((mkRat (7573) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 391, 401, 384, 381, 28, 405], ⟨areaIndex (4, 5, 8), true, ((mkRat (173081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [378, 30, 395, 384, 7, 387, 394], ⟨areaIndex (3, 4, 5), true, ((mkRat (65509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [378, 30, 395, 384, 14, 365, 363], ⟨areaIndex (4, 5, 9), true, ((mkRat (110697) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 408, 10, 401, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (127263) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 408, 10, 401, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (93021) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [410, 38, 395, 370, 3, 388, 392], ⟨areaIndex (1, 6, 9), true, ((mkRat (206729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [410, 38, 395, 370, 14, 37, 409], ⟨areaIndex (4, 6, 9), true, ((mkRat (8541) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 404, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (70853) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 404, 70, 1, 387, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (105797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [371, 398, 395, 10, 8, 405, 406], ⟨areaIndex (3, 5, 8), true, ((mkRat (192383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [371, 398, 395, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (1763) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 409, 403, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (109129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 409, 403, 10, 400, 374], ⟨areaIndex (0, 2, 5), true, ((mkRat (143407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 413, 20, 402, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (162027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 413, 20, 402, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (26727) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [375, 376, 20, 395, 4, 383, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (133561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 389, 388, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (874437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 390, 43, 37, 4, 400, 385], ⟨areaIndex (0, 2, 9), true, ((mkRat (15339) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 390, 43, 37, 410, 10, 411], ⟨areaIndex (0, 5, 9), false, ((mkRat (519309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 390, 43, 37, 38, 398, 399], ⟨areaIndex (5, 6, 9), true, ((mkRat (99871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 419, 418], ⟨areaIndex (0, 1, 2), true, ((mkRat (5399) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [423, 412, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (143677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [396, 419, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (72643) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 420, 395], ⟨areaIndex (0, 3, 5), true, ((mkRat (88779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [407, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (359081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [395, 20, 426], ⟨areaIndex (0, 5, 9), true, ((mkRat (1831) 6250))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [422, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (319561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 432, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (27283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 431, 429, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (71989) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [429, 432, 424, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (35869) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [405, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (66849) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 415, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (50889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [390, 3, 415, 404, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (86499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 404, 43, 14, 414], ⟨areaIndex (4, 8, 9), true, ((mkRat (81783) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 393, 10, 421], ⟨areaIndex (1, 3, 5), true, ((mkRat (195909) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 426, 1, 412, 10, 421], ⟨areaIndex (1, 5, 9), true, ((mkRat (34817) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [441, 20, 38, 3, 30, 70, 425], ⟨areaIndex (1, 3, 6), true, ((mkRat (195017) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [408, 20, 398, 70, 38, 14, 425], ⟨areaIndex (3, 4, 6), true, ((mkRat (20953) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [430, 23, 38, 427, 420, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (20029) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [437, 436, 7, 22, 1, 433, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (3171) 25000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 417, 404, 38, 20, 416, 410], ⟨areaIndex (6, 8, 9), true, ((mkRat (58499) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [437, 445, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (99977) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [405, 445, 431, 38, 8, 448, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (138979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [446, 436, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (90829) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 420, 445], ⟨areaIndex (0, 3, 5), true, ((mkRat (88793) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [448, 10, 445], ⟨areaIndex (0, 4, 6), true, ((mkRat (146561) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [445, 20, 426], ⟨areaIndex (0, 5, 9), true, ((mkRat (36627) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 447], ⟨areaIndex (0, 8, 9), true, ((mkRat (151499) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 440], ⟨areaIndex (3, 4, 8), true, ((mkRat (174783) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 447], ⟨areaIndex (3, 6, 8), true, ((mkRat (151499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 441, 451, 434, 431, 28, 455], ⟨areaIndex (4, 5, 8), true, ((mkRat (173127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [428, 30, 445, 434, 7, 437, 444], ⟨areaIndex (3, 4, 5), true, ((mkRat (131039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [428, 30, 445, 434, 14, 415, 413], ⟨areaIndex (4, 5, 9), true, ((mkRat (221437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 458, 10, 451, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (636273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 458, 10, 451, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (46507) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [460, 38, 445, 420, 3, 438, 442], ⟨areaIndex (1, 6, 9), true, ((mkRat (6461) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [460, 38, 445, 420, 14, 37, 459], ⟨areaIndex (4, 6, 9), true, ((mkRat (4271) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 454, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (283373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 454, 70, 1, 437, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (6613) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [421, 448, 445, 10, 8, 455, 456], ⟨areaIndex (3, 5, 8), true, ((mkRat (96213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [421, 448, 445, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 459, 453, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (54569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 459, 453, 10, 450, 424], ⟨areaIndex (0, 2, 5), true, ((mkRat (28707) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 463, 20, 452, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (162043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 463, 20, 452, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (106903) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [425, 426, 20, 445, 4, 433, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (133573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 439, 438, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (218609) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 440, 43, 37, 4, 450, 435], ⟨areaIndex (0, 2, 9), true, ((mkRat (153453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 440, 43, 37, 460, 10, 461], ⟨areaIndex (0, 5, 9), false, ((mkRat (519273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 440, 43, 37, 38, 448, 449], ⟨areaIndex (5, 6, 9), true, ((mkRat (2497) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 469, 468], ⟨areaIndex (0, 1, 2), true, ((mkRat (345673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [473, 462, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (143671) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [446, 469, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (2907) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 470, 445], ⟨areaIndex (0, 3, 5), true, ((mkRat (88797) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [457, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (359127) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [445, 20, 476], ⟨areaIndex (0, 5, 9), true, ((mkRat (11721) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [472, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (319573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [10, 3, 1, 482, 113], ⟨areaIndex (0, 1, 5), true, ((mkRat (109139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 481, 479, 8, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (36009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [479, 482, 474, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (71783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [455, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (33427) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 3, 465, 70, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (5089) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [440, 3, 465, 454, 113], ⟨areaIndex (1, 8, 9), true, ((mkRat (173083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 454, 43, 14, 464], ⟨areaIndex (4, 8, 9), true, ((mkRat (81801) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 443, 10, 471], ⟨areaIndex (1, 3, 5), true, ((mkRat (7837) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [30, 14, 476, 1, 462, 10, 471], ⟨areaIndex (1, 5, 9), true, ((mkRat (174099) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [491, 20, 38, 3, 30, 70, 475], ⟨areaIndex (1, 3, 6), true, ((mkRat (195033) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [458, 20, 448, 70, 38, 14, 475], ⟨areaIndex (3, 4, 6), true, ((mkRat (52389) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [480, 23, 38, 477, 470, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (100171) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [487, 486, 7, 22, 1, 483, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (25371) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 467, 454, 38, 20, 466, 460], ⟨areaIndex (6, 8, 9), true, ((mkRat (117031) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [487, 495, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (99981) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [455, 495, 481, 38, 8, 498, 50], ⟨areaIndex (5, 6, 8), true, ((mkRat (34751) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [496, 486, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 470, 495], ⟨areaIndex (0, 3, 5), true, ((mkRat (177607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [498, 10, 495], ⟨areaIndex (0, 4, 6), true, ((mkRat (9161) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [495, 20, 476], ⟨areaIndex (0, 5, 9), true, ((mkRat (293051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [19, 20, 497], ⟨areaIndex (0, 8, 9), true, ((mkRat (303031) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 490], ⟨areaIndex (3, 4, 8), true, ((mkRat (174801) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 497], ⟨areaIndex (3, 6, 8), true, ((mkRat (303031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 491, 501, 484, 481, 28, 505], ⟨areaIndex (4, 5, 8), true, ((mkRat (86573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [478, 30, 495, 484, 7, 487, 494], ⟨areaIndex (3, 4, 5), true, ((mkRat (52419) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [478, 30, 495, 484, 14, 465, 463], ⟨areaIndex (4, 5, 9), true, ((mkRat (44291) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 508, 10, 501, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (19883) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [50, 508, 10, 501, 8, 54], ⟨areaIndex (0, 5, 8), false, ((mkRat (14533) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [510, 38, 495, 470, 3, 488, 492], ⟨areaIndex (1, 6, 9), true, ((mkRat (206761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [510, 38, 495, 470, 14, 37, 509], ⟨areaIndex (4, 6, 9), true, ((mkRat (213561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [52, 43, 504, 70, 52], ⟨areaIndex (0, 3, 9), false, ((mkRat (566713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 43, 504, 70, 1, 487, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (105813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [471, 498, 495, 10, 8, 505, 506], ⟨areaIndex (3, 5, 8), true, ((mkRat (384889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [471, 498, 495, 10, 70, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (56419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [113, 509, 503, 10, 1, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (54571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [113, 509, 503, 10, 500, 474], ⟨areaIndex (0, 2, 5), true, ((mkRat (71797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [113, 513, 20, 502, 7, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (3241) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 513, 20, 502, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (66813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [113, 513, 20, 502, 87, 35, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (25827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [475, 476, 20, 495, 4, 483, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (66789) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [58, 43, 489, 488, 47, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (174887) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [60, 490, 43, 37, 4, 500, 485], ⟨areaIndex (0, 2, 9), true, ((mkRat (76741) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [60, 490, 43, 37, 510, 10, 511], ⟨areaIndex (0, 5, 9), false, ((mkRat (519259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [60, 490, 43, 37, 38, 498, 499], ⟨areaIndex (5, 6, 9), true, ((mkRat (24971) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [22, 519, 518], ⟨areaIndex (0, 1, 2), true, ((mkRat (43217) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [524, 512, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (287337) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [496, 519, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (363449) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 520, 495], ⟨areaIndex (0, 3, 5), true, ((mkRat (355221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [507, 10, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (179573) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [495, 20, 527], ⟨areaIndex (0, 5, 9), true, ((mkRat (58611) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [523, 34, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (159789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [530, 533, 525, 10, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (17951) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [505, 1, 28, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (8357) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 504, 43, 14, 514], ⟨areaIndex (4, 8, 9), true, ((mkRat (163617) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 30, 7, 493, 10, 521], ⟨areaIndex (1, 3, 5), true, ((mkRat (195931) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [538, 20, 38, 3, 30, 70, 526], ⟨areaIndex (1, 3, 6), true, ((mkRat (1219) 6250))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [508, 20, 498, 70, 38, 14, 526], ⟨areaIndex (3, 4, 6), true, ((mkRat (104783) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [531, 23, 38, 528, 520, 22, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (100183) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [536, 535, 7, 22, 1, 534, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (63431) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [19, 517, 504, 38, 20, 516, 510], ⟨areaIndex (6, 8, 9), true, ((mkRat (29261) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [536, 541, 7, 30, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (99983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [30, 529, 541], ⟨areaIndex (0, 1, 5), false, ((mkRat (381491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [542, 535, 10], ⟨areaIndex (0, 2, 4), true, ((mkRat (36347) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 520, 541], ⟨areaIndex (0, 3, 5), true, ((mkRat (355233) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [544, 10, 541], ⟨areaIndex (0, 4, 6), true, ((mkRat (146583) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [541, 20, 527], ⟨areaIndex (0, 5, 9), true, ((mkRat (293067) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [523, 23, 539], ⟨areaIndex (1, 2, 3), true, ((mkRat (210809) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 537], ⟨areaIndex (3, 4, 8), true, ((mkRat (349617) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 40, 543], ⟨areaIndex (3, 6, 8), true, ((mkRat (75761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 538, 547, 518, 12, 27, 35], ⟨areaIndex (4, 5, 7), true, ((mkRat (115527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [529, 30, 541, 518, 7, 536, 540], ⟨areaIndex (3, 4, 5), true, ((mkRat (131051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [529, 30, 541, 518, 14, 515, 513], ⟨areaIndex (4, 5, 9), true, ((mkRat (221463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 554, 10, 547, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (636249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [556, 38, 541, 520, 12, 35, 553], ⟨areaIndex (4, 6, 7), true, ((mkRat (306271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [556, 38, 541, 520, 14, 37, 555], ⟨areaIndex (4, 6, 9), true, ((mkRat (106783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [521, 544, 541, 10, 8, 551, 552], ⟨areaIndex (3, 5, 8), true, ((mkRat (48113) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [113, 558, 20, 548, 113], ⟨areaIndex (0, 4, 6), false, ((mkRat (534499) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 546 (0, 2, 4) true, [((mkRat (-36347) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 8 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 532 (0, 4, 8) false, [((mkRat (-179573) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 550 (1, 2, 3) true, [((mkRat (-210809) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 551 (3, 4, 8) false, [((mkRat (-1349617) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 545 (0, 1, 5) false, [((mkRat (381491) 1000000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 522 (3, 6, 7) false, [((mkRat (-25827) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 529 (0, 1, 6) false, [((mkRat (287337) 500000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 537 (4, 8, 9) false, [((mkRat (-163617) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 3 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 547 (0, 3, 5) true, [((mkRat (-355233) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 549 (0, 5, 9) false, [((mkRat (-293067) 1000000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 548 (0, 4, 6) false, [((mkRat (-146583) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 560 (0, 4, 6) false, [((mkRat (534499) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 14 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 559 (3, 5, 8) false, [((mkRat (-48113) 125000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 538 (1, 3, 5) false, [((mkRat (-195931) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 557 (4, 6, 7) true, [((mkRat (-306271) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 552 (3, 6, 8) false, [((mkRat (-75761) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 539 (1, 3, 6) false, [((mkRat (-1219) 6250), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 46 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 42 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 18 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 12 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (36347) 100000))⟩,
    ⟨1, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨2, 10, true, ((mkRat (26697) 62500))⟩,
    ⟨3, 1, false, ((mkRat (241969) 250000))⟩,
    ⟨4, 10, true, ((mkRat (95693) 200000))⟩,
    ⟨5, 4, false, ((mkRat (549699) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (271643) 500000))⟩,
    ⟨7, 6, false, ((mkRat (209091) 250000))⟩,
    ⟨8, 6, false, ((mkRat (828061) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (198167) 250000))⟩,
    ⟨10, 12, true, ((mkRat (402867) 1000000))⟩,
    ⟨11, 0, true, ((mkRat (78671) 100000))⟩,
    ⟨11, 12, true, ((mkRat (347) 500))⟩,
    ⟨12, 5, true, ((mkRat (91711) 250000))⟩,
    ⟨13, 4, true, ((mkRat (31779) 250000))⟩,
    ⟨14, 5, true, ((mkRat (188687) 500000))⟩,
    ⟨15, 6, true, ((mkRat (6263) 20000))⟩,
    ⟨16, 6, false, ((mkRat (159327) 200000))⟩,
    ⟨17, 12, true, ((mkRat (90393) 125000))⟩,
    ⟨18, 4, false, ((mkRat (538681) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (182027) 250000))⟩,
    ⟨20, 7, false, ((mkRat (633723) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (656551) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (617829) 1000000))⟩,
    ⟨23, 2, true, ((mkRat (48043) 500000))⟩,
    ⟨1, 11, true, ((mkRat (739973) 1000000))⟩,
    ⟨24, 10, false, ((mkRat (881691) 1000000))⟩,
    ⟨25, 9, true, ((mkRat (403693) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (479781) 1000000))⟩,
    ⟨26, 9, false, ((mkRat (220521) 250000))⟩,
    ⟨5, 4, false, ((mkRat (12123) 25000))⟩,
    ⟨27, 9, true, ((mkRat (54) 125))⟩,
    ⟨27, 12, false, ((mkRat (11021) 12500))⟩,
    ⟨9, 13, false, ((mkRat (792547) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (316539) 1000000))⟩,
    ⟨11, 0, true, ((mkRat (787133) 1000000))⟩,
    ⟨13, 4, true, ((mkRat (25619) 200000))⟩,
    ⟨14, 5, true, ((mkRat (23649) 62500))⟩,
    ⟨28, 7, true, ((mkRat (5707) 25000))⟩,
    ⟨15, 6, true, ((mkRat (78599) 250000))⟩,
    ⟨17, 12, true, ((mkRat (361719) 500000))⟩,
    ⟨19, 5, false, ((mkRat (727523) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (647441) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (154271) 250000))⟩,
    ⟨29, 3, false, ((mkRat (200191) 500000))⟩,
    ⟨1, 11, true, ((mkRat (7401) 10000))⟩,
    ⟨30, 8, true, ((mkRat (22943) 31250))⟩,
    ⟨24, 10, false, ((mkRat (11021) 12500))⟩,
    ⟨5, 4, false, ((mkRat (484659) 1000000))⟩,
    ⟨27, 9, true, ((mkRat (432357) 1000000))⟩,
    ⟨13, 4, true, ((mkRat (128189) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (189209) 500000))⟩,
    ⟨28, 7, true, ((mkRat (228931) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (39307) 125000))⟩,
    ⟨19, 5, false, ((mkRat (363733) 500000))⟩,
    ⟨21, 6, false, ((mkRat (323677) 500000))⟩,
    ⟨22, 7, false, ((mkRat (77131) 125000))⟩],
    [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (484659) 1000000)), ((mkRat (189209) 500000), (mkRat (363733) 500000)), ((mkRat (39307) 125000), (mkRat (323677) 500000)), ((mkRat (228931) 1000000), (mkRat (77131) 125000)), ((mkRat (22943) 31250), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (867720007) 22675000000)),
    .box (0, 4, 6) false ((mkRat (-4212567979) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-203058223523) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-15483125291) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-2396880477) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-967861807) 62500000000)),
    .box (2, 4, 9) false ((mkRat (32402008367) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-2086434077) 62500000000)),
    .box (2, 5, 8) false ((mkRat (38587412001) 500000000000)),
    .box (2, 5, 9) false ((mkRat (4972661629) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-1715473277) 500000000000)),
    .box (3, 6, 8) false ((mkRat (21952684817) 500000000000)),
    .box (4, 5, 7) true ((mkRat (47580229753) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (6913553607) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (266810036483) 1000000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (103255871583) 500000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (787133) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (100901792137) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (377651457873) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (36347) 100000))),
    (.floor (0, 2, 5) true, ((mkRat (6877179523) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (95107771441) 113375000000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 6) false .box, ((mkRat (323677) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (11021) 12500))),
    (.cap (0, 1, 9) false .box, ((mkRat (11021) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (495532001) 500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (357574415873) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (476949881417) 500000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (626063417) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (8128507) 10000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (852241873) 1000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (600815405009) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (17749945153) 22675000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (10276866487) 12500000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (25293327054443) 45350000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (8911236169) 12500000000)))], #[⟨.relation (.fan (0, 1, 6) 5), [32, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (286901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [53, 44, 22], ⟨areaIndex (0, 3, 9), false, ((mkRat (5819) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 18, 56], ⟨areaIndex (0, 1, 5), true, ((mkRat (106177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (280703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 10, 11, 56], ⟨areaIndex (0, 3, 5), true, ((mkRat (284773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [8, 21, 10, 12, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (121987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [26, 1, 30, 0, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (14057) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [25, 64, 32, 0, 48], ⟨areaIndex (1, 3, 5), true, ((mkRat (64167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [37, 0, 68, 9, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (150169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [39, 0, 69, 67, 52], ⟨areaIndex (1, 3, 6), true, ((mkRat (124251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 9, 44, 8, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (6249) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [37, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (63949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 31, 72, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (97553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [38, 22, 44, 15, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (77753) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 71, 11, 54], ⟨areaIndex (1, 3, 5), true, ((mkRat (31377) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [73, 18, 27, 72, 76, 15, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (92527) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [76, 21, 39, 4, 32, 72, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (162661) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [77, 21, 45, 72, 39, 15, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (167021) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 64, 15, 76, 72, 27, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (34647) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [38, 62, 15, 78, 72, 28, 51], ⟨areaIndex (1, 6, 9), true, ((mkRat (159591) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [76, 14, 66, 30, 64, 37, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (49939) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [73, 16, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (98559) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [70, 16, 9, 32, 3, 39, 47], ⟨areaIndex (5, 6, 8), true, ((mkRat (25519) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [38, 16, 15, 39, 72, 83, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (93737) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 75, 73, 22, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (168239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 64, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (292177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [81, 50, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (629089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 67, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (307987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [83, 11, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (284559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [82, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (142939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [16, 21, 85], ⟨areaIndex (0, 5, 9), true, ((mkRat (279737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (170753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 76, 89, 64, 91, 30, 93], ⟨areaIndex (4, 5, 8), true, ((mkRat (29929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 78, 67, 87, 15, 31, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (190759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [88, 32, 16, 64, 8, 73, 79], ⟨areaIndex (3, 4, 5), true, ((mkRat (239607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [88, 32, 16, 64, 15, 31, 95], ⟨areaIndex (4, 5, 9), true, ((mkRat (198347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [50, 81, 21, 87, 0, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (149293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [50, 81, 21, 87, 1, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (23931) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 96, 11, 89, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (329229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 96, 11, 89, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (47493) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [51, 96, 11, 89, 72, 56], ⟨areaIndex (0, 5, 9), false, ((mkRat (27373) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [100, 39, 16, 98, 4, 74, 80], ⟨areaIndex (1, 6, 9), true, ((mkRat (95549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [100, 39, 16, 98, 15, 38, 97], ⟨areaIndex (4, 6, 9), true, ((mkRat (20177) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 22, 72, 1, 73, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (103207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [99, 83, 16, 11, 9, 93, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (178541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [99, 83, 16, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (110621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [56, 97, 92, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (53129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [56, 104, 21, 90, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (158309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [102, 85, 21, 16, 5, 33, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (31149) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 86, 74, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (872843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 110, 5, 100], ⟨areaIndex (0, 3, 6), false, ((mkRat (423361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 75, 44, 38, 5, 6, 65], ⟨areaIndex (0, 2, 9), true, ((mkRat (15277) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [61, 75, 44, 38, 51, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (13102) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 75, 44, 38, 100, 11, 101], ⟨areaIndex (0, 5, 9), false, ((mkRat (536487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 75, 44, 38, 39, 83, 84], ⟨areaIndex (5, 6, 9), true, ((mkRat (49119) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 7, 108], ⟨areaIndex (0, 1, 2), true, ((mkRat (336801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [111, 103, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (117749) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 109, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (344309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [94, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (67129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [114, 104, 21], ⟨areaIndex (0, 4, 6), false, ((mkRat (271879) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [16, 21, 116], ⟨areaIndex (0, 5, 9), true, ((mkRat (142119) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [110, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (77649) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 122, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (21699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 120, 6, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (286019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [8, 21, 72, 90, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (160899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [93, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (2701) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 105, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (50791) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 78, 11, 121], ⟨areaIndex (1, 3, 5), true, ((mkRat (187201) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 116, 1, 103, 11, 121], ⟨areaIndex (1, 5, 9), true, ((mkRat (168181) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [93, 21, 44, 90, 38, 20, 112], ⟨areaIndex (4, 8, 9), true, ((mkRat (157957) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [129, 21, 39, 4, 32, 72, 115], ⟨areaIndex (1, 3, 6), true, ((mkRat (9371) 50000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [96, 21, 83, 72, 39, 15, 115], ⟨areaIndex (3, 4, 6), true, ((mkRat (198577) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [119, 24, 39, 117, 126, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (50017) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 107, 22, 39, 21, 106, 100], ⟨areaIndex (6, 8, 9), true, ((mkRat (105463) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [127, 134, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (50087) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [93, 134, 120, 39, 9, 136, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (68057) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 131, 127, 22, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (172199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 124, 134], ⟨areaIndex (0, 1, 6), true, ((mkRat (301529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 126, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (353933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [136, 11, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (36651) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [134, 21, 116], ⟨areaIndex (0, 5, 9), true, ((mkRat (36409) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 135], ⟨areaIndex (0, 8, 9), true, ((mkRat (291463) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (343957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 135], ⟨areaIndex (3, 6, 8), true, ((mkRat (291463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 129, 140, 124, 120, 30, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (3313) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 132, 126, 139, 15, 105, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (207281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [118, 32, 134, 124, 8, 127, 133], ⟨areaIndex (3, 4, 5), true, ((mkRat (51587) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [118, 32, 134, 124, 15, 105, 147], ⟨areaIndex (4, 5, 9), true, ((mkRat (215709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 148, 11, 140, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (64013) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 148, 11, 140, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (459897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [51, 148, 11, 140, 72, 114], ⟨areaIndex (0, 5, 9), false, ((mkRat (261421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [150, 39, 134, 126, 4, 128, 130], ⟨areaIndex (1, 6, 9), true, ((mkRat (20439) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [150, 39, 134, 126, 15, 38, 149], ⟨areaIndex (4, 6, 9), true, ((mkRat (105579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 143, 72, 1, 127, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (13231) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [121, 136, 134, 11, 9, 144, 145], ⟨areaIndex (3, 5, 8), true, ((mkRat (375277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [121, 136, 134, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (56353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 149, 142, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (4371) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 149, 142, 11, 6, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (71599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 154, 21, 141, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (162961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 154, 21, 141, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (53437) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [152, 116, 21, 134, 5, 123, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (16463) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 138, 128, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (872263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 162, 5, 150], ⟨areaIndex (0, 3, 6), false, ((mkRat (82229) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 131, 44, 38, 5, 6, 125], ⟨areaIndex (0, 2, 9), true, ((mkRat (153463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 131, 44, 38, 150, 11, 151], ⟨areaIndex (0, 5, 9), false, ((mkRat (520979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 131, 44, 38, 39, 136, 137], ⟨areaIndex (5, 6, 9), true, ((mkRat (2489) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 159, 158], ⟨areaIndex (0, 1, 2), true, ((mkRat (345473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [163, 153, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (574873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 160, 134], ⟨areaIndex (0, 3, 5), true, ((mkRat (71199) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [146, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (7033) 20000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [134, 21, 167], ⟨areaIndex (0, 5, 9), true, ((mkRat (146297) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [162, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (39713) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 172, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (109421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 171, 6, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (1797) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 172, 165, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (17981) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [144, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (13533) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 155, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (25553) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 132, 11, 161], ⟨areaIndex (1, 3, 5), true, ((mkRat (97399) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 167, 1, 153, 11, 161], ⟨areaIndex (1, 5, 9), true, ((mkRat (173679) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [144, 21, 44, 141, 38, 20, 164], ⟨areaIndex (4, 8, 9), true, ((mkRat (165161) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [179, 21, 39, 4, 32, 72, 166], ⟨areaIndex (1, 3, 6), true, ((mkRat (38871) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [148, 21, 136, 72, 39, 15, 166], ⟨areaIndex (3, 4, 6), true, ((mkRat (208379) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [170, 24, 39, 168, 160, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (51349) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [177, 176, 8, 23, 1, 173, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (127029) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 157, 143, 39, 21, 156, 150], ⟨areaIndex (6, 8, 9), true, ((mkRat (2831) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [177, 184, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (50281) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [144, 184, 171, 39, 9, 187, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (139059) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 181, 177, 143, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (89851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 174, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (305119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [185, 176, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (363877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 160, 184], ⟨areaIndex (0, 3, 5), true, ((mkRat (358659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [187, 11, 184], ⟨areaIndex (0, 4, 6), true, ((mkRat (14813) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [184, 21, 167], ⟨areaIndex (0, 5, 9), true, ((mkRat (147629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 186], ⟨areaIndex (0, 8, 9), true, ((mkRat (7481) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 181], ⟨areaIndex (3, 4, 8), true, ((mkRat (351161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 186], ⟨areaIndex (3, 6, 8), true, ((mkRat (7481) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 179, 192, 174, 13, 29, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (9217) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 179, 192, 174, 171, 30, 196], ⟨areaIndex (4, 5, 8), true, ((mkRat (10727) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 182, 160, 190, 15, 155, 38], ⟨areaIndex (4, 6, 9), true, ((mkRat (211901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [169, 32, 184, 174, 8, 177, 183], ⟨areaIndex (3, 4, 5), true, ((mkRat (5261) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [169, 32, 184, 174, 15, 155, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (110591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 201, 11, 192, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (127003) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 201, 11, 192, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (227851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [51, 201, 11, 192, 72, 114], ⟨areaIndex (0, 5, 9), false, ((mkRat (259257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [203, 39, 184, 160, 4, 178, 180], ⟨areaIndex (1, 6, 9), true, ((mkRat (207221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [203, 39, 184, 160, 13, 36, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (76543) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [203, 39, 184, 160, 15, 38, 202], ⟨areaIndex (4, 6, 9), true, ((mkRat (213913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 195, 72, 1, 177, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (53139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [161, 187, 184, 11, 9, 196, 197], ⟨areaIndex (3, 5, 8), true, ((mkRat (383507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [161, 187, 184, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (11313) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 202, 194, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 202, 194, 11, 191, 165], ⟨areaIndex (0, 2, 5), true, ((mkRat (72573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 208, 21, 193, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (163689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 208, 21, 193, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (106323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [205, 167, 21, 184, 5, 173, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (66651) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 189, 178, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (218043) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 216, 5, 203], ⟨areaIndex (0, 3, 6), false, ((mkRat (50967) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 181, 44, 38, 5, 191, 175], ⟨areaIndex (0, 2, 9), true, ((mkRat (9607) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 181, 44, 38, 203, 11, 204], ⟨areaIndex (0, 5, 9), false, ((mkRat (129163) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 181, 44, 38, 39, 187, 188], ⟨areaIndex (5, 6, 9), true, ((mkRat (19999) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 213, 212], ⟨areaIndex (0, 1, 2), true, ((mkRat (347863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [217, 206, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (571951) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [185, 213, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (14607) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 214, 184], ⟨areaIndex (0, 3, 5), true, ((mkRat (359387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [199, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (5588) 15625))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [184, 21, 221], ⟨areaIndex (0, 5, 9), true, ((mkRat (295693) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [216, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (159651) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 227, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (21953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 226, 224, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (72319) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [224, 227, 219, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (7291) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [196, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (68077) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 209, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (20463) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 182, 11, 215], ⟨areaIndex (1, 3, 5), true, ((mkRat (197021) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 221, 1, 206, 11, 215], ⟨areaIndex (1, 5, 9), true, ((mkRat (175151) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [196, 21, 44, 193, 38, 20, 218], ⟨areaIndex (4, 8, 9), true, ((mkRat (168881) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [234, 21, 39, 4, 32, 72, 220], ⟨areaIndex (1, 3, 6), true, ((mkRat (196383) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [201, 21, 187, 72, 39, 15, 220], ⟨areaIndex (3, 4, 6), true, ((mkRat (42239) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [225, 24, 39, 222, 214, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (103471) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [232, 231, 8, 23, 1, 228, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (31891) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 211, 195, 39, 21, 210, 203], ⟨areaIndex (6, 8, 9), true, ((mkRat (58279) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [232, 239, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (6297) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [196, 239, 226, 39, 9, 242, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (70387) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 236, 232, 195, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (183967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [240, 231, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (22899) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 214, 239], ⟨areaIndex (0, 3, 5), true, ((mkRat (2251) 6250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [242, 11, 239], ⟨areaIndex (0, 4, 6), true, ((mkRat (297223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [207, 247, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (139279) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [239, 21, 221], ⟨areaIndex (0, 5, 9), true, ((mkRat (148233) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 241], ⟨areaIndex (0, 8, 9), true, ((mkRat (151279) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (354881) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 241], ⟨areaIndex (3, 6, 8), true, ((mkRat (151279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 234, 246, 229, 248, 29, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (232297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 234, 246, 229, 226, 30, 251], ⟨areaIndex (4, 5, 8), true, ((mkRat (173883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [223, 32, 239, 229, 8, 232, 238], ⟨areaIndex (3, 4, 5), true, ((mkRat (264819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [223, 32, 239, 229, 15, 209, 208], ⟨areaIndex (4, 5, 9), true, ((mkRat (111249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 255, 11, 246, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (316623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 255, 11, 246, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (454251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [257, 39, 239, 214, 4, 233, 235], ⟨areaIndex (1, 6, 9), true, ((mkRat (104019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [257, 39, 239, 214, 248, 36, 253], ⟨areaIndex (4, 6, 7), true, ((mkRat (154043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [257, 39, 239, 214, 15, 38, 256], ⟨areaIndex (4, 6, 9), true, ((mkRat (107369) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 250, 72, 1, 232, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (106687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [215, 242, 239, 11, 9, 251, 252], ⟨areaIndex (3, 5, 8), true, ((mkRat (24183) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [215, 242, 239, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (14159) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 256, 249, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 256, 249, 11, 245, 219], ⟨areaIndex (0, 2, 5), true, ((mkRat (18323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 261, 21, 247, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (163919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 261, 21, 247, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (53079) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [220, 221, 21, 239, 5, 228, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (26747) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 244, 233, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (436079) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 269, 5, 257], ⟨areaIndex (0, 3, 6), false, ((mkRat (406557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 236, 44, 38, 5, 245, 230], ⟨areaIndex (0, 2, 9), true, ((mkRat (38567) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 236, 44, 38, 257, 11, 258], ⟨areaIndex (0, 5, 9), false, ((mkRat (103031) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 236, 44, 38, 39, 242, 243], ⟨areaIndex (5, 6, 9), true, ((mkRat (100243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 266, 265], ⟨areaIndex (0, 1, 2), true, ((mkRat (69887) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [270, 259, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (7139) 12500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [240, 266, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (91787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 267, 239], ⟨areaIndex (0, 3, 5), true, ((mkRat (36039) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [254, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (359883) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [239, 21, 274], ⟨areaIndex (0, 5, 9), true, ((mkRat (148357) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [269, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (63947) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 280, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (54939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 279, 277, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (290869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [277, 280, 272, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (5881) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [251, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (6829) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 262, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (25603) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 237, 11, 268], ⟨areaIndex (1, 3, 5), true, ((mkRat (197683) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 274, 1, 259, 11, 268], ⟨areaIndex (1, 5, 9), true, ((mkRat (17561) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [251, 21, 44, 247, 38, 20, 271], ⟨areaIndex (4, 8, 9), true, ((mkRat (85221) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [287, 21, 39, 4, 32, 72, 273], ⟨areaIndex (1, 3, 6), true, ((mkRat (197073) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [255, 21, 242, 72, 39, 15, 273], ⟨areaIndex (3, 4, 6), true, ((mkRat (106101) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [278, 24, 39, 275, 267, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (25951) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [285, 284, 8, 23, 1, 281, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (127831) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 264, 250, 39, 21, 263, 257], ⟨areaIndex (6, 8, 9), true, ((mkRat (58947) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [285, 292, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (50421) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [251, 292, 279, 39, 9, 295, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (35389) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 289, 285, 250, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (185793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [293, 284, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (22991) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 267, 292], ⟨areaIndex (0, 3, 5), true, ((mkRat (360723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [295, 11, 292], ⟨areaIndex (0, 4, 6), true, ((mkRat (148823) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [260, 300, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (174683) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [292, 21, 274], ⟨areaIndex (0, 5, 9), true, ((mkRat (297047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 294], ⟨areaIndex (0, 8, 9), true, ((mkRat (151947) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 289], ⟨areaIndex (3, 4, 8), true, ((mkRat (178221) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 294], ⟨areaIndex (3, 6, 8), true, ((mkRat (151947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 287, 299, 282, 301, 29, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (11659) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 287, 299, 282, 279, 30, 304], ⟨areaIndex (4, 5, 8), true, ((mkRat (10919) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [276, 32, 292, 282, 8, 285, 291], ⟨areaIndex (3, 4, 5), true, ((mkRat (265489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [276, 32, 292, 282, 15, 262, 261], ⟨areaIndex (4, 5, 9), true, ((mkRat (223111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 308, 11, 299, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (9884) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 308, 11, 299, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (226851) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [310, 39, 292, 267, 4, 286, 288], ⟨areaIndex (1, 6, 9), true, ((mkRat (208353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [310, 39, 292, 267, 301, 36, 306], ⟨areaIndex (4, 6, 7), true, ((mkRat (309143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [310, 39, 292, 267, 15, 38, 309], ⟨areaIndex (4, 6, 9), true, ((mkRat (215073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 303, 72, 1, 285, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (106883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [268, 295, 292, 11, 9, 304, 305], ⟨areaIndex (3, 5, 8), true, ((mkRat (97071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [268, 295, 292, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (56661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 309, 302, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (21983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 309, 302, 11, 298, 272], ⟨areaIndex (0, 2, 5), true, ((mkRat (147421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 314, 21, 300, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (164019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 314, 21, 300, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (106091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [273, 274, 21, 292, 5, 281, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (33483) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 297, 286, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (54509) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 322, 5, 310], ⟨areaIndex (0, 3, 6), false, ((mkRat (406111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 289, 44, 38, 5, 298, 283], ⟨areaIndex (0, 2, 9), true, ((mkRat (38667) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 289, 44, 38, 310, 11, 311], ⟨areaIndex (0, 5, 9), false, ((mkRat (128647) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 289, 44, 38, 39, 295, 296], ⟨areaIndex (5, 6, 9), true, ((mkRat (100357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 319, 318], ⟨areaIndex (0, 1, 2), true, ((mkRat (5474) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [323, 312, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (570791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [293, 319, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (92063) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 320, 292], ⟨areaIndex (0, 3, 5), true, ((mkRat (360823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [307, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (5636) 15625))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [292, 21, 327], ⟨areaIndex (0, 5, 9), true, ((mkRat (297161) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [322, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (79983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 333, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (13741) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 332, 330, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (291719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [330, 333, 325, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (18457) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [304, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (136759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 315, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (102459) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 290, 11, 321], ⟨areaIndex (1, 3, 5), true, ((mkRat (24741) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 327, 1, 312, 11, 321], ⟨areaIndex (1, 5, 9), true, ((mkRat (43949) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [304, 21, 44, 300, 38, 20, 324], ⟨areaIndex (4, 8, 9), true, ((mkRat (42771) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [340, 21, 39, 4, 32, 72, 326], ⟨areaIndex (1, 3, 6), true, ((mkRat (39467) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [308, 21, 295, 72, 39, 15, 326], ⟨areaIndex (3, 4, 6), true, ((mkRat (13287) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [331, 24, 39, 328, 320, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (4159) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [338, 337, 8, 23, 1, 334, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (63981) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 317, 303, 39, 21, 316, 310], ⟨areaIndex (6, 8, 9), true, ((mkRat (59211) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [338, 345, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (25221) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [304, 345, 332, 39, 9, 348, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (141887) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 342, 338, 303, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (93271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [346, 337, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (184309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 320, 345], ⟨areaIndex (0, 3, 5), true, ((mkRat (180497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [348, 11, 345], ⟨areaIndex (0, 4, 6), true, ((mkRat (297859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [313, 353, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (350001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [345, 21, 327], ⟨areaIndex (0, 5, 9), true, ((mkRat (74333) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 347], ⟨areaIndex (0, 8, 9), true, ((mkRat (152211) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (89271) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 347], ⟨areaIndex (3, 6, 8), true, ((mkRat (152211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 340, 352, 335, 354, 29, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (233589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 340, 352, 335, 332, 30, 357], ⟨areaIndex (4, 5, 8), true, ((mkRat (21877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [329, 32, 345, 335, 8, 338, 344], ⟨areaIndex (3, 4, 5), true, ((mkRat (265761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [329, 32, 345, 335, 15, 315, 314], ⟨areaIndex (4, 5, 9), true, ((mkRat (223379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 361, 11, 352, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (39519) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 361, 11, 352, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (453479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [363, 39, 345, 320, 4, 339, 341], ⟨areaIndex (1, 6, 9), true, ((mkRat (208487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [363, 39, 345, 320, 354, 36, 359], ⟨areaIndex (4, 6, 7), true, ((mkRat (38707) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [363, 39, 345, 320, 15, 38, 362], ⟨areaIndex (4, 6, 9), true, ((mkRat (43043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 356, 72, 1, 338, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (26741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [321, 348, 345, 11, 9, 357, 358], ⟨areaIndex (3, 5, 8), true, ((mkRat (77767) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [321, 348, 345, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (113343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 362, 355, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 362, 355, 11, 351, 325], ⟨areaIndex (0, 2, 5), true, ((mkRat (147861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 367, 21, 353, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (16407) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 367, 21, 353, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (530313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [326, 327, 21, 345, 5, 334, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (33503) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 350, 339, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (872137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 375, 5, 363], ⟨areaIndex (0, 3, 6), false, ((mkRat (405929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 342, 44, 38, 5, 351, 336], ⟨areaIndex (0, 2, 9), true, ((mkRat (77439) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 342, 44, 38, 363, 11, 364], ⟨areaIndex (0, 5, 9), false, ((mkRat (257179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 342, 44, 38, 39, 348, 349], ⟨areaIndex (5, 6, 9), true, ((mkRat (20081) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 372, 371], ⟨areaIndex (0, 1, 2), true, ((mkRat (43851) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [376, 365, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (11413) 20000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [346, 372, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (368823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 373, 345], ⟨areaIndex (0, 3, 5), true, ((mkRat (72209) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [360, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (45127) 125000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [345, 21, 380], ⟨areaIndex (0, 5, 9), true, ((mkRat (14869) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [375, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (80003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 386, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (1718) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 385, 383, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (73037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [383, 386, 378, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (73989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [357, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (2138) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 368, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (51239) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 343, 11, 374], ⟨areaIndex (1, 3, 5), true, ((mkRat (198027) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 380, 1, 365, 11, 374], ⟨areaIndex (1, 5, 9), true, ((mkRat (1407) 8000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [357, 21, 44, 353, 38, 20, 377], ⟨areaIndex (4, 8, 9), true, ((mkRat (42839) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [393, 21, 39, 4, 32, 72, 379], ⟨areaIndex (1, 3, 6), true, ((mkRat (197441) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [361, 21, 348, 72, 39, 15, 379], ⟨areaIndex (3, 4, 6), true, ((mkRat (212753) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [384, 24, 39, 381, 373, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (104063) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [391, 390, 8, 23, 1, 387, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (16003) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 370, 356, 39, 21, 369, 363], ⟨areaIndex (6, 8, 9), true, ((mkRat (23727) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [391, 398, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (100903) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [357, 398, 385, 39, 9, 401, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (142029) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 395, 391, 356, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (186853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [399, 390, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (184501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 373, 398], ⟨areaIndex (0, 3, 5), true, ((mkRat (361133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [401, 11, 398], ⟨areaIndex (0, 4, 6), true, ((mkRat (148983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [366, 406, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (350311) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [398, 21, 380], ⟨areaIndex (0, 5, 9), true, ((mkRat (74367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 400], ⟨areaIndex (0, 8, 9), true, ((mkRat (60927) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 395], ⟨areaIndex (3, 4, 8), true, ((mkRat (89339) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 400], ⟨areaIndex (3, 6, 8), true, ((mkRat (60927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [47, 393, 405, 388, 407, 29, 36], ⟨areaIndex (4, 5, 7), true, ((mkRat (14611) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 393, 405, 388, 385, 30, 410], ⟨areaIndex (4, 5, 8), true, ((mkRat (8757) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [382, 32, 398, 388, 8, 391, 397], ⟨areaIndex (3, 4, 5), true, ((mkRat (132937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [382, 32, 398, 388, 15, 368, 367], ⟨areaIndex (4, 5, 9), true, ((mkRat (55873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 414, 11, 405, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (632191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 414, 11, 405, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (226693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [416, 39, 398, 373, 4, 392, 394], ⟨areaIndex (1, 6, 9), true, ((mkRat (208543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [416, 39, 398, 373, 407, 36, 412], ⟨areaIndex (4, 6, 7), true, ((mkRat (38737) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [416, 39, 398, 373, 15, 38, 415], ⟨areaIndex (4, 6, 9), true, ((mkRat (215277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 409, 72, 1, 391, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (53499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [374, 401, 398, 11, 9, 410, 411], ⟨areaIndex (3, 5, 8), true, ((mkRat (77813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [374, 401, 398, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (14169) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 415, 408, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (54981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 415, 408, 11, 404, 378], ⟨areaIndex (0, 2, 5), true, ((mkRat (1851) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [114, 415, 408, 11, 47, 391, 392], ⟨areaIndex (1, 3, 5), false, ((mkRat (94887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 420, 21, 406, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (2564) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 420, 21, 406, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (530251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [379, 380, 21, 398, 5, 387, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (26809) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 403, 392, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (436067) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 429, 5, 416], ⟨areaIndex (0, 3, 6), false, ((mkRat (202927) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 395, 44, 38, 5, 404, 389], ⟨areaIndex (0, 2, 9), true, ((mkRat (19373) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 395, 44, 38, 416, 11, 417], ⟨areaIndex (0, 5, 9), false, ((mkRat (257131) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 395, 44, 38, 39, 401, 402], ⟨areaIndex (5, 6, 9), true, ((mkRat (50213) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 425, 424], ⟨areaIndex (0, 1, 2), true, ((mkRat (175521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [430, 418, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (570591) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [399, 425, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (23069) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 427, 398], ⟨areaIndex (0, 3, 5), true, ((mkRat (361159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [413, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (18057) 50000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [398, 21, 434], ⟨areaIndex (0, 5, 9), true, ((mkRat (297489) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [429, 24, 396], ⟨areaIndex (1, 2, 3), true, ((mkRat (212243) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [429, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (64009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 440, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (27491) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 439, 437, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (73089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [437, 440, 432, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (74069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [441, 27, 23, 391, 426], ⟨areaIndex (1, 2, 4), true, ((mkRat (110031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [410, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (136863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 421, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (51243) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 396, 11, 428], ⟨areaIndex (1, 3, 5), true, ((mkRat (198069) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 434, 1, 418, 11, 428], ⟨areaIndex (1, 5, 9), true, ((mkRat (175909) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [410, 21, 44, 406, 38, 20, 431], ⟨areaIndex (4, 8, 9), true, ((mkRat (6859) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [446, 440, 27, 432, 23, 15, 430], ⟨areaIndex (2, 4, 5), true, ((mkRat (128063) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [449, 21, 39, 4, 32, 72, 433], ⟨areaIndex (1, 3, 6), true, ((mkRat (39497) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [414, 21, 401, 72, 39, 15, 433], ⟨areaIndex (3, 4, 6), true, ((mkRat (10641) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [438, 24, 39, 435, 427, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (26027) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 423, 409, 39, 21, 422, 416], ⟨areaIndex (6, 8, 9), true, ((mkRat (118723) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [447, 455, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (100913) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [410, 455, 439, 39, 9, 457, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (142093) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 451, 447, 409, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (93493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [452, 445, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (369201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 427, 455], ⟨areaIndex (0, 3, 5), true, ((mkRat (90301) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [457, 11, 455], ⟨areaIndex (0, 4, 6), true, ((mkRat (298021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [419, 462, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (700917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [455, 21, 434], ⟨areaIndex (0, 5, 9), true, ((mkRat (148767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 456], ⟨areaIndex (0, 8, 9), true, ((mkRat (304723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 451], ⟨areaIndex (3, 4, 8), true, ((mkRat (14299) 40000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 456], ⟨areaIndex (3, 6, 8), true, ((mkRat (304723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 449, 461, 443, 439, 30, 466], ⟨areaIndex (4, 5, 8), true, ((mkRat (21899) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [436, 32, 455, 443, 8, 447, 454], ⟨areaIndex (3, 4, 5), true, ((mkRat (132961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [436, 32, 455, 443, 463, 29, 419], ⟨areaIndex (4, 5, 7), true, ((mkRat (233883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [436, 32, 455, 443, 15, 421, 420], ⟨areaIndex (4, 5, 9), true, ((mkRat (11177) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 469, 11, 461, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (632143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 469, 11, 461, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (453347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [472, 39, 455, 427, 4, 448, 450], ⟨areaIndex (1, 6, 9), true, ((mkRat (26071) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [472, 39, 455, 427, 463, 36, 470], ⟨areaIndex (4, 6, 7), true, ((mkRat (155011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [472, 39, 455, 427, 15, 38, 471], ⟨areaIndex (4, 6, 9), true, ((mkRat (26913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 44, 465, 72, 1, 447, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (26753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [428, 457, 455, 11, 9, 466, 467], ⟨areaIndex (3, 5, 8), true, ((mkRat (97291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [428, 457, 455, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (113357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 471, 464, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 471, 464, 11, 460, 432], ⟨areaIndex (0, 2, 5), true, ((mkRat (4631) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [114, 471, 464, 11, 47, 447, 448], ⟨areaIndex (1, 3, 5), false, ((mkRat (474333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 476, 21, 462, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (164109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 476, 21, 462, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (33139) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [433, 434, 21, 455, 5, 442, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (134059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 459, 448, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (872133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 485, 5, 472], ⟨areaIndex (0, 3, 6), false, ((mkRat (202911) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 451, 44, 38, 5, 460, 444], ⟨areaIndex (0, 2, 9), true, ((mkRat (155037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 451, 44, 38, 472, 11, 473], ⟨areaIndex (0, 5, 9), false, ((mkRat (257111) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 451, 44, 38, 39, 457, 458], ⟨areaIndex (5, 6, 9), true, ((mkRat (25109) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 481, 480], ⟨areaIndex (0, 1, 2), true, ((mkRat (351161) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [486, 474, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (114113) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [452, 481, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (73851) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 483, 455], ⟨areaIndex (0, 3, 5), true, ((mkRat (361217) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [468, 11, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (45149) 125000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [455, 21, 490], ⟨areaIndex (0, 5, 9), true, ((mkRat (37193) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [485, 24, 453], ⟨areaIndex (1, 2, 3), true, ((mkRat (13267) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [485, 35, 39], ⟨areaIndex (2, 3, 5), true, ((mkRat (320059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [11, 4, 1, 496, 114], ⟨areaIndex (0, 1, 5), true, ((mkRat (10997) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 495, 493, 9, 51], ⟨areaIndex (0, 2, 8), true, ((mkRat (292467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [493, 496, 488, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (148221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [497, 27, 23, 447, 482], ⟨areaIndex (1, 2, 4), true, ((mkRat (13759) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [466, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (136877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [38, 4, 477, 72, 114], ⟨areaIndex (1, 3, 9), true, ((mkRat (10249) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 453, 11, 484], ⟨areaIndex (1, 3, 5), true, ((mkRat (198087) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [32, 15, 490, 1, 474, 11, 484], ⟨areaIndex (1, 5, 9), true, ((mkRat (43981) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [466, 21, 44, 462, 38, 20, 487], ⟨areaIndex (4, 8, 9), true, ((mkRat (21441) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [502, 496, 27, 488, 23, 15, 486], ⟨areaIndex (2, 4, 5), true, ((mkRat (12809) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [505, 21, 39, 4, 32, 72, 489], ⟨areaIndex (1, 3, 6), true, ((mkRat (3086) 15625))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [469, 21, 457, 72, 39, 15, 489], ⟨areaIndex (3, 4, 6), true, ((mkRat (212849) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [494, 24, 39, 491, 483, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (10413) 100000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 479, 465, 39, 21, 478, 472], ⟨areaIndex (6, 8, 9), true, ((mkRat (2969) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [503, 511, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (100917) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [466, 511, 495, 39, 9, 513, 51], ⟨areaIndex (5, 6, 8), true, ((mkRat (142121) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 507, 503, 465, 1, 44, 51], ⟨areaIndex (1, 8, 9), true, ((mkRat (37409) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [508, 501, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (369311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [39, 483, 511], ⟨areaIndex (0, 3, 5), true, ((mkRat (361239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [513, 11, 511], ⟨areaIndex (0, 4, 6), true, ((mkRat (298047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [475, 518, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (701069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [511, 21, 490], ⟨areaIndex (0, 5, 9), true, ((mkRat (148783) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [20, 21, 512], ⟨areaIndex (0, 8, 9), true, ((mkRat (7619) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 507], ⟨areaIndex (3, 4, 8), true, ((mkRat (44691) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 512], ⟨areaIndex (3, 6, 8), true, ((mkRat (7619) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [492, 32, 511, 499, 8, 503, 510], ⟨areaIndex (3, 4, 5), true, ((mkRat (265943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [492, 32, 511, 499, 519, 29, 475], ⟨areaIndex (4, 5, 7), true, ((mkRat (233941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [492, 32, 511, 499, 15, 477, 476], ⟨areaIndex (4, 5, 9), true, ((mkRat (5589) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [51, 524, 11, 517, 51], ⟨areaIndex (0, 3, 5), false, ((mkRat (316061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [51, 524, 11, 517, 9, 55], ⟨areaIndex (0, 5, 8), false, ((mkRat (453329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [527, 39, 511, 483, 4, 504, 506], ⟨areaIndex (1, 6, 9), true, ((mkRat (208579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [527, 39, 511, 483, 519, 36, 525], ⟨areaIndex (4, 6, 7), true, ((mkRat (310089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [527, 39, 511, 483, 15, 38, 526], ⟨areaIndex (4, 6, 9), true, ((mkRat (53829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [484, 513, 511, 11, 9, 522, 523], ⟨areaIndex (3, 5, 8), true, ((mkRat (194603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [484, 513, 511, 11, 72, 38, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (113359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [114, 526, 520, 11, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [114, 526, 520, 11, 516, 488], ⟨areaIndex (0, 2, 5), true, ((mkRat (148251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [114, 526, 520, 11, 47, 503, 504], ⟨areaIndex (1, 3, 5), false, ((mkRat (94857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [114, 531, 21, 518, 8, 72], ⟨areaIndex (0, 3, 6), true, ((mkRat (32823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [114, 531, 21, 518, 114], ⟨areaIndex (0, 4, 6), false, ((mkRat (132553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [489, 490, 21, 511, 5, 498, 34], ⟨areaIndex (2, 3, 6), true, ((mkRat (8379) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 44, 515, 504, 47, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (218033) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [60, 39, 35, 539, 5, 527], ⟨areaIndex (0, 3, 6), false, ((mkRat (25363) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [61, 507, 44, 38, 5, 516, 500], ⟨areaIndex (0, 2, 9), true, ((mkRat (77533) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [61, 507, 44, 38, 527, 11, 528], ⟨areaIndex (0, 5, 9), false, ((mkRat (128551) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [61, 507, 44, 38, 39, 513, 514], ⟨areaIndex (5, 6, 9), true, ((mkRat (2511) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 535, 534], ⟨areaIndex (0, 1, 2), true, ((mkRat (43903) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [540, 529, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (570553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [508, 535, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (369341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [39, 537, 511], ⟨areaIndex (0, 3, 5), true, ((mkRat (72249) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [511, 21, 544], ⟨areaIndex (0, 5, 9), true, ((mkRat (29757) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [539, 24, 509], ⟨areaIndex (1, 2, 3), true, ((mkRat (53071) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [547, 549, 542, 11, 114], ⟨areaIndex (0, 2, 5), true, ((mkRat (74133) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [550, 27, 23, 503, 536], ⟨areaIndex (1, 2, 4), true, ((mkRat (11009) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [522, 1, 30, 8, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (136883) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [39, 1, 32, 8, 509, 11, 538], ⟨areaIndex (1, 3, 5), true, ((mkRat (39619) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [522, 21, 44, 518, 38, 20, 541], ⟨areaIndex (4, 8, 9), true, ((mkRat (5361) 31250))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [552, 549, 27, 542, 23, 15, 540], ⟨areaIndex (2, 4, 5), true, ((mkRat (64051) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [554, 21, 39, 4, 32, 72, 543], ⟨areaIndex (1, 3, 6), true, ((mkRat (24689) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [548, 24, 39, 545, 537, 23, 58], ⟨areaIndex (0, 5, 6), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [20, 533, 521, 39, 21, 532, 527], ⟨areaIndex (6, 8, 9), true, ((mkRat (14847) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [553, 558, 8, 32, 1, 39, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (100919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 546, 558], ⟨areaIndex (0, 1, 5), false, ((mkRat (373411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [556, 551, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (46171) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [560, 11, 558], ⟨areaIndex (0, 4, 6), true, ((mkRat (298061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [530, 563, 19], ⟨areaIndex (0, 4, 7), true, ((mkRat (14023) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [558, 21, 544], ⟨areaIndex (0, 5, 9), true, ((mkRat (148791) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [539, 24, 557], ⟨areaIndex (1, 2, 3), true, ((mkRat (6634) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 555], ⟨areaIndex (3, 4, 8), true, ((mkRat (22347) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 559], ⟨areaIndex (3, 6, 8), true, ((mkRat (38097) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 562 (0, 2, 4) true, [((mkRat (-46171) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 564 (0, 4, 7) false, [((mkRat (-14023) 20000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 566 (1, 2, 3) true, [((mkRat (-6634) 15625), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 567 (3, 4, 8) false, [((mkRat (-84847) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 561 (0, 1, 5) false, [((mkRat (373411) 1000000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 555 (4, 8, 9) false, [((mkRat (-5361) 31250), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 565 (0, 5, 9) false, [((mkRat (-148791) 500000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 19 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 563 (0, 4, 6) false, [((mkRat (-298061) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 568 (3, 6, 8) false, [((mkRat (-38097) 125000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 554 (1, 3, 5) false, [((mkRat (-39619) 200000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 557 (1, 3, 6) false, [((mkRat (-24689) 125000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 46 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 43 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 4 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 15 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (46171) 125000))⟩,
    ⟨1, 8, true, ((mkRat (741359) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (481463) 500000))⟩,
    ⟨3, 10, true, ((mkRat (488559) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (237197) 500000))⟩,
    ⟨5, 13, false, ((mkRat (782483) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (383539) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (228957) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (159677) 500000))⟩,
    ⟨9, 6, false, ((mkRat (322717) 500000))⟩,
    ⟨10, 5, false, ((mkRat (362651) 500000))⟩,
    ⟨11, 7, false, ((mkRat (611649) 1000000))⟩,
    ⟨12, 2, true, ((mkRat (4829) 50000))⟩,
    ⟨13, 11, true, ((mkRat (148237) 200000))⟩,
    ⟨14, 10, false, ((mkRat (176321) 200000))⟩,
    ⟨3, 10, true, ((mkRat (61097) 125000))⟩,
    ⟨15, 9, false, ((mkRat (882071) 1000000))⟩,
    ⟨16, 9, true, ((mkRat (432851) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (881603) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (391231) 500000))⟩,
    ⟨17, 13, true, ((mkRat (63409) 200000))⟩,
    ⟨18, 0, true, ((mkRat (393601) 500000))⟩,
    ⟨19, 4, true, ((mkRat (128669) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (191909) 500000))⟩,
    ⟨7, 7, true, ((mkRat (3613) 15625))⟩,
    ⟨8, 6, true, ((mkRat (63913) 200000))⟩,
    ⟨20, 12, true, ((mkRat (144697) 200000))⟩,
    ⟨9, 6, false, ((mkRat (161249) 250000))⟩,
    ⟨10, 5, false, ((mkRat (90627) 125000))⟩,
    ⟨11, 7, false, ((mkRat (611523) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (200027) 500000))⟩,
    ⟨13, 11, true, ((mkRat (148241) 200000))⟩,
    ⟨1, 8, true, ((mkRat (148281) 200000))⟩,
    ⟨4, 4, false, ((mkRat (474353) 1000000))⟩,
    ⟨16, 9, true, ((mkRat (108227) 250000))⟩,
    ⟨19, 4, true, ((mkRat (25739) 200000))⟩,
    ⟨6, 5, true, ((mkRat (95957) 250000))⟩,
    ⟨7, 7, true, ((mkRat (115671) 500000))⟩,
    ⟨8, 6, true, ((mkRat (12783) 40000))⟩,
    ⟨9, 6, false, ((mkRat (322491) 500000))⟩,
    ⟨10, 5, false, ((mkRat (29) 40))⟩],
    [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]⟩⟩

def bittt_node_rmpppmmmmmpmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (166397) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmmpmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmpmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpmStage0Facts1 : List SFact := bittt_node_rmpppmmmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage0Facts0
theorem bittt_node_rmpppmmmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts0 bittt_node_rmpppmmmmmpmStage0SignData1 = some bittt_node_rmpppmmmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmpmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpmStage0Facts2 : List SFact := bittt_node_rmpppmmmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage0Facts1
theorem bittt_node_rmpppmmmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts1 bittt_node_rmpppmmmmmpmStage0SignData2 = some bittt_node_rmpppmmmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmpmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpmStage0Facts3 : List SFact := bittt_node_rmpppmmmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage0Facts2
theorem bittt_node_rmpppmmmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts2 bittt_node_rmpppmmmmmpmStage0SignData3 = some bittt_node_rmpppmmmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmpmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpmStage0Facts4 : List SFact := bittt_node_rmpppmmmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage0Facts3
theorem bittt_node_rmpppmmmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts3 bittt_node_rmpppmmmmmpmStage0SignData4 = some bittt_node_rmpppmmmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmpmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmmpmStage0Facts5 : List SFact := bittt_node_rmpppmmmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage0Facts4
theorem bittt_node_rmpppmmmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts4 bittt_node_rmpppmmmmmpmStage0SignData5 = some bittt_node_rmpppmmmmmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts0 bittt_node_rmpppmmmmmpmStage0.signs = some bittt_node_rmpppmmmmmpmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmmpmStage0SignData1 ++ (bittt_node_rmpppmmmmmpmStage0SignData2 ++ (bittt_node_rmpppmmmmmpmStage0SignData3 ++ (bittt_node_rmpppmmmmmpmStage0SignData4 ++ (bittt_node_rmpppmmmmmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts0 steps = some bittt_node_rmpppmmmmmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage0Signs4_checked (bittt_node_rmpppmmmmmpmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.area.seeds (56,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Seeds_checked : bittt_node_rmpppmmmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage0Seeds0_checked, bittt_node_rmpppmmmmmpmStage0Seeds1_checked, bittt_node_rmpppmmmmmpmStage0Seeds2_checked, bittt_node_rmpppmmmmmpmStage0Seeds3_checked, bittt_node_rmpppmmmmmpmStage0Seeds4_checked, bittt_node_rmpppmmmmmpmStage0Seeds5_checked, bittt_node_rmpppmmmmmpmStage0Seeds6_checked, bittt_node_rmpppmmmmmpmStage0Seeds7_checked]

def bittt_node_rmpppmmmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (166397) 500000))⟩,
    ⟨29, true, ((mkRat (52145658257) 500000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (739824113) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨59, false, ((mkRat (124750766973) 200000000000))⟩,
    ⟨123, false, ((mkRat (90828040103) 113375000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨235, false, ((mkRat (66328916068639) 113375000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨16, false, ((mkRat (348077) 500000))⟩,
    ⟨39, false, ((mkRat (73843) 125000))⟩,
    ⟨46, false, ((mkRat (66701) 100000))⟩,
    ⟨15, true, ((mkRat (53041) 500000))⟩,
    ⟨28, true, ((mkRat (259147) 1000000))⟩,
    ⟨35, true, ((mkRat (35531) 125000))⟩,
    ⟨36, true, ((mkRat (121787) 1000000))⟩,
    ⟨135, true, ((mkRat (106883) 1000000))⟩,
    ⟨136, true, ((mkRat (52417) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨189, true, ((mkRat (3881) 25000))⟩,
    ⟨489, true, ((mkRat (76589) 500000))⟩,
    ⟨135, true, ((mkRat (9027) 62500))⟩,
    ⟨345, true, ((mkRat (174387) 1000000))⟩,
    ⟨136, true, ((mkRat (154687) 1000000))⟩,
    ⟨346, true, ((mkRat (159153) 1000000))⟩,
    ⟨159, true, ((mkRat (16217) 125000))⟩,
    ⟨169, true, ((mkRat (153137) 1000000))⟩,
    ⟨458, true, ((mkRat (12041) 125000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨568, true, ((mkRat (2423) 20000))⟩,
    ⟨569, true, ((mkRat (23391) 250000))⟩,
    ⟨16, true, ((mkRat (146041) 500000))⟩,
    ⟨16, false, ((mkRat (636017) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨35, true, ((mkRat (307787) 1000000))⟩,
    ⟨46, true, ((mkRat (71071) 250000))⟩,
    ⟨48, true, ((mkRat (35291) 125000))⟩,
    ⟨59, true, ((mkRat (69891) 250000))⟩,
    ⟨348, true, ((mkRat (169589) 500000))⟩,
    ⟨458, true, ((mkRat (7323) 50000))⟩,
    ⟨469, true, ((mkRat (92983) 500000))⟩,
    ⟨345, true, ((mkRat (47097) 200000))⟩,
    ⟨459, true, ((mkRat (39277) 200000))⟩,
    ⟨36, true, ((mkRat (139073) 1000000))⟩,
    ⟨46, false, ((mkRat (1513) 2500))⟩,
    ⟨35, false, ((mkRat (331433) 500000))⟩,
    ⟨58, false, ((mkRat (121807) 250000))⟩,
    ⟨59, false, ((mkRat (55169) 100000))⟩,
    ⟨169, true, ((mkRat (37573) 200000))⟩,
    ⟨469, true, ((mkRat (19901) 100000))⟩,
    ⟨149, true, ((mkRat (51247) 500000))⟩,
    ⟨358, true, ((mkRat (355643) 1000000))⟩,
    ⟨359, true, ((mkRat (6889) 62500))⟩,
    ⟨15, true, ((mkRat (106143) 1000000))⟩,
    ⟨25, true, ((mkRat (120439) 1000000))⟩,
    ⟨36, true, ((mkRat (157711) 1000000))⟩,
    ⟨236, true, ((mkRat (62177) 500000))⟩,
    ⟨19, false, ((mkRat (875057) 1000000))⟩,
    ⟨29, true, ((mkRat (9109) 62500))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨59, false, ((mkRat (108367) 200000))⟩,
    ⟨569, true, ((mkRat (1521) 15625))⟩,
    ⟨12, true, ((mkRat (159791) 500000))⟩,
    ⟨16, false, ((mkRat (37137) 62500))⟩,
    ⟨35, true, ((mkRat (343711) 1000000))⟩,
    ⟨48, true, ((mkRat (16623) 50000))⟩,
    ⟨46, false, ((mkRat (109811) 200000))⟩,
    ⟨59, true, ((mkRat (17709) 62500))⟩,
    ⟨235, true, ((mkRat (155177) 500000))⟩,
    ⟨15, true, ((mkRat (27017) 250000))⟩,
    ⟨28, true, ((mkRat (132081) 500000))⟩,
    ⟨25, true, ((mkRat (128229) 1000000))⟩,
    ⟨36, true, ((mkRat (159951) 1000000))⟩,
    ⟨134, true, ((mkRat (66269) 500000))⟩,
    ⟨139, true, ((mkRat (25249) 250000))⟩,
    ⟨189, true, ((mkRat (160393) 1000000))⟩,
    ⟨135, true, ((mkRat (36781) 200000))⟩,
    ⟨159, true, ((mkRat (8293) 50000))⟩,
    ⟨136, true, ((mkRat (184849) 1000000))⟩,
    ⟨346, true, ((mkRat (195643) 1000000))⟩,
    ⟨56, true, ((mkRat (95567) 1000000))⟩,
    ⟨245, true, ((mkRat (123797) 1000000))⟩,
    ⟨689, true, ((mkRat (13063) 125000))⟩,
    ⟨456, true, ((mkRat (49627) 500000))⟩,
    ⟨568, true, ((mkRat (16671) 125000))⟩,
    ⟨16, true, ((mkRat (59327) 200000))⟩,
    ⟨24, true, ((mkRat (172513) 500000))⟩,
    ⟨35, true, ((mkRat (174259) 500000))⟩,
    ⟨46, true, ((mkRat (287821) 1000000))⟩,
    ⟨59, true, ((mkRat (285911) 1000000))⟩,
    ⟨89, true, ((mkRat (36313) 125000))⟩,
    ⟨138, true, ((mkRat (354389) 1000000))⟩,
    ⟨368, true, ((mkRat (36313) 125000))⟩,
    ⟨458, true, ((mkRat (163641) 1000000))⟩,
    ⟨469, true, ((mkRat (51403) 250000))⟩,
    ⟨345, true, ((mkRat (254439) 1000000))⟩,
    ⟨459, true, ((mkRat (53457) 250000))⟩,
    ⟨35, false, ((mkRat (80489) 125000))⟩,
    ⟨58, false, ((mkRat (94287) 200000))⟩,
    ⟨59, false, ((mkRat (527623) 1000000))⟩,
    ⟨169, true, ((mkRat (40551) 200000))⟩,
    ⟨469, true, ((mkRat (26227) 125000))⟩,
    ⟨39, false, ((mkRat (14481) 25000))⟩,
    ⟨149, true, ((mkRat (10493) 100000))⟩,
    ⟨358, true, ((mkRat (371917) 1000000))⟩,
    ⟨359, true, ((mkRat (112173) 1000000))⟩,
    ⟨15, true, ((mkRat (1693) 15625))⟩,
    ⟨25, true, ((mkRat (133403) 1000000))⟩,
    ⟨345, false, ((mkRat (534451) 1000000))⟩,
    ⟨36, true, ((mkRat (40197) 250000))⟩,
    ⟨46, false, ((mkRat (538249) 1000000))⟩,
    ⟨236, true, ((mkRat (131311) 1000000))⟩,
    ⟨19, false, ((mkRat (437273) 500000))⟩,
    ⟨36, false, ((mkRat (106103) 250000))⟩,
    ⟨29, true, ((mkRat (29597) 200000))⟩,
    ⟨59, false, ((mkRat (262877) 500000))⟩,
    ⟨569, true, ((mkRat (99057) 1000000))⟩,
    ⟨12, true, ((mkRat (66951) 200000))⟩,
    ⟨16, true, ((mkRat (296919) 1000000))⟩,
    ⟨16, false, ((mkRat (578791) 1000000))⟩,
    ⟨24, true, ((mkRat (1751) 5000))⟩,
    ⟨35, true, ((mkRat (69871) 200000))⟩,
    ⟨48, true, ((mkRat (349641) 1000000))⟩,
    ⟨59, true, ((mkRat (35953) 125000))⟩,
    ⟨235, true, ((mkRat (317311) 1000000))⟩,
    ⟨15, true, ((mkRat (54271) 500000))⟩,
    ⟨28, true, ((mkRat (277959) 1000000))⟩,
    ⟨25, true, ((mkRat (136137) 1000000))⟩,
    ⟨139, true, ((mkRat (101573) 1000000))⟩,
    ⟨489, true, ((mkRat (158067) 1000000))⟩,
    ⟨135, true, ((mkRat (192809) 1000000))⟩,
    ⟨159, true, ((mkRat (86029) 500000))⟩,
    ⟨189, true, ((mkRat (10311) 62500))⟩,
    ⟨136, true, ((mkRat (96039) 500000))⟩,
    ⟨346, true, ((mkRat (205347) 1000000))⟩,
    ⟨56, true, ((mkRat (613) 6250))⟩,
    ⟨245, true, ((mkRat (31373) 250000))⟩,
    ⟨689, true, ((mkRat (55937) 500000))⟩,
    ⟨456, true, ((mkRat (99587) 1000000))⟩,
    ⟨568, true, ((mkRat (136073) 1000000))⟩,
    ⟨16, true, ((mkRat (149811) 500000))⟩,
    ⟨24, true, ((mkRat (354629) 1000000))⟩,
    ⟨35, true, ((mkRat (87967) 250000))⟩,
    ⟨46, true, ((mkRat (290667) 1000000))⟩,
    ⟨59, true, ((mkRat (290137) 1000000))⟩,
    ⟨89, true, ((mkRat (148937) 500000))⟩,
    ⟨138, true, ((mkRat (359549) 1000000))⟩,
    ⟨348, true, ((mkRat (344067) 1000000))⟩,
    ⟨368, true, ((mkRat (148937) 500000))⟩,
    ⟨458, true, ((mkRat (84867) 500000))⟩,
    ⟨469, true, ((mkRat (210357) 1000000))⟩,
    ⟨345, true, ((mkRat (129777) 500000))⟩,
    ⟨459, true, ((mkRat (27419) 125000))⟩,
    ⟨35, false, ((mkRat (638797) 1000000))⟩,
    ⟨58, false, ((mkRat (467173) 1000000))⟩,
    ⟨59, false, ((mkRat (523283) 1000000))⟩,
    ⟨169, true, ((mkRat (205563) 1000000))⟩,
    ⟨469, true, ((mkRat (2123) 10000))⟩,
    ⟨39, false, ((mkRat (57187) 100000))⟩,
    ⟨149, true, ((mkRat (105233) 1000000))⟩,
    ⟨358, true, ((mkRat (189791) 500000))⟩,
    ⟨359, true, ((mkRat (112623) 1000000))⟩,
    ⟨15, true, ((mkRat (5441) 50000))⟩,
    ⟨25, true, ((mkRat (138697) 1000000))⟩,
    ⟨36, true, ((mkRat (80731) 500000))⟩,
    ⟨46, false, ((mkRat (107153) 200000))⟩,
    ⟨236, true, ((mkRat (26573) 200000))⟩,
    ⟨19, false, ((mkRat (174893) 200000))⟩,
    ⟨36, false, ((mkRat (420923) 1000000))⟩,
    ⟨29, true, ((mkRat (6041) 40000))⟩,
    ⟨59, false, ((mkRat (104283) 200000))⟩,
    ⟨569, true, ((mkRat (24863) 250000))⟩,
    ⟨12, true, ((mkRat (340517) 1000000))⟩,
    ⟨16, true, ((mkRat (2999) 10000))⟩,
    ⟨16, false, ((mkRat (287951) 500000))⟩,
    ⟨24, true, ((mkRat (357189) 1000000))⟩,
    ⟨35, true, ((mkRat (176271) 500000))⟩,
    ⟨48, true, ((mkRat (177867) 500000))⟩,
    ⟨59, true, ((mkRat (72633) 250000))⟩,
    ⟨235, true, ((mkRat (63773) 200000))⟩,
    ⟨15, true, ((mkRat (108863) 1000000))⟩,
    ⟨28, true, ((mkRat (283423) 1000000))⟩,
    ⟨25, true, ((mkRat (35021) 250000))⟩,
    ⟨134, true, ((mkRat (133089) 1000000))⟩,
    ⟨139, true, ((mkRat (25411) 250000))⟩,
    ⟨489, true, ((mkRat (80651) 500000))⟩,
    ⟨135, true, ((mkRat (194957) 1000000))⟩,
    ⟨159, true, ((mkRat (43353) 250000))⟩,
    ⟨189, true, ((mkRat (84079) 500000))⟩,
    ⟨136, true, ((mkRat (194059) 1000000))⟩,
    ⟨346, true, ((mkRat (6503) 31250))⟩,
    ⟨56, true, ((mkRat (49599) 500000))⟩,
    ⟨245, true, ((mkRat (126237) 1000000))⟩,
    ⟨689, true, ((mkRat (7189) 62500))⟩,
    ⟨456, true, ((mkRat (9979) 100000))⟩,
    ⟨568, true, ((mkRat (68829) 500000))⟩,
    ⟨24, true, ((mkRat (359321) 1000000))⟩,
    ⟨35, true, ((mkRat (17683) 50000))⟩,
    ⟨46, true, ((mkRat (72997) 250000))⟩,
    ⟨59, true, ((mkRat (5833) 20000))⟩,
    ⟨89, true, ((mkRat (9407) 31250))⟩,
    ⟨348, true, ((mkRat (173651) 500000))⟩,
    ⟨368, true, ((mkRat (9407) 31250))⟩,
    ⟨458, true, ((mkRat (34381) 200000))⟩,
    ⟨345, true, ((mkRat (261109) 1000000))⟩,
    ⟨459, true, ((mkRat (220549) 1000000))⟩,
    ⟨35, false, ((mkRat (318621) 500000))⟩,
    ⟨58, false, ((mkRat (465877) 1000000))⟩,
    ⟨169, true, ((mkRat (206277) 1000000))⟩,
    ⟨469, true, ((mkRat (53257) 250000))⟩,
    ⟨39, false, ((mkRat (7109) 12500))⟩,
    ⟨149, true, ((mkRat (52767) 500000))⟩,
    ⟨358, true, ((mkRat (382787) 1000000))⟩,
    ⟨359, true, ((mkRat (56377) 500000))⟩,
    ⟨15, true, ((mkRat (108987) 1000000))⟩,
    ⟨25, true, ((mkRat (70649) 500000))⟩,
    ⟨36, true, ((mkRat (80887) 500000))⟩,
    ⟨46, false, ((mkRat (535037) 1000000))⟩,
    ⟨236, true, ((mkRat (26657) 200000))⟩,
    ⟨19, false, ((mkRat (174891) 200000))⟩,
    ⟨29, true, ((mkRat (30469) 200000))⟩,
    ⟨59, false, ((mkRat (104019) 200000))⟩,
    ⟨569, true, ((mkRat (24921) 250000))⟩,
    ⟨12, true, ((mkRat (68657) 200000))⟩,
    ⟨16, false, ((mkRat (287589) 500000))⟩,
    ⟨24, true, ((mkRat (72107) 200000))⟩,
    ⟨35, true, ((mkRat (88493) 250000))⟩,
    ⟨48, true, ((mkRat (71581) 200000))⟩,
    ⟨59, true, ((mkRat (145941) 500000))⟩,
    ⟨235, true, ((mkRat (63857) 200000))⟩,
    ⟨15, true, ((mkRat (109013) 1000000))⟩,
    ⟨28, true, ((mkRat (285969) 1000000))⟩,
    ⟨25, true, ((mkRat (35491) 250000))⟩,
    ⟨134, true, ((mkRat (133453) 1000000))⟩,
    ⟨139, true, ((mkRat (25429) 250000))⟩,
    ⟨189, true, ((mkRat (42717) 250000))⟩,
    ⟨489, true, ((mkRat (162711) 1000000))⟩,
    ⟨135, true, ((mkRat (195567) 1000000))⟩,
    ⟨159, true, ((mkRat (43453) 250000))⟩,
    ⟨136, true, ((mkRat (194661) 1000000))⟩,
    ⟨346, true, ((mkRat (10449) 50000))⟩,
    ⟨56, true, ((mkRat (99721) 1000000))⟩,
    ⟨245, true, ((mkRat (63289) 500000))⟩,
    ⟨689, true, ((mkRat (116251) 1000000))⟩,
    ⟨456, true, ((mkRat (12487) 125000))⟩,
    ⟨568, true, ((mkRat (138443) 1000000))⟩,
    ⟨24, true, ((mkRat (180771) 500000))⟩,
    ⟨35, true, ((mkRat (70899) 200000))⟩,
    ⟨46, true, ((mkRat (292617) 1000000))⟩,
    ⟨59, true, ((mkRat (58481) 200000))⟩,
    ⟨89, true, ((mkRat (302251) 1000000))⟩,
    ⟨348, true, ((mkRat (348711) 1000000))⟩,
    ⟨368, true, ((mkRat (302251) 1000000))⟩,
    ⟨458, true, ((mkRat (86341) 500000))⟩,
    ⟨345, true, ((mkRat (130847) 500000))⟩,
    ⟨459, true, ((mkRat (44211) 200000))⟩,
    ⟨35, false, ((mkRat (636657) 1000000))⟩,
    ⟨58, false, ((mkRat (46539) 100000))⟩,
    ⟨169, true, ((mkRat (206553) 1000000))⟩,
    ⟨469, true, ((mkRat (21333) 100000))⟩,
    ⟨39, false, ((mkRat (567493) 1000000))⟩,
    ⟨149, true, ((mkRat (1057) 10000))⟩,
    ⟨358, true, ((mkRat (384053) 1000000))⟩,
    ⟨359, true, ((mkRat (56401) 500000))⟩,
    ⟨15, true, ((mkRat (10907) 100000))⟩,
    ⟨25, true, ((mkRat (142539) 1000000))⟩,
    ⟨36, true, ((mkRat (161923) 1000000))⟩,
    ⟨46, false, ((mkRat (106947) 200000))⟩,
    ⟨236, true, ((mkRat (66731) 500000))⟩,
    ⟨19, false, ((mkRat (218611) 250000))⟩,
    ⟨29, true, ((mkRat (38241) 250000))⟩,
    ⟨59, false, ((mkRat (519599) 1000000))⟩,
    ⟨569, true, ((mkRat (499) 5000))⟩,
    ⟨12, true, ((mkRat (344609) 1000000))⟩,
    ⟨16, false, ((mkRat (574891) 1000000))⟩,
    ⟨24, true, ((mkRat (362117) 1000000))⟩,
    ⟨35, true, ((mkRat (88661) 250000))⟩,
    ⟨48, true, ((mkRat (179341) 500000))⟩,
    ⟨59, true, ((mkRat (292521) 1000000))⟩,
    ⟨235, true, ((mkRat (159731) 500000))⟩,
    ⟨15, true, ((mkRat (109083) 1000000))⟩,
    ⟨28, true, ((mkRat (5743) 20000))⟩,
    ⟨25, true, ((mkRat (142857) 1000000))⟩,
    ⟨134, true, ((mkRat (33403) 250000))⟩,
    ⟨139, true, ((mkRat (20351) 200000))⟩,
    ⟨189, true, ((mkRat (34449) 200000))⟩,
    ⟨489, true, ((mkRat (2551) 15625))⟩,
    ⟨135, true, ((mkRat (97891) 500000))⟩,
    ⟨159, true, ((mkRat (173979) 1000000))⟩,
    ⟨136, true, ((mkRat (38977) 200000))⟩,
    ⟨346, true, ((mkRat (52331) 250000))⟩,
    ⟨56, true, ((mkRat (9997) 100000))⟩,
    ⟨245, true, ((mkRat (7921) 62500))⟩,
    ⟨689, true, ((mkRat (116729) 1000000))⟩,
    ⟨456, true, ((mkRat (19989) 200000))⟩,
    ⟨568, true, ((mkRat (6939) 50000))⟩,
    ⟨24, true, ((mkRat (362593) 1000000))⟩,
    ⟨35, true, ((mkRat (354893) 1000000))⟩,
    ⟨46, true, ((mkRat (58583) 200000))⟩,
    ⟨59, true, ((mkRat (29277) 100000))⟩,
    ⟨89, true, ((mkRat (302729) 1000000))⟩,
    ⟨348, true, ((mkRat (21829) 62500))⟩,
    ⟨368, true, ((mkRat (302729) 1000000))⟩,
    ⟨458, true, ((mkRat (172969) 1000000))⟩,
    ⟨345, true, ((mkRat (52387) 200000))⟩,
    ⟨459, true, ((mkRat (221291) 1000000))⟩,
    ⟨35, false, ((mkRat (9944) 15625))⟩,
    ⟨58, false, ((mkRat (465189) 1000000))⟩,
    ⟨169, true, ((mkRat (51669) 250000))⟩,
    ⟨469, true, ((mkRat (42693) 200000))⟩,
    ⟨39, false, ((mkRat (113403) 200000))⟩,
    ⟨149, true, ((mkRat (10577) 100000))⟩,
    ⟨358, true, ((mkRat (384559) 1000000))⟩,
    ⟨359, true, ((mkRat (112823) 1000000))⟩,
    ⟨15, true, ((mkRat (109111) 1000000))⟩,
    ⟨25, true, ((mkRat (14313) 100000))⟩,
    ⟨36, true, ((mkRat (80997) 500000))⟩,
    ⟨46, false, ((mkRat (2673) 5000))⟩,
    ⟨236, true, ((mkRat (133533) 1000000))⟩,
    ⟨19, false, ((mkRat (874439) 1000000))⟩,
    ⟨29, true, ((mkRat (76627) 500000))⟩,
    ⟨59, false, ((mkRat (103879) 200000))⟩,
    ⟨569, true, ((mkRat (1997) 20000))⟩,
    ⟨12, true, ((mkRat (345241) 1000000))⟩,
    ⟨16, false, ((mkRat (574763) 1000000))⟩,
    ⟨24, true, ((mkRat (181433) 500000))⟩,
    ⟨35, true, ((mkRat (88741) 250000))⟩,
    ⟨48, true, ((mkRat (358969) 1000000))⟩,
    ⟨59, true, ((mkRat (14641) 50000))⟩,
    ⟨235, true, ((mkRat (319533) 1000000))⟩,
    ⟨15, true, ((mkRat (27279) 250000))⟩,
    ⟨28, true, ((mkRat (287701) 1000000))⟩,
    ⟨25, true, ((mkRat (143279) 1000000))⟩,
    ⟨134, true, ((mkRat (66837) 500000))⟩,
    ⟨139, true, ((mkRat (101771) 1000000))⟩,
    ⟨189, true, ((mkRat (86393) 500000))⟩,
    ⟨489, true, ((mkRat (4087) 25000))⟩,
    ⟨135, true, ((mkRat (19587) 100000))⟩,
    ⟨159, true, ((mkRat (174053) 1000000))⟩,
    ⟨136, true, ((mkRat (97489) 500000))⟩,
    ⟨346, true, ((mkRat (209469) 1000000))⟩,
    ⟨56, true, ((mkRat (100089) 1000000))⟩,
    ⟨245, true, ((mkRat (15851) 125000))⟩,
    ⟨689, true, ((mkRat (2923) 25000))⟩,
    ⟨456, true, ((mkRat (99967) 1000000))⟩,
    ⟨568, true, ((mkRat (3473) 25000))⟩,
    ⟨24, true, ((mkRat (363087) 1000000))⟩,
    ⟨35, true, ((mkRat (355083) 1000000))⟩,
    ⟨46, true, ((mkRat (4579) 15625))⟩,
    ⟨59, true, ((mkRat (292939) 1000000))⟩,
    ⟨89, true, ((mkRat (7573) 25000))⟩,
    ⟨348, true, ((mkRat (8737) 25000))⟩,
    ⟨368, true, ((mkRat (7573) 25000))⟩,
    ⟨458, true, ((mkRat (173081) 1000000))⟩,
    ⟨345, true, ((mkRat (65509) 250000))⟩,
    ⟨459, true, ((mkRat (110697) 500000))⟩,
    ⟨35, false, ((mkRat (127263) 200000))⟩,
    ⟨58, false, ((mkRat (93021) 200000))⟩,
    ⟨169, true, ((mkRat (206729) 1000000))⟩,
    ⟨469, true, ((mkRat (8541) 40000))⟩,
    ⟨39, false, ((mkRat (70853) 125000))⟩,
    ⟨149, true, ((mkRat (105797) 1000000))⟩,
    ⟨358, true, ((mkRat (192383) 500000))⟩,
    ⟨359, true, ((mkRat (1763) 15625))⟩,
    ⟨15, true, ((mkRat (109129) 1000000))⟩,
    ⟨25, true, ((mkRat (143407) 1000000))⟩,
    ⟨36, true, ((mkRat (162027) 1000000))⟩,
    ⟨46, false, ((mkRat (26727) 50000))⟩,
    ⟨236, true, ((mkRat (133561) 1000000))⟩,
    ⟨19, false, ((mkRat (874437) 1000000))⟩,
    ⟨29, true, ((mkRat (15339) 100000))⟩,
    ⟨59, false, ((mkRat (519309) 1000000))⟩,
    ⟨569, true, ((mkRat (99871) 1000000))⟩,
    ⟨12, true, ((mkRat (5399) 15625))⟩,
    ⟨16, false, ((mkRat (143677) 250000))⟩,
    ⟨24, true, ((mkRat (72643) 200000))⟩,
    ⟨35, true, ((mkRat (88779) 250000))⟩,
    ⟨48, true, ((mkRat (359081) 1000000))⟩,
    ⟨59, true, ((mkRat (1831) 6250))⟩,
    ⟨235, true, ((mkRat (319561) 1000000))⟩,
    ⟨15, true, ((mkRat (27283) 250000))⟩,
    ⟨28, true, ((mkRat (71989) 250000))⟩,
    ⟨25, true, ((mkRat (35869) 250000))⟩,
    ⟨134, true, ((mkRat (66849) 500000))⟩,
    ⟨139, true, ((mkRat (50889) 500000))⟩,
    ⟨189, true, ((mkRat (86499) 500000))⟩,
    ⟨489, true, ((mkRat (81783) 500000))⟩,
    ⟨135, true, ((mkRat (195909) 1000000))⟩,
    ⟨159, true, ((mkRat (34817) 200000))⟩,
    ⟨136, true, ((mkRat (195017) 1000000))⟩,
    ⟨346, true, ((mkRat (20953) 100000))⟩,
    ⟨56, true, ((mkRat (20029) 200000))⟩,
    ⟨245, true, ((mkRat (3171) 25000))⟩,
    ⟨689, true, ((mkRat (58499) 500000))⟩,
    ⟨456, true, ((mkRat (99977) 1000000))⟩,
    ⟨568, true, ((mkRat (138979) 1000000))⟩,
    ⟨24, true, ((mkRat (90829) 250000))⟩,
    ⟨35, true, ((mkRat (88793) 250000))⟩,
    ⟨46, true, ((mkRat (146561) 500000))⟩,
    ⟨59, true, ((mkRat (36627) 125000))⟩,
    ⟨89, true, ((mkRat (151499) 500000))⟩,
    ⟨348, true, ((mkRat (174783) 500000))⟩,
    ⟨368, true, ((mkRat (151499) 500000))⟩,
    ⟨458, true, ((mkRat (173127) 1000000))⟩,
    ⟨345, true, ((mkRat (131039) 500000))⟩,
    ⟨459, true, ((mkRat (221437) 1000000))⟩,
    ⟨35, false, ((mkRat (636273) 1000000))⟩,
    ⟨58, false, ((mkRat (46507) 100000))⟩,
    ⟨169, true, ((mkRat (6461) 31250))⟩,
    ⟨469, true, ((mkRat (4271) 20000))⟩,
    ⟨39, false, ((mkRat (283373) 500000))⟩,
    ⟨149, true, ((mkRat (6613) 62500))⟩,
    ⟨358, true, ((mkRat (96213) 250000))⟩,
    ⟨359, true, ((mkRat (112837) 1000000))⟩,
    ⟨15, true, ((mkRat (54569) 500000))⟩,
    ⟨25, true, ((mkRat (28707) 200000))⟩,
    ⟨36, true, ((mkRat (162043) 1000000))⟩,
    ⟨46, false, ((mkRat (106903) 200000))⟩,
    ⟨236, true, ((mkRat (133573) 1000000))⟩,
    ⟨19, false, ((mkRat (218609) 250000))⟩,
    ⟨29, true, ((mkRat (153453) 1000000))⟩,
    ⟨59, false, ((mkRat (519273) 1000000))⟩,
    ⟨569, true, ((mkRat (2497) 25000))⟩,
    ⟨12, true, ((mkRat (345673) 1000000))⟩,
    ⟨16, false, ((mkRat (143671) 250000))⟩,
    ⟨24, true, ((mkRat (2907) 8000))⟩,
    ⟨35, true, ((mkRat (88797) 250000))⟩,
    ⟨48, true, ((mkRat (359127) 1000000))⟩,
    ⟨59, true, ((mkRat (11721) 40000))⟩,
    ⟨235, true, ((mkRat (319573) 1000000))⟩,
    ⟨15, true, ((mkRat (109139) 1000000))⟩,
    ⟨28, true, ((mkRat (36009) 125000))⟩,
    ⟨25, true, ((mkRat (71783) 500000))⟩,
    ⟨134, true, ((mkRat (33427) 250000))⟩,
    ⟨139, true, ((mkRat (5089) 50000))⟩,
    ⟨189, true, ((mkRat (173083) 1000000))⟩,
    ⟨489, true, ((mkRat (81801) 500000))⟩,
    ⟨135, true, ((mkRat (7837) 40000))⟩,
    ⟨159, true, ((mkRat (174099) 1000000))⟩,
    ⟨136, true, ((mkRat (195033) 1000000))⟩,
    ⟨346, true, ((mkRat (52389) 250000))⟩,
    ⟨56, true, ((mkRat (100171) 1000000))⟩,
    ⟨245, true, ((mkRat (25371) 200000))⟩,
    ⟨689, true, ((mkRat (117031) 1000000))⟩,
    ⟨456, true, ((mkRat (99981) 1000000))⟩,
    ⟨568, true, ((mkRat (34751) 250000))⟩,
    ⟨24, true, ((mkRat (363421) 1000000))⟩,
    ⟨35, true, ((mkRat (177607) 500000))⟩,
    ⟨46, true, ((mkRat (9161) 31250))⟩,
    ⟨59, true, ((mkRat (293051) 1000000))⟩,
    ⟨89, true, ((mkRat (303031) 1000000))⟩,
    ⟨348, true, ((mkRat (174801) 500000))⟩,
    ⟨368, true, ((mkRat (303031) 1000000))⟩,
    ⟨458, true, ((mkRat (86573) 500000))⟩,
    ⟨345, true, ((mkRat (52419) 200000))⟩,
    ⟨459, true, ((mkRat (44291) 200000))⟩,
    ⟨35, false, ((mkRat (19883) 31250))⟩,
    ⟨58, false, ((mkRat (14533) 31250))⟩,
    ⟨169, true, ((mkRat (206761) 1000000))⟩,
    ⟨469, true, ((mkRat (213561) 1000000))⟩,
    ⟨39, false, ((mkRat (566713) 1000000))⟩,
    ⟨149, true, ((mkRat (105813) 1000000))⟩,
    ⟨358, true, ((mkRat (384889) 1000000))⟩,
    ⟨359, true, ((mkRat (56419) 500000))⟩,
    ⟨15, true, ((mkRat (54571) 500000))⟩,
    ⟨25, true, ((mkRat (71797) 500000))⟩,
    ⟨36, true, ((mkRat (3241) 20000))⟩,
    ⟨46, false, ((mkRat (66813) 125000))⟩,
    ⟨367, true, ((mkRat (25827) 200000))⟩,
    ⟨236, true, ((mkRat (66789) 500000))⟩,
    ⟨19, false, ((mkRat (174887) 200000))⟩,
    ⟨29, true, ((mkRat (76741) 500000))⟩,
    ⟨59, false, ((mkRat (519259) 1000000))⟩,
    ⟨569, true, ((mkRat (24971) 250000))⟩,
    ⟨12, true, ((mkRat (43217) 125000))⟩,
    ⟨16, false, ((mkRat (287337) 500000))⟩,
    ⟨24, true, ((mkRat (363449) 1000000))⟩,
    ⟨35, true, ((mkRat (355221) 1000000))⟩,
    ⟨48, true, ((mkRat (179573) 500000))⟩,
    ⟨59, true, ((mkRat (58611) 200000))⟩,
    ⟨235, true, ((mkRat (159789) 500000))⟩,
    ⟨25, true, ((mkRat (17951) 125000))⟩,
    ⟨134, true, ((mkRat (8357) 62500))⟩,
    ⟨489, true, ((mkRat (163617) 1000000))⟩,
    ⟨135, true, ((mkRat (195931) 1000000))⟩,
    ⟨136, true, ((mkRat (1219) 6250))⟩,
    ⟨346, true, ((mkRat (104783) 500000))⟩,
    ⟨56, true, ((mkRat (100183) 1000000))⟩,
    ⟨245, true, ((mkRat (63431) 500000))⟩,
    ⟨689, true, ((mkRat (29261) 250000))⟩,
    ⟨456, true, ((mkRat (99983) 1000000))⟩,
    ⟨15, false, ((mkRat (381491) 1000000))⟩,
    ⟨24, true, ((mkRat (36347) 100000))⟩,
    ⟨35, true, ((mkRat (355233) 1000000))⟩,
    ⟨46, true, ((mkRat (146583) 500000))⟩,
    ⟨59, true, ((mkRat (293067) 1000000))⟩,
    ⟨123, true, ((mkRat (210809) 500000))⟩,
    ⟨348, true, ((mkRat (349617) 1000000))⟩,
    ⟨368, true, ((mkRat (75761) 250000))⟩,
    ⟨457, true, ((mkRat (115527) 500000))⟩,
    ⟨345, true, ((mkRat (131051) 500000))⟩,
    ⟨459, true, ((mkRat (221463) 1000000))⟩,
    ⟨35, false, ((mkRat (636249) 1000000))⟩,
    ⟨467, true, ((mkRat (306271) 1000000))⟩,
    ⟨469, true, ((mkRat (106783) 500000))⟩,
    ⟨358, true, ((mkRat (48113) 125000))⟩,
    ⟨46, false, ((mkRat (534499) 1000000))⟩]
theorem bittt_node_rmpppmmmmmpmStage0Records_eq : bittt_node_rmpppmmmmmpmStage0Records = bittt_node_rmpppmmmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpmStage0Area0_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area1_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area2_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area3_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area4_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area5_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area6_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area7_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area8_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area9_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area10_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area11_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area12_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area13_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area14_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area15_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area16_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area17_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area18_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area19_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area20_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area21_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area22_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area23_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area24_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area25_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area26_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area27_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area28_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area29_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area30_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area31_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area32_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area33_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area34_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area35_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area36_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area37_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area38_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area39_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area40_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area41_checked :
    bittt_node_rmpppmmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records (492,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Area_checked :
    bittt_node_rmpppmmmmmpmStage0.area.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 8)] bittt_node_rmpppmmmmmpmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage0Area0_checked, bittt_node_rmpppmmmmmpmStage0Area1_checked, bittt_node_rmpppmmmmmpmStage0Area2_checked, bittt_node_rmpppmmmmmpmStage0Area3_checked, bittt_node_rmpppmmmmmpmStage0Area4_checked, bittt_node_rmpppmmmmmpmStage0Area5_checked, bittt_node_rmpppmmmmmpmStage0Area6_checked, bittt_node_rmpppmmmmmpmStage0Area7_checked, bittt_node_rmpppmmmmmpmStage0Area8_checked, bittt_node_rmpppmmmmmpmStage0Area9_checked, bittt_node_rmpppmmmmmpmStage0Area10_checked, bittt_node_rmpppmmmmmpmStage0Area11_checked, bittt_node_rmpppmmmmmpmStage0Area12_checked, bittt_node_rmpppmmmmmpmStage0Area13_checked, bittt_node_rmpppmmmmmpmStage0Area14_checked, bittt_node_rmpppmmmmmpmStage0Area15_checked, bittt_node_rmpppmmmmmpmStage0Area16_checked, bittt_node_rmpppmmmmmpmStage0Area17_checked, bittt_node_rmpppmmmmmpmStage0Area18_checked, bittt_node_rmpppmmmmmpmStage0Area19_checked, bittt_node_rmpppmmmmmpmStage0Area20_checked, bittt_node_rmpppmmmmmpmStage0Area21_checked, bittt_node_rmpppmmmmmpmStage0Area22_checked, bittt_node_rmpppmmmmmpmStage0Area23_checked, bittt_node_rmpppmmmmmpmStage0Area24_checked, bittt_node_rmpppmmmmmpmStage0Area25_checked, bittt_node_rmpppmmmmmpmStage0Area26_checked, bittt_node_rmpppmmmmmpmStage0Area27_checked, bittt_node_rmpppmmmmmpmStage0Area28_checked, bittt_node_rmpppmmmmmpmStage0Area29_checked, bittt_node_rmpppmmmmmpmStage0Area30_checked, bittt_node_rmpppmmmmmpmStage0Area31_checked, bittt_node_rmpppmmmmmpmStage0Area32_checked, bittt_node_rmpppmmmmmpmStage0Area33_checked, bittt_node_rmpppmmmmmpmStage0Area34_checked, bittt_node_rmpppmmmmmpmStage0Area35_checked, bittt_node_rmpppmmmmmpmStage0Area36_checked, bittt_node_rmpppmmmmmpmStage0Area37_checked, bittt_node_rmpppmmmmmpmStage0Area38_checked, bittt_node_rmpppmmmmmpmStage0Area39_checked, bittt_node_rmpppmmmmmpmStage0Area40_checked, bittt_node_rmpppmmmmmpmStage0Area41_checked]

theorem bittt_node_rmpppmmmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage0.coordinate.factors (24,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Factors_checked : bittt_node_rmpppmmmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage0Factors0_checked, bittt_node_rmpppmmmmmpmStage0Factors1_checked, bittt_node_rmpppmmmmmpmStage0Factors2_checked, bittt_node_rmpppmmmmmpmStage0Factors3_checked]

def bittt_node_rmpppmmmmmpmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (141101) 250000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (840589) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (95693) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0CutData1 = some bittt_node_rmpppmmmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (124859) 1000000), (mkRat (271643) 500000)), ((mkRat (85649) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (828061) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (95693) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (347311) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (198167) 250000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox1 bittt_node_rmpppmmmmmpmStage0CutData2 = some bittt_node_rmpppmmmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox3 : Box := [((mkRat (78671) 100000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (31779) 250000), (mkRat (271643) 500000)), ((mkRat (91711) 250000), (mkRat (187859) 250000)), ((mkRat (76067) 250000), (mkRat (828061) 1000000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (95693) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (347) 500), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (198167) 250000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox2 bittt_node_rmpppmmmmmpmStage0CutData3 = some bittt_node_rmpppmmmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox4 : Box := [((mkRat (78671) 100000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (31779) 250000), (mkRat (538681) 1000000)), ((mkRat (188687) 500000), (mkRat (187859) 250000)), ((mkRat (6263) 20000), (mkRat (159327) 200000)), ((mkRat (214887) 1000000), (mkRat (130279) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (95693) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (198167) 250000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox3 bittt_node_rmpppmmmmmpmStage0CutData4 = some bittt_node_rmpppmmmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox5 : Box := [((mkRat (78671) 100000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (31779) 250000), (mkRat (538681) 1000000)), ((mkRat (188687) 500000), (mkRat (182027) 250000)), ((mkRat (6263) 20000), (mkRat (656551) 1000000)), ((mkRat (214887) 1000000), (mkRat (617829) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (95693) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (198167) 250000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox4 bittt_node_rmpppmmmmmpmStage0CutData5 = some bittt_node_rmpppmmmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox6 : Box := [((mkRat (78671) 100000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (31779) 250000), (mkRat (538681) 1000000)), ((mkRat (188687) 500000), (mkRat (182027) 250000)), ((mkRat (6263) 20000), (mkRat (656551) 1000000)), ((mkRat (214887) 1000000), (mkRat (617829) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (403693) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (881691) 1000000)), ((mkRat (739973) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (198167) 250000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox5 bittt_node_rmpppmmmmmpmStage0CutData6 = some bittt_node_rmpppmmmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox7 : Box := [((mkRat (78671) 100000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (31779) 250000), (mkRat (12123) 25000)), ((mkRat (188687) 500000), (mkRat (182027) 250000)), ((mkRat (6263) 20000), (mkRat (656551) 1000000)), ((mkRat (214887) 1000000), (mkRat (617829) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (54) 125), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (881691) 1000000)), ((mkRat (739973) 1000000), 1), ((mkRat (90393) 125000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox6 bittt_node_rmpppmmmmmpmStage0CutData7 = some bittt_node_rmpppmmmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox8 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (25619) 200000), (mkRat (12123) 25000)), ((mkRat (23649) 62500), (mkRat (182027) 250000)), ((mkRat (78599) 250000), (mkRat (656551) 1000000)), ((mkRat (5707) 25000), (mkRat (617829) 1000000)), ((mkRat (91407) 125000), 1), ((mkRat (54) 125), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (881691) 1000000)), ((mkRat (739973) 1000000), 1), ((mkRat (90393) 125000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox7 bittt_node_rmpppmmmmmpmStage0CutData8 = some bittt_node_rmpppmmmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox9 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (25619) 200000), (mkRat (12123) 25000)), ((mkRat (23649) 62500), (mkRat (727523) 1000000)), ((mkRat (78599) 250000), (mkRat (647441) 1000000)), ((mkRat (5707) 25000), (mkRat (154271) 250000)), ((mkRat (91407) 125000), 1), ((mkRat (54) 125), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (881691) 1000000)), ((mkRat (739973) 1000000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox8 bittt_node_rmpppmmmmmpmStage0CutData9 = some bittt_node_rmpppmmmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox10 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (25619) 200000), (mkRat (484659) 1000000)), ((mkRat (23649) 62500), (mkRat (727523) 1000000)), ((mkRat (78599) 250000), (mkRat (647441) 1000000)), ((mkRat (5707) 25000), (mkRat (154271) 250000)), ((mkRat (22943) 31250), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox9 bittt_node_rmpppmmmmmpmStage0CutData10 = some bittt_node_rmpppmmmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmpmStage0CutBox11 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (484659) 1000000)), ((mkRat (189209) 500000), (mkRat (363733) 500000)), ((mkRat (39307) 125000), (mkRat (647441) 1000000)), ((mkRat (228931) 1000000), (mkRat (154271) 250000)), ((mkRat (22943) 31250), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox10 bittt_node_rmpppmmmmmpmStage0CutData11 = some bittt_node_rmpppmmmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmmpmStage0.coordinate.updates.drop 55).take 2
def bittt_node_rmpppmmmmmpmStage0CutBox12 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (484659) 1000000)), ((mkRat (189209) 500000), (mkRat (363733) 500000)), ((mkRat (39307) 125000), (mkRat (323677) 500000)), ((mkRat (228931) 1000000), (mkRat (77131) 125000)), ((mkRat (22943) 31250), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0CutBox11 bittt_node_rmpppmmmmmpmStage0CutData12 = some bittt_node_rmpppmmmmmpmStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0.coordinate.updates = some bittt_node_rmpppmmmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmpmStage0CutData1 ++ (bittt_node_rmpppmmmmmpmStage0CutData2 ++ (bittt_node_rmpppmmmmmpmStage0CutData3 ++ (bittt_node_rmpppmmmmmpmStage0CutData4 ++ (bittt_node_rmpppmmmmmpmStage0CutData5 ++ (bittt_node_rmpppmmmmmpmStage0CutData6 ++ (bittt_node_rmpppmmmmmpmStage0CutData7 ++ (bittt_node_rmpppmmmmmpmStage0CutData8 ++ (bittt_node_rmpppmmmmmpmStage0CutData9 ++ (bittt_node_rmpppmmmmmpmStage0CutData10 ++ (bittt_node_rmpppmmmmmpmStage0CutData11 ++ (bittt_node_rmpppmmmmmpmStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmpmStage0CutBox12 = bittt_node_rmpppmmmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0Input updates = some bittt_node_rmpppmmmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage0Cut11_checked (bittt_node_rmpppmmmmmpmStage0Cut12_checked)))))))))))))

theorem bittt_node_rmpppmmmmmpmStage0Coordinate_checked :
    bittt_node_rmpppmmmmmpmStage0.coordinate.check .bittt bittt_node_rmpppmmmmmpmStage0Input bittt_node_rmpppmmmmmpmStage0Facts5 bittt_node_rmpppmmmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpmStage0Factors_checked bittt_node_rmpppmmmmmpmStage0Cuts_checked

theorem bittt_node_rmpppmmmmmpmStage0_checked : bittt_node_rmpppmmmmmpmStage0.check .bittt bittt_node_rmpppmmmmmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpmStage0Signs_checked bittt_node_rmpppmmmmmpmStage0Area_checked (bittt_node_rmpppmmmmmpmStage0Records_eq ▸ bittt_node_rmpppmmmmmpmStage0Coordinate_checked)

def bittt_node_rmpppmmmmmpmStage1Input : Box := [((mkRat (787133) 1000000), 1), ((mkRat (36347) 100000), (mkRat (241969) 250000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (484659) 1000000)), ((mkRat (189209) 500000), (mkRat (363733) 500000)), ((mkRat (39307) 125000), (mkRat (323677) 500000)), ((mkRat (228931) 1000000), (mkRat (77131) 125000)), ((mkRat (22943) 31250), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (479781) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]

def bittt_node_rmpppmmmmmpmStage1Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppmmmmmpmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmmpmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpmStage1Facts1 : List SFact := bittt_node_rmpppmmmmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage1Facts0
theorem bittt_node_rmpppmmmmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts0 bittt_node_rmpppmmmmmpmStage1SignData1 = some bittt_node_rmpppmmmmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmmpmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpmStage1Facts2 : List SFact := bittt_node_rmpppmmmmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage1Facts1
theorem bittt_node_rmpppmmmmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts1 bittt_node_rmpppmmmmmpmStage1SignData2 = some bittt_node_rmpppmmmmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmmpmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpmStage1Facts3 : List SFact := bittt_node_rmpppmmmmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage1Facts2
theorem bittt_node_rmpppmmmmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts2 bittt_node_rmpppmmmmmpmStage1SignData3 = some bittt_node_rmpppmmmmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmmpmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpmStage1Facts4 : List SFact := bittt_node_rmpppmmmmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage1Facts3
theorem bittt_node_rmpppmmmmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts3 bittt_node_rmpppmmmmmpmStage1SignData4 = some bittt_node_rmpppmmmmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmmpmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmmpmStage1Facts5 : List SFact := bittt_node_rmpppmmmmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmStage1Facts4
theorem bittt_node_rmpppmmmmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts4 bittt_node_rmpppmmmmmpmStage1SignData5 = some bittt_node_rmpppmmmmmpmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts0 bittt_node_rmpppmmmmmpmStage1.signs = some bittt_node_rmpppmmmmmpmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmmpmStage1SignData1 ++ (bittt_node_rmpppmmmmmpmStage1SignData2 ++ (bittt_node_rmpppmmmmmpmStage1SignData3 ++ (bittt_node_rmpppmmmmmpmStage1SignData4 ++ (bittt_node_rmpppmmmmmpmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts0 steps = some bittt_node_rmpppmmmmmpmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpmStage1Signs4_checked (bittt_node_rmpppmmmmmpmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmmpmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Seeds_checked : bittt_node_rmpppmmmmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage1Seeds0_checked, bittt_node_rmpppmmmmmpmStage1Seeds1_checked, bittt_node_rmpppmmmmmpmStage1Seeds2_checked, bittt_node_rmpppmmmmmpmStage1Seeds3_checked, bittt_node_rmpppmmmmmpmStage1Seeds4_checked, bittt_node_rmpppmmmmmpmStage1Seeds5_checked, bittt_node_rmpppmmmmmpmStage1Seeds6_checked, bittt_node_rmpppmmmmmpmStage1Seeds7_checked]

def bittt_node_rmpppmmmmmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (787133) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (100901792137) 1000000000000))⟩,
    ⟨18, true, ((mkRat (377651457873) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (36347) 100000))⟩,
    ⟨25, true, ((mkRat (6877179523) 50000000000))⟩,
    ⟨34, true, ((mkRat (95107771441) 113375000000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨16, false, ((mkRat (323677) 500000))⟩,
    ⟨18, false, ((mkRat (11021) 12500))⟩,
    ⟨19, false, ((mkRat (11021) 12500))⟩,
    ⟨34, false, ((mkRat (495532001) 500000000))⟩,
    ⟨35, false, ((mkRat (357574415873) 500000000000))⟩,
    ⟨38, false, ((mkRat (476949881417) 500000000000))⟩,
    ⟨46, false, ((mkRat (626063417) 1000000000))⟩,
    ⟨48, false, ((mkRat (8128507) 10000000))⟩,
    ⟨49, false, ((mkRat (852241873) 1000000000))⟩,
    ⟨59, false, ((mkRat (600815405009) 1000000000000))⟩,
    ⟨123, false, ((mkRat (17749945153) 22675000000))⟩,
    ⟨138, false, ((mkRat (10276866487) 12500000000))⟩,
    ⟨235, false, ((mkRat (25293327054443) 45350000000000))⟩,
    ⟨348, false, ((mkRat (8911236169) 12500000000))⟩,
    ⟨16, true, ((mkRat (286901) 1000000))⟩,
    ⟨39, false, ((mkRat (5819) 10000))⟩,
    ⟨15, true, ((mkRat (106177) 1000000))⟩,
    ⟨28, true, ((mkRat (280703) 1000000))⟩,
    ⟨35, true, ((mkRat (284773) 1000000))⟩,
    ⟨36, true, ((mkRat (121987) 1000000))⟩,
    ⟨134, true, ((mkRat (14057) 125000))⟩,
    ⟨135, true, ((mkRat (64167) 500000))⟩,
    ⟨138, true, ((mkRat (150169) 500000))⟩,
    ⟨136, true, ((mkRat (124251) 1000000))⟩,
    ⟨39, true, ((mkRat (6249) 31250))⟩,
    ⟨134, true, ((mkRat (63949) 500000))⟩,
    ⟨139, true, ((mkRat (97553) 1000000))⟩,
    ⟨489, true, ((mkRat (77753) 500000))⟩,
    ⟨135, true, ((mkRat (31377) 200000))⟩,
    ⟨345, true, ((mkRat (92527) 500000))⟩,
    ⟨136, true, ((mkRat (162661) 1000000))⟩,
    ⟨346, true, ((mkRat (167021) 1000000))⟩,
    ⟨159, true, ((mkRat (34647) 250000))⟩,
    ⟨169, true, ((mkRat (159591) 1000000))⟩,
    ⟨458, true, ((mkRat (49939) 500000))⟩,
    ⟨456, true, ((mkRat (98559) 1000000))⟩,
    ⟨568, true, ((mkRat (25519) 200000))⟩,
    ⟨569, true, ((mkRat (93737) 1000000))⟩,
    ⟨189, true, ((mkRat (168239) 1000000))⟩,
    ⟨16, true, ((mkRat (292177) 1000000))⟩,
    ⟨16, false, ((mkRat (629089) 1000000))⟩,
    ⟨35, true, ((mkRat (307987) 1000000))⟩,
    ⟨46, true, ((mkRat (284559) 1000000))⟩,
    ⟨48, true, ((mkRat (142939) 500000))⟩,
    ⟨59, true, ((mkRat (279737) 1000000))⟩,
    ⟨348, true, ((mkRat (170753) 500000))⟩,
    ⟨458, true, ((mkRat (29929) 200000))⟩,
    ⟨469, true, ((mkRat (190759) 1000000))⟩,
    ⟨345, true, ((mkRat (239607) 1000000))⟩,
    ⟨459, true, ((mkRat (198347) 1000000))⟩,
    ⟨36, true, ((mkRat (149293) 1000000))⟩,
    ⟨46, false, ((mkRat (23931) 40000))⟩,
    ⟨35, false, ((mkRat (329229) 500000))⟩,
    ⟨58, false, ((mkRat (47493) 100000))⟩,
    ⟨59, false, ((mkRat (27373) 50000))⟩,
    ⟨169, true, ((mkRat (95549) 500000))⟩,
    ⟨469, true, ((mkRat (20177) 100000))⟩,
    ⟨149, true, ((mkRat (103207) 1000000))⟩,
    ⟨358, true, ((mkRat (178541) 500000))⟩,
    ⟨359, true, ((mkRat (110621) 1000000))⟩,
    ⟨15, true, ((mkRat (53129) 500000))⟩,
    ⟨36, true, ((mkRat (158309) 1000000))⟩,
    ⟨236, true, ((mkRat (31149) 250000))⟩,
    ⟨19, false, ((mkRat (872843) 1000000))⟩,
    ⟨36, false, ((mkRat (423361) 1000000))⟩,
    ⟨29, true, ((mkRat (15277) 100000))⟩,
    ⟨49, false, ((mkRat (13102) 15625))⟩,
    ⟨59, false, ((mkRat (536487) 1000000))⟩,
    ⟨569, true, ((mkRat (49119) 500000))⟩,
    ⟨12, true, ((mkRat (336801) 1000000))⟩,
    ⟨16, false, ((mkRat (117749) 200000))⟩,
    ⟨35, true, ((mkRat (344309) 1000000))⟩,
    ⟨48, true, ((mkRat (67129) 200000))⟩,
    ⟨46, false, ((mkRat (271879) 500000))⟩,
    ⟨59, true, ((mkRat (142119) 500000))⟩,
    ⟨235, true, ((mkRat (77649) 250000))⟩,
    ⟨15, true, ((mkRat (21699) 200000))⟩,
    ⟨28, true, ((mkRat (286019) 1000000))⟩,
    ⟨36, true, ((mkRat (160899) 1000000))⟩,
    ⟨134, true, ((mkRat (2701) 20000))⟩,
    ⟨139, true, ((mkRat (50791) 500000))⟩,
    ⟨135, true, ((mkRat (187201) 1000000))⟩,
    ⟨159, true, ((mkRat (168181) 1000000))⟩,
    ⟨489, true, ((mkRat (157957) 1000000))⟩,
    ⟨136, true, ((mkRat (9371) 50000))⟩,
    ⟨346, true, ((mkRat (198577) 1000000))⟩,
    ⟨56, true, ((mkRat (50017) 500000))⟩,
    ⟨689, true, ((mkRat (105463) 1000000))⟩,
    ⟨456, true, ((mkRat (50087) 500000))⟩,
    ⟨568, true, ((mkRat (68057) 500000))⟩,
    ⟨189, true, ((mkRat (172199) 1000000))⟩,
    ⟨16, true, ((mkRat (301529) 1000000))⟩,
    ⟨35, true, ((mkRat (353933) 1000000))⟩,
    ⟨46, true, ((mkRat (36651) 125000))⟩,
    ⟨59, true, ((mkRat (36409) 125000))⟩,
    ⟨89, true, ((mkRat (291463) 1000000))⟩,
    ⟨348, true, ((mkRat (343957) 1000000))⟩,
    ⟨368, true, ((mkRat (291463) 1000000))⟩,
    ⟨458, true, ((mkRat (3313) 20000))⟩,
    ⟨469, true, ((mkRat (207281) 1000000))⟩,
    ⟨345, true, ((mkRat (51587) 200000))⟩,
    ⟨459, true, ((mkRat (215709) 1000000))⟩,
    ⟨35, false, ((mkRat (64013) 100000))⟩,
    ⟨58, false, ((mkRat (459897) 1000000))⟩,
    ⟨59, false, ((mkRat (261421) 500000))⟩,
    ⟨169, true, ((mkRat (20439) 100000))⟩,
    ⟨469, true, ((mkRat (105579) 500000))⟩,
    ⟨149, true, ((mkRat (13231) 125000))⟩,
    ⟨358, true, ((mkRat (375277) 1000000))⟩,
    ⟨359, true, ((mkRat (56353) 500000))⟩,
    ⟨15, true, ((mkRat (4371) 40000))⟩,
    ⟨25, true, ((mkRat (71599) 500000))⟩,
    ⟨36, true, ((mkRat (162961) 1000000))⟩,
    ⟨46, false, ((mkRat (53437) 100000))⟩,
    ⟨236, true, ((mkRat (16463) 125000))⟩,
    ⟨19, false, ((mkRat (872263) 1000000))⟩,
    ⟨36, false, ((mkRat (82229) 200000))⟩,
    ⟨29, true, ((mkRat (153463) 1000000))⟩,
    ⟨59, false, ((mkRat (520979) 1000000))⟩,
    ⟨569, true, ((mkRat (2489) 25000))⟩,
    ⟨12, true, ((mkRat (345473) 1000000))⟩,
    ⟨16, false, ((mkRat (574873) 1000000))⟩,
    ⟨35, true, ((mkRat (71199) 200000))⟩,
    ⟨48, true, ((mkRat (7033) 20000))⟩,
    ⟨59, true, ((mkRat (146297) 500000))⟩,
    ⟨235, true, ((mkRat (39713) 125000))⟩,
    ⟨15, true, ((mkRat (109421) 1000000))⟩,
    ⟨28, true, ((mkRat (1797) 6250))⟩,
    ⟨25, true, ((mkRat (17981) 125000))⟩,
    ⟨134, true, ((mkRat (13533) 100000))⟩,
    ⟨139, true, ((mkRat (25553) 250000))⟩,
    ⟨135, true, ((mkRat (97399) 500000))⟩,
    ⟨159, true, ((mkRat (173679) 1000000))⟩,
    ⟨489, true, ((mkRat (165161) 1000000))⟩,
    ⟨136, true, ((mkRat (38871) 200000))⟩,
    ⟨346, true, ((mkRat (208379) 1000000))⟩,
    ⟨56, true, ((mkRat (51349) 500000))⟩,
    ⟨245, true, ((mkRat (127029) 1000000))⟩,
    ⟨689, true, ((mkRat (2831) 25000))⟩,
    ⟨456, true, ((mkRat (50281) 500000))⟩,
    ⟨568, true, ((mkRat (139059) 1000000))⟩,
    ⟨189, true, ((mkRat (89851) 500000))⟩,
    ⟨16, true, ((mkRat (305119) 1000000))⟩,
    ⟨24, true, ((mkRat (363877) 1000000))⟩,
    ⟨35, true, ((mkRat (358659) 1000000))⟩,
    ⟨46, true, ((mkRat (14813) 50000))⟩,
    ⟨59, true, ((mkRat (147629) 500000))⟩,
    ⟨89, true, ((mkRat (7481) 25000))⟩,
    ⟨348, true, ((mkRat (351161) 1000000))⟩,
    ⟨368, true, ((mkRat (7481) 25000))⟩,
    ⟨457, true, ((mkRat (9217) 40000))⟩,
    ⟨458, true, ((mkRat (10727) 62500))⟩,
    ⟨469, true, ((mkRat (211901) 1000000))⟩,
    ⟨345, true, ((mkRat (5261) 20000))⟩,
    ⟨459, true, ((mkRat (110591) 500000))⟩,
    ⟨35, false, ((mkRat (127003) 200000))⟩,
    ⟨58, false, ((mkRat (227851) 500000))⟩,
    ⟨59, false, ((mkRat (259257) 500000))⟩,
    ⟨169, true, ((mkRat (207221) 1000000))⟩,
    ⟨467, true, ((mkRat (76543) 250000))⟩,
    ⟨469, true, ((mkRat (213913) 1000000))⟩,
    ⟨149, true, ((mkRat (53139) 500000))⟩,
    ⟨358, true, ((mkRat (383507) 1000000))⟩,
    ⟨359, true, ((mkRat (11313) 100000))⟩,
    ⟨15, true, ((mkRat (109717) 1000000))⟩,
    ⟨25, true, ((mkRat (72573) 500000))⟩,
    ⟨36, true, ((mkRat (163689) 1000000))⟩,
    ⟨46, false, ((mkRat (106323) 200000))⟩,
    ⟨236, true, ((mkRat (66651) 500000))⟩,
    ⟨19, false, ((mkRat (218043) 250000))⟩,
    ⟨36, false, ((mkRat (50967) 125000))⟩,
    ⟨29, true, ((mkRat (9607) 62500))⟩,
    ⟨59, false, ((mkRat (129163) 250000))⟩,
    ⟨569, true, ((mkRat (19999) 200000))⟩,
    ⟨12, true, ((mkRat (347863) 1000000))⟩,
    ⟨16, false, ((mkRat (571951) 1000000))⟩,
    ⟨24, true, ((mkRat (14607) 40000))⟩,
    ⟨35, true, ((mkRat (359387) 1000000))⟩,
    ⟨48, true, ((mkRat (5588) 15625))⟩,
    ⟨59, true, ((mkRat (295693) 1000000))⟩,
    ⟨235, true, ((mkRat (159651) 500000))⟩,
    ⟨15, true, ((mkRat (21953) 200000))⟩,
    ⟨28, true, ((mkRat (72319) 250000))⟩,
    ⟨25, true, ((mkRat (7291) 50000))⟩,
    ⟨134, true, ((mkRat (68077) 500000))⟩,
    ⟨139, true, ((mkRat (20463) 200000))⟩,
    ⟨135, true, ((mkRat (197021) 1000000))⟩,
    ⟨159, true, ((mkRat (175151) 1000000))⟩,
    ⟨489, true, ((mkRat (168881) 1000000))⟩,
    ⟨136, true, ((mkRat (196383) 1000000))⟩,
    ⟨346, true, ((mkRat (42239) 200000))⟩,
    ⟨56, true, ((mkRat (103471) 1000000))⟩,
    ⟨245, true, ((mkRat (31891) 250000))⟩,
    ⟨689, true, ((mkRat (58279) 500000))⟩,
    ⟨456, true, ((mkRat (6297) 62500))⟩,
    ⟨568, true, ((mkRat (70387) 500000))⟩,
    ⟨189, true, ((mkRat (183967) 1000000))⟩,
    ⟨24, true, ((mkRat (22899) 62500))⟩,
    ⟨35, true, ((mkRat (2251) 6250))⟩,
    ⟨46, true, ((mkRat (297223) 1000000))⟩,
    ⟨47, true, ((mkRat (139279) 200000))⟩,
    ⟨59, true, ((mkRat (148233) 500000))⟩,
    ⟨89, true, ((mkRat (151279) 500000))⟩,
    ⟨348, true, ((mkRat (354881) 1000000))⟩,
    ⟨368, true, ((mkRat (151279) 500000))⟩,
    ⟨457, true, ((mkRat (232297) 1000000))⟩,
    ⟨458, true, ((mkRat (173883) 1000000))⟩,
    ⟨345, true, ((mkRat (264819) 1000000))⟩,
    ⟨459, true, ((mkRat (111249) 500000))⟩,
    ⟨35, false, ((mkRat (316623) 500000))⟩,
    ⟨58, false, ((mkRat (454251) 1000000))⟩,
    ⟨169, true, ((mkRat (104019) 500000))⟩,
    ⟨467, true, ((mkRat (154043) 500000))⟩,
    ⟨469, true, ((mkRat (107369) 500000))⟩,
    ⟨149, true, ((mkRat (106687) 1000000))⟩,
    ⟨358, true, ((mkRat (24183) 62500))⟩,
    ⟨359, true, ((mkRat (14159) 125000))⟩,
    ⟨15, true, ((mkRat (109851) 1000000))⟩,
    ⟨25, true, ((mkRat (18323) 125000))⟩,
    ⟨36, true, ((mkRat (163919) 1000000))⟩,
    ⟨46, false, ((mkRat (53079) 100000))⟩,
    ⟨236, true, ((mkRat (26747) 200000))⟩,
    ⟨19, false, ((mkRat (436079) 500000))⟩,
    ⟨36, false, ((mkRat (406557) 1000000))⟩,
    ⟨29, true, ((mkRat (38567) 250000))⟩,
    ⟨59, false, ((mkRat (103031) 200000))⟩,
    ⟨569, true, ((mkRat (100243) 1000000))⟩,
    ⟨12, true, ((mkRat (69887) 200000))⟩,
    ⟨16, false, ((mkRat (7139) 12500))⟩,
    ⟨24, true, ((mkRat (91787) 250000))⟩,
    ⟨35, true, ((mkRat (36039) 100000))⟩,
    ⟨48, true, ((mkRat (359883) 1000000))⟩,
    ⟨59, true, ((mkRat (148357) 500000))⟩,
    ⟨235, true, ((mkRat (63947) 200000))⟩,
    ⟨15, true, ((mkRat (54939) 500000))⟩,
    ⟨28, true, ((mkRat (290869) 1000000))⟩,
    ⟨25, true, ((mkRat (5881) 40000))⟩,
    ⟨134, true, ((mkRat (6829) 50000))⟩,
    ⟨139, true, ((mkRat (25603) 250000))⟩,
    ⟨135, true, ((mkRat (197683) 1000000))⟩,
    ⟨159, true, ((mkRat (17561) 100000))⟩,
    ⟨489, true, ((mkRat (85221) 500000))⟩,
    ⟨136, true, ((mkRat (197073) 1000000))⟩,
    ⟨346, true, ((mkRat (106101) 500000))⟩,
    ⟨56, true, ((mkRat (25951) 250000))⟩,
    ⟨245, true, ((mkRat (127831) 1000000))⟩,
    ⟨689, true, ((mkRat (58947) 500000))⟩,
    ⟨456, true, ((mkRat (50421) 500000))⟩,
    ⟨568, true, ((mkRat (35389) 250000))⟩,
    ⟨189, true, ((mkRat (185793) 1000000))⟩,
    ⟨24, true, ((mkRat (22991) 62500))⟩,
    ⟨35, true, ((mkRat (360723) 1000000))⟩,
    ⟨46, true, ((mkRat (148823) 500000))⟩,
    ⟨47, true, ((mkRat (174683) 250000))⟩,
    ⟨59, true, ((mkRat (297047) 1000000))⟩,
    ⟨89, true, ((mkRat (151947) 500000))⟩,
    ⟨348, true, ((mkRat (178221) 500000))⟩,
    ⟨368, true, ((mkRat (151947) 500000))⟩,
    ⟨457, true, ((mkRat (11659) 50000))⟩,
    ⟨458, true, ((mkRat (10919) 62500))⟩,
    ⟨345, true, ((mkRat (265489) 1000000))⟩,
    ⟨459, true, ((mkRat (223111) 1000000))⟩,
    ⟨35, false, ((mkRat (9884) 15625))⟩,
    ⟨58, false, ((mkRat (226851) 500000))⟩,
    ⟨169, true, ((mkRat (208353) 1000000))⟩,
    ⟨467, true, ((mkRat (309143) 1000000))⟩,
    ⟨469, true, ((mkRat (215073) 1000000))⟩,
    ⟨149, true, ((mkRat (106883) 1000000))⟩,
    ⟨358, true, ((mkRat (97071) 250000))⟩,
    ⟨359, true, ((mkRat (56661) 500000))⟩,
    ⟨15, true, ((mkRat (21983) 200000))⟩,
    ⟨25, true, ((mkRat (147421) 1000000))⟩,
    ⟨36, true, ((mkRat (164019) 1000000))⟩,
    ⟨46, false, ((mkRat (106091) 200000))⟩,
    ⟨236, true, ((mkRat (33483) 250000))⟩,
    ⟨19, false, ((mkRat (54509) 62500))⟩,
    ⟨36, false, ((mkRat (406111) 1000000))⟩,
    ⟨29, true, ((mkRat (38667) 250000))⟩,
    ⟨59, false, ((mkRat (128647) 250000))⟩,
    ⟨569, true, ((mkRat (100357) 1000000))⟩,
    ⟨12, true, ((mkRat (5474) 15625))⟩,
    ⟨16, false, ((mkRat (570791) 1000000))⟩,
    ⟨24, true, ((mkRat (92063) 250000))⟩,
    ⟨35, true, ((mkRat (360823) 1000000))⟩,
    ⟨48, true, ((mkRat (5636) 15625))⟩,
    ⟨59, true, ((mkRat (297161) 1000000))⟩,
    ⟨235, true, ((mkRat (79983) 250000))⟩,
    ⟨15, true, ((mkRat (13741) 125000))⟩,
    ⟨28, true, ((mkRat (291719) 1000000))⟩,
    ⟨25, true, ((mkRat (18457) 125000))⟩,
    ⟨134, true, ((mkRat (136759) 1000000))⟩,
    ⟨139, true, ((mkRat (102459) 1000000))⟩,
    ⟨135, true, ((mkRat (24741) 125000))⟩,
    ⟨159, true, ((mkRat (43949) 250000))⟩,
    ⟨489, true, ((mkRat (42771) 250000))⟩,
    ⟨136, true, ((mkRat (39467) 200000))⟩,
    ⟨346, true, ((mkRat (13287) 62500))⟩,
    ⟨56, true, ((mkRat (4159) 40000))⟩,
    ⟨245, true, ((mkRat (63981) 500000))⟩,
    ⟨689, true, ((mkRat (59211) 500000))⟩,
    ⟨456, true, ((mkRat (25221) 250000))⟩,
    ⟨568, true, ((mkRat (141887) 1000000))⟩,
    ⟨189, true, ((mkRat (93271) 500000))⟩,
    ⟨24, true, ((mkRat (184309) 500000))⟩,
    ⟨35, true, ((mkRat (180497) 500000))⟩,
    ⟨46, true, ((mkRat (297859) 1000000))⟩,
    ⟨47, true, ((mkRat (350001) 500000))⟩,
    ⟨59, true, ((mkRat (74333) 250000))⟩,
    ⟨89, true, ((mkRat (152211) 500000))⟩,
    ⟨348, true, ((mkRat (89271) 250000))⟩,
    ⟨368, true, ((mkRat (152211) 500000))⟩,
    ⟨457, true, ((mkRat (233589) 1000000))⟩,
    ⟨458, true, ((mkRat (21877) 125000))⟩,
    ⟨345, true, ((mkRat (265761) 1000000))⟩,
    ⟨459, true, ((mkRat (223379) 1000000))⟩,
    ⟨35, false, ((mkRat (39519) 62500))⟩,
    ⟨58, false, ((mkRat (453479) 1000000))⟩,
    ⟨169, true, ((mkRat (208487) 1000000))⟩,
    ⟨467, true, ((mkRat (38707) 125000))⟩,
    ⟨469, true, ((mkRat (43043) 200000))⟩,
    ⟨149, true, ((mkRat (26741) 250000))⟩,
    ⟨358, true, ((mkRat (77767) 200000))⟩,
    ⟨359, true, ((mkRat (113343) 1000000))⟩,
    ⟨15, true, ((mkRat (109947) 1000000))⟩,
    ⟨25, true, ((mkRat (147861) 1000000))⟩,
    ⟨36, true, ((mkRat (16407) 100000))⟩,
    ⟨46, false, ((mkRat (530313) 1000000))⟩,
    ⟨236, true, ((mkRat (33503) 250000))⟩,
    ⟨19, false, ((mkRat (872137) 1000000))⟩,
    ⟨36, false, ((mkRat (405929) 1000000))⟩,
    ⟨29, true, ((mkRat (77439) 500000))⟩,
    ⟨59, false, ((mkRat (257179) 500000))⟩,
    ⟨569, true, ((mkRat (20081) 200000))⟩,
    ⟨12, true, ((mkRat (43851) 125000))⟩,
    ⟨16, false, ((mkRat (11413) 20000))⟩,
    ⟨24, true, ((mkRat (368823) 1000000))⟩,
    ⟨35, true, ((mkRat (72209) 200000))⟩,
    ⟨48, true, ((mkRat (45127) 125000))⟩,
    ⟨59, true, ((mkRat (14869) 50000))⟩,
    ⟨235, true, ((mkRat (80003) 250000))⟩,
    ⟨15, true, ((mkRat (1718) 15625))⟩,
    ⟨28, true, ((mkRat (73037) 250000))⟩,
    ⟨25, true, ((mkRat (73989) 500000))⟩,
    ⟨134, true, ((mkRat (2138) 15625))⟩,
    ⟨139, true, ((mkRat (51239) 500000))⟩,
    ⟨135, true, ((mkRat (198027) 1000000))⟩,
    ⟨159, true, ((mkRat (1407) 8000))⟩,
    ⟨489, true, ((mkRat (42839) 250000))⟩,
    ⟨136, true, ((mkRat (197441) 1000000))⟩,
    ⟨346, true, ((mkRat (212753) 1000000))⟩,
    ⟨56, true, ((mkRat (104063) 1000000))⟩,
    ⟨245, true, ((mkRat (16003) 125000))⟩,
    ⟨689, true, ((mkRat (23727) 200000))⟩,
    ⟨456, true, ((mkRat (100903) 1000000))⟩,
    ⟨568, true, ((mkRat (142029) 1000000))⟩,
    ⟨189, true, ((mkRat (186853) 1000000))⟩,
    ⟨24, true, ((mkRat (184501) 500000))⟩,
    ⟨35, true, ((mkRat (361133) 1000000))⟩,
    ⟨46, true, ((mkRat (148983) 500000))⟩,
    ⟨47, true, ((mkRat (350311) 500000))⟩,
    ⟨59, true, ((mkRat (74367) 250000))⟩,
    ⟨89, true, ((mkRat (60927) 200000))⟩,
    ⟨348, true, ((mkRat (89339) 250000))⟩,
    ⟨368, true, ((mkRat (60927) 200000))⟩,
    ⟨457, true, ((mkRat (14611) 62500))⟩,
    ⟨458, true, ((mkRat (8757) 50000))⟩,
    ⟨345, true, ((mkRat (132937) 500000))⟩,
    ⟨459, true, ((mkRat (55873) 250000))⟩,
    ⟨35, false, ((mkRat (632191) 1000000))⟩,
    ⟨58, false, ((mkRat (226693) 500000))⟩,
    ⟨169, true, ((mkRat (208543) 1000000))⟩,
    ⟨467, true, ((mkRat (38737) 125000))⟩,
    ⟨469, true, ((mkRat (215277) 1000000))⟩,
    ⟨149, true, ((mkRat (53499) 500000))⟩,
    ⟨358, true, ((mkRat (77813) 200000))⟩,
    ⟨359, true, ((mkRat (14169) 125000))⟩,
    ⟨15, true, ((mkRat (54981) 500000))⟩,
    ⟨25, true, ((mkRat (1851) 12500))⟩,
    ⟨135, false, ((mkRat (94887) 200000))⟩,
    ⟨36, true, ((mkRat (2564) 15625))⟩,
    ⟨46, false, ((mkRat (530251) 1000000))⟩,
    ⟨236, true, ((mkRat (26809) 200000))⟩,
    ⟨19, false, ((mkRat (436067) 500000))⟩,
    ⟨36, false, ((mkRat (202927) 500000))⟩,
    ⟨29, true, ((mkRat (19373) 125000))⟩,
    ⟨59, false, ((mkRat (257131) 500000))⟩,
    ⟨569, true, ((mkRat (50213) 500000))⟩,
    ⟨12, true, ((mkRat (175521) 500000))⟩,
    ⟨16, false, ((mkRat (570591) 1000000))⟩,
    ⟨24, true, ((mkRat (23069) 62500))⟩,
    ⟨35, true, ((mkRat (361159) 1000000))⟩,
    ⟨48, true, ((mkRat (18057) 50000))⟩,
    ⟨59, true, ((mkRat (297489) 1000000))⟩,
    ⟨123, true, ((mkRat (212243) 500000))⟩,
    ⟨235, true, ((mkRat (64009) 200000))⟩,
    ⟨15, true, ((mkRat (27491) 250000))⟩,
    ⟨28, true, ((mkRat (73089) 250000))⟩,
    ⟨25, true, ((mkRat (74069) 500000))⟩,
    ⟨124, true, ((mkRat (110031) 1000000))⟩,
    ⟨134, true, ((mkRat (136863) 1000000))⟩,
    ⟨139, true, ((mkRat (51243) 500000))⟩,
    ⟨135, true, ((mkRat (198069) 1000000))⟩,
    ⟨159, true, ((mkRat (175909) 1000000))⟩,
    ⟨489, true, ((mkRat (6859) 40000))⟩,
    ⟨245, true, ((mkRat (128063) 1000000))⟩,
    ⟨136, true, ((mkRat (39497) 200000))⟩,
    ⟨346, true, ((mkRat (10641) 50000))⟩,
    ⟨56, true, ((mkRat (26027) 250000))⟩,
    ⟨689, true, ((mkRat (118723) 1000000))⟩,
    ⟨456, true, ((mkRat (100913) 1000000))⟩,
    ⟨568, true, ((mkRat (142093) 1000000))⟩,
    ⟨189, true, ((mkRat (93493) 500000))⟩,
    ⟨24, true, ((mkRat (369201) 1000000))⟩,
    ⟨35, true, ((mkRat (90301) 250000))⟩,
    ⟨46, true, ((mkRat (298021) 1000000))⟩,
    ⟨47, true, ((mkRat (700917) 1000000))⟩,
    ⟨59, true, ((mkRat (148767) 500000))⟩,
    ⟨89, true, ((mkRat (304723) 1000000))⟩,
    ⟨348, true, ((mkRat (14299) 40000))⟩,
    ⟨368, true, ((mkRat (304723) 1000000))⟩,
    ⟨458, true, ((mkRat (21899) 125000))⟩,
    ⟨345, true, ((mkRat (132961) 500000))⟩,
    ⟨457, true, ((mkRat (233883) 1000000))⟩,
    ⟨459, true, ((mkRat (11177) 50000))⟩,
    ⟨35, false, ((mkRat (632143) 1000000))⟩,
    ⟨58, false, ((mkRat (453347) 1000000))⟩,
    ⟨169, true, ((mkRat (26071) 125000))⟩,
    ⟨467, true, ((mkRat (155011) 500000))⟩,
    ⟨469, true, ((mkRat (26913) 125000))⟩,
    ⟨149, true, ((mkRat (26753) 250000))⟩,
    ⟨358, true, ((mkRat (97291) 250000))⟩,
    ⟨359, true, ((mkRat (113357) 1000000))⟩,
    ⟨15, true, ((mkRat (109969) 1000000))⟩,
    ⟨25, true, ((mkRat (4631) 31250))⟩,
    ⟨135, false, ((mkRat (474333) 1000000))⟩,
    ⟨36, true, ((mkRat (164109) 1000000))⟩,
    ⟨46, false, ((mkRat (33139) 62500))⟩,
    ⟨236, true, ((mkRat (134059) 1000000))⟩,
    ⟨19, false, ((mkRat (872133) 1000000))⟩,
    ⟨36, false, ((mkRat (202911) 500000))⟩,
    ⟨29, true, ((mkRat (155037) 1000000))⟩,
    ⟨59, false, ((mkRat (257111) 500000))⟩,
    ⟨569, true, ((mkRat (25109) 250000))⟩,
    ⟨12, true, ((mkRat (351161) 1000000))⟩,
    ⟨16, false, ((mkRat (114113) 200000))⟩,
    ⟨24, true, ((mkRat (73851) 200000))⟩,
    ⟨35, true, ((mkRat (361217) 1000000))⟩,
    ⟨48, true, ((mkRat (45149) 125000))⟩,
    ⟨59, true, ((mkRat (37193) 125000))⟩,
    ⟨123, true, ((mkRat (13267) 31250))⟩,
    ⟨235, true, ((mkRat (320059) 1000000))⟩,
    ⟨15, true, ((mkRat (10997) 100000))⟩,
    ⟨28, true, ((mkRat (292467) 1000000))⟩,
    ⟨25, true, ((mkRat (148221) 1000000))⟩,
    ⟨124, true, ((mkRat (13759) 125000))⟩,
    ⟨134, true, ((mkRat (136877) 1000000))⟩,
    ⟨139, true, ((mkRat (10249) 100000))⟩,
    ⟨135, true, ((mkRat (198087) 1000000))⟩,
    ⟨159, true, ((mkRat (43981) 250000))⟩,
    ⟨489, true, ((mkRat (21441) 125000))⟩,
    ⟨245, true, ((mkRat (12809) 100000))⟩,
    ⟨136, true, ((mkRat (3086) 15625))⟩,
    ⟨346, true, ((mkRat (212849) 1000000))⟩,
    ⟨56, true, ((mkRat (10413) 100000))⟩,
    ⟨689, true, ((mkRat (2969) 25000))⟩,
    ⟨456, true, ((mkRat (100917) 1000000))⟩,
    ⟨568, true, ((mkRat (142121) 1000000))⟩,
    ⟨189, true, ((mkRat (37409) 200000))⟩,
    ⟨24, true, ((mkRat (369311) 1000000))⟩,
    ⟨35, true, ((mkRat (361239) 1000000))⟩,
    ⟨46, true, ((mkRat (298047) 1000000))⟩,
    ⟨47, true, ((mkRat (701069) 1000000))⟩,
    ⟨59, true, ((mkRat (148783) 500000))⟩,
    ⟨89, true, ((mkRat (7619) 25000))⟩,
    ⟨348, true, ((mkRat (44691) 125000))⟩,
    ⟨368, true, ((mkRat (7619) 25000))⟩,
    ⟨345, true, ((mkRat (265943) 1000000))⟩,
    ⟨457, true, ((mkRat (233941) 1000000))⟩,
    ⟨459, true, ((mkRat (5589) 25000))⟩,
    ⟨35, false, ((mkRat (316061) 500000))⟩,
    ⟨58, false, ((mkRat (453329) 1000000))⟩,
    ⟨169, true, ((mkRat (208579) 1000000))⟩,
    ⟨467, true, ((mkRat (310089) 1000000))⟩,
    ⟨469, true, ((mkRat (53829) 250000))⟩,
    ⟨358, true, ((mkRat (194603) 500000))⟩,
    ⟨359, true, ((mkRat (113359) 1000000))⟩,
    ⟨15, true, ((mkRat (109973) 1000000))⟩,
    ⟨25, true, ((mkRat (148251) 1000000))⟩,
    ⟨135, false, ((mkRat (94857) 200000))⟩,
    ⟨36, true, ((mkRat (32823) 200000))⟩,
    ⟨46, false, ((mkRat (132553) 250000))⟩,
    ⟨236, true, ((mkRat (8379) 62500))⟩,
    ⟨19, false, ((mkRat (218033) 250000))⟩,
    ⟨36, false, ((mkRat (25363) 62500))⟩,
    ⟨29, true, ((mkRat (77533) 500000))⟩,
    ⟨59, false, ((mkRat (128551) 250000))⟩,
    ⟨569, true, ((mkRat (2511) 25000))⟩,
    ⟨12, true, ((mkRat (43903) 125000))⟩,
    ⟨16, false, ((mkRat (570553) 1000000))⟩,
    ⟨24, true, ((mkRat (369341) 1000000))⟩,
    ⟨35, true, ((mkRat (72249) 200000))⟩,
    ⟨59, true, ((mkRat (29757) 100000))⟩,
    ⟨123, true, ((mkRat (53071) 125000))⟩,
    ⟨25, true, ((mkRat (74133) 500000))⟩,
    ⟨124, true, ((mkRat (11009) 100000))⟩,
    ⟨134, true, ((mkRat (136883) 1000000))⟩,
    ⟨135, true, ((mkRat (39619) 200000))⟩,
    ⟨489, true, ((mkRat (5361) 31250))⟩,
    ⟨245, true, ((mkRat (64051) 500000))⟩,
    ⟨136, true, ((mkRat (24689) 125000))⟩,
    ⟨56, true, ((mkRat (52071) 500000))⟩,
    ⟨689, true, ((mkRat (14847) 125000))⟩,
    ⟨456, true, ((mkRat (100919) 1000000))⟩,
    ⟨15, false, ((mkRat (373411) 1000000))⟩,
    ⟨24, true, ((mkRat (46171) 125000))⟩,
    ⟨46, true, ((mkRat (298061) 1000000))⟩,
    ⟨47, true, ((mkRat (14023) 20000))⟩,
    ⟨59, true, ((mkRat (148791) 500000))⟩,
    ⟨123, true, ((mkRat (6634) 15625))⟩,
    ⟨348, true, ((mkRat (22347) 62500))⟩,
    ⟨368, true, ((mkRat (38097) 125000))⟩]
theorem bittt_node_rmpppmmmmmpmStage1Records_eq : bittt_node_rmpppmmmmmpmStage1Records = bittt_node_rmpppmmmmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpmStage1Area0_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area1_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area2_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area3_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area4_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area5_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area6_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area7_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area8_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area9_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area10_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area11_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area12_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area13_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area14_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area15_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area16_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area17_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area18_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area19_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area20_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area21_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area22_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area23_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area24_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area25_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area26_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area27_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area28_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area29_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area30_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area31_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area32_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area33_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area34_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area35_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area36_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area37_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area38_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area39_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area40_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area41_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area42_checked :
    bittt_node_rmpppmmmmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records (504,3) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Area_checked :
    bittt_node_rmpppmmmmmpmStage1.area.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 3)] bittt_node_rmpppmmmmmpmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage1Area0_checked, bittt_node_rmpppmmmmmpmStage1Area1_checked, bittt_node_rmpppmmmmmpmStage1Area2_checked, bittt_node_rmpppmmmmmpmStage1Area3_checked, bittt_node_rmpppmmmmmpmStage1Area4_checked, bittt_node_rmpppmmmmmpmStage1Area5_checked, bittt_node_rmpppmmmmmpmStage1Area6_checked, bittt_node_rmpppmmmmmpmStage1Area7_checked, bittt_node_rmpppmmmmmpmStage1Area8_checked, bittt_node_rmpppmmmmmpmStage1Area9_checked, bittt_node_rmpppmmmmmpmStage1Area10_checked, bittt_node_rmpppmmmmmpmStage1Area11_checked, bittt_node_rmpppmmmmmpmStage1Area12_checked, bittt_node_rmpppmmmmmpmStage1Area13_checked, bittt_node_rmpppmmmmmpmStage1Area14_checked, bittt_node_rmpppmmmmmpmStage1Area15_checked, bittt_node_rmpppmmmmmpmStage1Area16_checked, bittt_node_rmpppmmmmmpmStage1Area17_checked, bittt_node_rmpppmmmmmpmStage1Area18_checked, bittt_node_rmpppmmmmmpmStage1Area19_checked, bittt_node_rmpppmmmmmpmStage1Area20_checked, bittt_node_rmpppmmmmmpmStage1Area21_checked, bittt_node_rmpppmmmmmpmStage1Area22_checked, bittt_node_rmpppmmmmmpmStage1Area23_checked, bittt_node_rmpppmmmmmpmStage1Area24_checked, bittt_node_rmpppmmmmmpmStage1Area25_checked, bittt_node_rmpppmmmmmpmStage1Area26_checked, bittt_node_rmpppmmmmmpmStage1Area27_checked, bittt_node_rmpppmmmmmpmStage1Area28_checked, bittt_node_rmpppmmmmmpmStage1Area29_checked, bittt_node_rmpppmmmmmpmStage1Area30_checked, bittt_node_rmpppmmmmmpmStage1Area31_checked, bittt_node_rmpppmmmmmpmStage1Area32_checked, bittt_node_rmpppmmmmmpmStage1Area33_checked, bittt_node_rmpppmmmmmpmStage1Area34_checked, bittt_node_rmpppmmmmmpmStage1Area35_checked, bittt_node_rmpppmmmmmpmStage1Area36_checked, bittt_node_rmpppmmmmmpmStage1Area37_checked, bittt_node_rmpppmmmmmpmStage1Area38_checked, bittt_node_rmpppmmmmmpmStage1Area39_checked, bittt_node_rmpppmmmmmpmStage1Area40_checked, bittt_node_rmpppmmmmmpmStage1Area41_checked, bittt_node_rmpppmmmmmpmStage1Area42_checked]

theorem bittt_node_rmpppmmmmmpmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmpmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Factors_checked : bittt_node_rmpppmmmmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmStage1Factors0_checked, bittt_node_rmpppmmmmmpmStage1Factors1_checked, bittt_node_rmpppmmmmmpmStage1Factors2_checked]

def bittt_node_rmpppmmmmmpmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox1 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (237197) 500000)), ((mkRat (189209) 500000), (mkRat (363733) 500000)), ((mkRat (39307) 125000), (mkRat (323677) 500000)), ((mkRat (228931) 1000000), (mkRat (77131) 125000)), ((mkRat (741359) 1000000), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (488559) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (792547) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1CutData1 = some bittt_node_rmpppmmmmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox2 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (48043) 500000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (237197) 500000)), ((mkRat (383539) 1000000), (mkRat (363733) 500000)), ((mkRat (159677) 500000), (mkRat (322717) 500000)), ((mkRat (228957) 1000000), (mkRat (77131) 125000)), ((mkRat (741359) 1000000), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (488559) 1000000), (mkRat (11021) 12500)), ((mkRat (7401) 10000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (782483) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox1 bittt_node_rmpppmmmmmpmStage1CutData2 = some bittt_node_rmpppmmmmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox3 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (237197) 500000)), ((mkRat (383539) 1000000), (mkRat (362651) 500000)), ((mkRat (159677) 500000), (mkRat (322717) 500000)), ((mkRat (228957) 1000000), (mkRat (611649) 1000000)), ((mkRat (741359) 1000000), 1), ((mkRat (432357) 1000000), (mkRat (220521) 250000)), ((mkRat (488559) 1000000), (mkRat (176321) 200000)), ((mkRat (148237) 200000), 1), ((mkRat (361719) 500000), (mkRat (11021) 12500)), ((mkRat (316539) 1000000), (mkRat (782483) 1000000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox2 bittt_node_rmpppmmmmmpmStage1CutData3 = some bittt_node_rmpppmmmmmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox4 : Box := [((mkRat (787133) 1000000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128189) 1000000), (mkRat (237197) 500000)), ((mkRat (383539) 1000000), (mkRat (362651) 500000)), ((mkRat (159677) 500000), (mkRat (322717) 500000)), ((mkRat (228957) 1000000), (mkRat (611649) 1000000)), ((mkRat (741359) 1000000), 1), ((mkRat (432851) 1000000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148237) 200000), 1), ((mkRat (361719) 500000), (mkRat (881603) 1000000)), ((mkRat (316539) 1000000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox3 bittt_node_rmpppmmmmmpmStage1CutData4 = some bittt_node_rmpppmmmmmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox5 : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128669) 1000000), (mkRat (237197) 500000)), ((mkRat (191909) 500000), (mkRat (362651) 500000)), ((mkRat (159677) 500000), (mkRat (322717) 500000)), ((mkRat (3613) 15625), (mkRat (611649) 1000000)), ((mkRat (741359) 1000000), 1), ((mkRat (432851) 1000000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148237) 200000), 1), ((mkRat (361719) 500000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox4 bittt_node_rmpppmmmmmpmStage1CutData5 = some bittt_node_rmpppmmmmmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox6 : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200191) 500000)), ((mkRat (128669) 1000000), (mkRat (237197) 500000)), ((mkRat (191909) 500000), (mkRat (90627) 125000)), ((mkRat (63913) 200000), (mkRat (161249) 250000)), ((mkRat (3613) 15625), (mkRat (611523) 1000000)), ((mkRat (741359) 1000000), 1), ((mkRat (432851) 1000000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148237) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox5 bittt_node_rmpppmmmmmpmStage1CutData6 = some bittt_node_rmpppmmmmmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox7 : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (128669) 1000000), (mkRat (474353) 1000000)), ((mkRat (191909) 500000), (mkRat (90627) 125000)), ((mkRat (63913) 200000), (mkRat (161249) 250000)), ((mkRat (3613) 15625), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox6 bittt_node_rmpppmmmmmpmStage1CutData7 = some bittt_node_rmpppmmmmmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmpmStage1CutBox8 : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (90627) 125000)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox7 bittt_node_rmpppmmmmmpmStage1CutData8 = some bittt_node_rmpppmmmmmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmmpmStage1.coordinate.updates.drop 40).take 1
def bittt_node_rmpppmmmmmpmStage1CutBox9 : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1CutBox8 bittt_node_rmpppmmmmmpmStage1CutData9 = some bittt_node_rmpppmmmmmpmStage1CutBox9 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1.coordinate.updates = some bittt_node_rmpppmmmmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmpmStage1CutData1 ++ (bittt_node_rmpppmmmmmpmStage1CutData2 ++ (bittt_node_rmpppmmmmmpmStage1CutData3 ++ (bittt_node_rmpppmmmmmpmStage1CutData4 ++ (bittt_node_rmpppmmmmmpmStage1CutData5 ++ (bittt_node_rmpppmmmmmpmStage1CutData6 ++ (bittt_node_rmpppmmmmmpmStage1CutData7 ++ (bittt_node_rmpppmmmmmpmStage1CutData8 ++ (bittt_node_rmpppmmmmmpmStage1CutData9))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmpmStage1CutBox9 = bittt_node_rmpppmmmmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1Input updates = some bittt_node_rmpppmmmmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmStage1Cut8_checked (bittt_node_rmpppmmmmmpmStage1Cut9_checked))))))))))

theorem bittt_node_rmpppmmmmmpmStage1Coordinate_checked :
    bittt_node_rmpppmmmmmpmStage1.coordinate.check .bittt bittt_node_rmpppmmmmmpmStage1Input bittt_node_rmpppmmmmmpmStage1Facts5 bittt_node_rmpppmmmmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpmStage1Factors_checked bittt_node_rmpppmmmmmpmStage1Cuts_checked

theorem bittt_node_rmpppmmmmmpmStage1_checked : bittt_node_rmpppmmmmmpmStage1.check .bittt bittt_node_rmpppmmmmmpmStage1Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpmStage1Signs_checked bittt_node_rmpppmmmmmpmStage1Area_checked (bittt_node_rmpppmmmmmpmStage1Records_eq ▸ bittt_node_rmpppmmmmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
