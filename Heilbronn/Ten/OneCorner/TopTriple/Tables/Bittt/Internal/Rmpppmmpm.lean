module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmpm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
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
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (139010629) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 4, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (124226149) 226750000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 8) 5), [41, 5, 12], ⟨areaIndex (3, 5, 8), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [41, 29, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [41, 32, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (73843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [5, 2, 0, 12, 41], ⟨areaIndex (0, 1, 5), true, ((mkRat (147609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 12, 5, 9, 41], ⟨areaIndex (0, 4, 5), true, ((mkRat (53953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [15, 48, 16, 0, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (26431) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [18, 1, 20, 0, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [51, 5, 50, 4, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (117221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [26, 0, 51, 7, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (35059) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 50, 6, 46], ⟨areaIndex (1, 3, 6), true, ((mkRat (125899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 8⟩), [45, 37, 53, 5, 7], ⟨areaIndex (1, 3, 5), false, ((mkRat (622713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [52, 6, 28, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (37597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 7, 32, 4, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (215823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (189623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [23, 48, 16, 5, 55], ⟨areaIndex (0, 2, 5), true, ((mkRat (53901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [26, 14, 32, 59, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (9917) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [15, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (180053) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [58, 60, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (117443) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 5), [62, 8, 5, 19, 48, 25, 37], ⟨areaIndex (4, 5, 7), true, ((mkRat (29341) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [58, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [54, 6, 37], ⟨areaIndex (0, 1, 6), false, ((mkRat (781101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [22, 48, 10], ⟨areaIndex (0, 1, 6), true, ((mkRat (333609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [56, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (747963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 4, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (340313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 49, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (31827) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (28517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 62, 5, 48, 70, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (32203) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 62, 5, 48, 69, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (137529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [66, 22, 10, 48, 4, 58, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (26903) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [46, 28, 10, 6, 0, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (86) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [46, 28, 10, 6, 4, 74], ⟨areaIndex (3, 4, 6), true, ((mkRat (20727) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 29, 12, 5, 4, 59], ⟨areaIndex (0, 4, 5), true, ((mkRat (135907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 29, 12, 5, 40, 71], ⟨areaIndex (3, 4, 5), false, ((mkRat (65707) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 14, 57, 1, 58, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (51247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 14, 57, 59, 71], ⟨areaIndex (4, 8, 9), true, ((mkRat (50479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [68, 65, 10, 77, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [37, 75, 6], ⟨areaIndex (0, 1, 6), false, ((mkRat (3847) 5000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [40, 76, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (146507) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [72, 77, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (194961) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [73, 77, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (91609) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 75], ⟨areaIndex (1, 2, 3), true, ((mkRat (809) 2500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 32, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (143479) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 81, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (295139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (126659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [87, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (95487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 77, 63, 5, 78], ⟨areaIndex (0, 2, 5), true, ((mkRat (134469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 14, 32, 85, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (10161) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [86, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (184201) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [89, 91, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (60459) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 14, 74, 13, 87, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (19243) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [89, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (98367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [93, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (536799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [88, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (114921) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 95], ⟨areaIndex (0, 8, 9), true, ((mkRat (56443) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 92], ⟨areaIndex (3, 4, 8), true, ((mkRat (28761) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 81, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (149177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 93, 5, 48, 84, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (43787) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 93, 5, 48, 85, 79, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (4563) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [82, 22, 10, 48, 4, 89, 76], ⟨areaIndex (3, 4, 5), true, ((mkRat (688) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [98, 28, 10, 6, 37, 97], ⟨areaIndex (0, 1, 6), false, ((mkRat (763181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [98, 28, 10, 6, 0, 93], ⟨areaIndex (1, 3, 6), true, ((mkRat (142137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 101, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (57139) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 101, 12, 5, 4, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (136299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 101, 12, 5, 40, 100], ⟨areaIndex (3, 4, 5), false, ((mkRat (524949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 99, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (587529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 99, 57, 1, 89, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (51433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 99, 57, 90, 100], ⟨areaIndex (4, 8, 9), true, ((mkRat (25689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [83, 96, 10, 108, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [102, 108, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (404447) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [103, 108, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (75063) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 106], ⟨areaIndex (1, 2, 3), true, ((mkRat (328137) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 32, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (72189) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 113, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (74677) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [104, 6, 28, 4, 107], ⟨areaIndex (3, 4, 6), true, ((mkRat (43059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [117, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (63431) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [117, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (191279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 108, 94, 5, 109], ⟨areaIndex (0, 2, 5), true, ((mkRat (27341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 99, 32, 115, 110], ⟨areaIndex (4, 8, 9), true, ((mkRat (1301) 12500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [116, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (184623) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [120, 122, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (30307) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 99, 104, 13, 117, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (98487) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [120, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (49193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [124, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (536377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [119, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (145223) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [118, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (142759) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 126], ⟨areaIndex (0, 8, 9), true, ((mkRat (284487) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 123], ⟨areaIndex (3, 4, 8), true, ((mkRat (1813) 6250))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 113, 126], ⟨areaIndex (3, 5, 8), true, ((mkRat (15049) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 124, 5, 48, 114, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (35591) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 124, 5, 48, 115, 111, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (73937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [105, 22, 10, 48, 4, 120, 119], ⟨areaIndex (3, 4, 5), true, ((mkRat (222303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [130, 28, 10, 6, 37, 128], ⟨areaIndex (0, 1, 6), false, ((mkRat (23801) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [130, 28, 10, 6, 0, 124], ⟨areaIndex (1, 3, 6), true, ((mkRat (71547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 133, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (142191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 133, 12, 5, 4, 121], ⟨areaIndex (0, 4, 5), true, ((mkRat (136387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 133, 12, 5, 40, 132], ⟨areaIndex (3, 4, 5), false, ((mkRat (524233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 131, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (585257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 131, 57, 1, 120, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (51503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 131, 57, 121, 132], ⟨areaIndex (4, 8, 9), true, ((mkRat (52097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [129, 127, 10, 140, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (54821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [134, 140, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (203671) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [135, 140, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (377261) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 138], ⟨areaIndex (1, 2, 3), true, ((mkRat (164547) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 32, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (145097) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 145, 126], ⟨areaIndex (3, 5, 8), true, ((mkRat (301129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [136, 6, 28, 4, 139], ⟨areaIndex (3, 4, 6), true, ((mkRat (86691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (7939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (191523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 140, 125, 5, 141], ⟨areaIndex (0, 2, 5), true, ((mkRat (8569) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 131, 32, 147, 142], ⟨areaIndex (4, 8, 9), true, ((mkRat (52577) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [148, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (23089) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [152, 154, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (121301) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 131, 136, 13, 149, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (49871) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [152, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (98401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [156, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (16759) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [151, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (724969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [150, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (113723) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 158], ⟨areaIndex (0, 8, 9), true, ((mkRat (142871) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 155], ⟨areaIndex (3, 4, 8), true, ((mkRat (145577) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 145, 158], ⟨areaIndex (3, 5, 8), true, ((mkRat (18899) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 156, 5, 48, 146, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (89259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 156, 5, 48, 147, 143, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (74149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [137, 22, 10, 48, 4, 152, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (22283) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [162, 28, 10, 6, 37, 160], ⟨areaIndex (0, 1, 6), false, ((mkRat (760603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [162, 28, 10, 6, 0, 156], ⟨areaIndex (1, 3, 6), true, ((mkRat (71859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 165, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (1773) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 165, 12, 5, 4, 153], ⟨areaIndex (0, 4, 5), true, ((mkRat (68229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 165, 12, 5, 40, 164], ⟨areaIndex (3, 4, 5), false, ((mkRat (261961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 163, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (292001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 163, 57, 1, 152, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (51549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [161, 159, 10, 172, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (10967) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [166, 172, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (50997) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [167, 172, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (94439) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 170], ⟨areaIndex (1, 2, 3), true, ((mkRat (164859) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 176, 158], ⟨areaIndex (3, 5, 8), true, ((mkRat (75603) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [168, 6, 28, 4, 171], ⟨areaIndex (3, 4, 6), true, ((mkRat (173897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [164, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (31783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [164, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (95843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 172, 157, 5, 173], ⟨areaIndex (0, 2, 5), true, ((mkRat (68631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 163, 32, 178, 174], ⟨areaIndex (4, 8, 9), true, ((mkRat (105659) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [179, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (18477) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [182, 184, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (15167) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 163, 168, 13, 164, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (20053) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [182, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (98411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [186, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (53623) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [181, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (362227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [180, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (141833) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 188], ⟨areaIndex (0, 8, 9), true, ((mkRat (57253) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (291659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 176, 188], ⟨areaIndex (3, 5, 8), true, ((mkRat (60587) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 186, 5, 48, 177, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (178653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 186, 5, 48, 178, 175, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (148431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [169, 22, 10, 48, 4, 182, 181], ⟨areaIndex (3, 4, 5), true, ((mkRat (223133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [192, 28, 10, 6, 37, 190], ⟨areaIndex (0, 1, 6), false, ((mkRat (190013) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [192, 28, 10, 6, 0, 186], ⟨areaIndex (1, 3, 6), true, ((mkRat (36013) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 195, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (566809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 195, 12, 5, 4, 183], ⟨areaIndex (0, 4, 5), true, ((mkRat (27301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 195, 12, 5, 40, 194], ⟨areaIndex (3, 4, 5), false, ((mkRat (8184) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 193, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (583479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 193, 57, 1, 182, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (25787) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [191, 189, 10, 202, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (27421) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [196, 202, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (204079) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [197, 202, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (23621) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 200], ⟨areaIndex (1, 2, 3), true, ((mkRat (82513) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 206, 188], ⟨areaIndex (3, 5, 8), true, ((mkRat (302949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [198, 6, 28, 4, 201], ⟨areaIndex (3, 4, 6), true, ((mkRat (43529) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [194, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (127189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [194, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (47943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 202, 187, 5, 203], ⟨areaIndex (0, 2, 5), true, ((mkRat (2146) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 193, 32, 208, 204], ⟨areaIndex (4, 8, 9), true, ((mkRat (52933) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [209, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (184801) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [212, 214, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (60677) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 193, 198, 13, 194, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (100517) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [212, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (6151) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [216, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (536199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [211, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (144847) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [210, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (113359) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 218], ⟨areaIndex (0, 8, 9), true, ((mkRat (286517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 215], ⟨areaIndex (3, 4, 8), true, ((mkRat (145933) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 206, 218], ⟨areaIndex (3, 5, 8), true, ((mkRat (303201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 216, 5, 48, 207, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (22337) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 216, 5, 48, 208, 205, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (148487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [199, 22, 10, 48, 4, 212, 211], ⟨areaIndex (3, 4, 5), true, ((mkRat (55821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [222, 28, 10, 6, 37, 220], ⟨areaIndex (0, 1, 6), false, ((mkRat (759819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [222, 28, 10, 6, 0, 216], ⟨areaIndex (1, 3, 6), true, ((mkRat (72097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 225, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (566543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 225, 12, 5, 4, 213], ⟨areaIndex (0, 4, 5), true, ((mkRat (13653) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 225, 12, 5, 40, 224], ⟨areaIndex (3, 4, 5), false, ((mkRat (130929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 223, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (583227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 223, 57, 1, 212, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (51587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [221, 219, 10, 232, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (10969) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [226, 232, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (204113) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [227, 232, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (378017) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 230], ⟨areaIndex (1, 2, 3), true, ((mkRat (165097) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 236, 218], ⟨areaIndex (3, 5, 8), true, ((mkRat (303207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [228, 6, 28, 4, 231], ⟨areaIndex (3, 4, 6), true, ((mkRat (87111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [224, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (31803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [224, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (191807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 232, 217, 5, 233], ⟨areaIndex (0, 2, 5), true, ((mkRat (68691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 223, 32, 238, 234], ⟨areaIndex (4, 8, 9), true, ((mkRat (21193) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [239, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (92407) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [242, 244, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (60681) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 223, 228, 13, 224, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (100637) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [242, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (98419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [246, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (268093) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [241, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (724129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [240, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (566537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 248], ⟨areaIndex (0, 8, 9), true, ((mkRat (286637) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (58393) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 236, 248], ⟨areaIndex (3, 5, 8), true, ((mkRat (303327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 246, 5, 48, 237, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (178713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 246, 5, 48, 238, 235, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (148513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [229, 22, 10, 48, 4, 242, 241], ⟨areaIndex (3, 4, 5), true, ((mkRat (4467) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [252, 28, 10, 6, 37, 250], ⟨areaIndex (0, 1, 6), false, ((mkRat (189927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [252, 28, 10, 6, 0, 246], ⟨areaIndex (1, 3, 6), true, ((mkRat (144261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 255, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (566417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 255, 12, 5, 4, 243], ⟨areaIndex (0, 4, 5), true, ((mkRat (6827) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 255, 12, 5, 40, 254], ⟨areaIndex (3, 4, 5), false, ((mkRat (523687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 253, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (583107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 253, 57, 1, 242, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (20637) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [251, 249, 10, 262, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (109693) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [256, 262, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (408253) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [257, 262, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (378053) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 260], ⟨areaIndex (1, 2, 3), true, ((mkRat (330261) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 266, 248], ⟨areaIndex (3, 5, 8), true, ((mkRat (30333) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [258, 6, 28, 4, 261], ⟨areaIndex (3, 4, 6), true, ((mkRat (2723) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [254, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (127223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [254, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (11989) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 262, 247, 5, 263], ⟨areaIndex (0, 2, 5), true, ((mkRat (687) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 253, 32, 268, 264], ⟨areaIndex (4, 8, 9), true, ((mkRat (106011) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [269, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (184821) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [272, 274, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (60683) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 253, 258, 13, 254, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (100693) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [272, 10, 4, 22, 1, 28, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (4921) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [276, 5, 37], ⟨areaIndex (0, 1, 5), false, ((mkRat (536179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [271, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (724079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [270, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (283207) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 278], ⟨areaIndex (0, 8, 9), true, ((mkRat (286693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 275], ⟨areaIndex (3, 4, 8), true, ((mkRat (292011) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 266, 278], ⟨areaIndex (3, 5, 8), true, ((mkRat (151693) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 276, 5, 48, 267, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (1117) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 276, 5, 48, 268, 265, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (5941) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [259, 22, 10, 48, 4, 272, 271], ⟨areaIndex (3, 4, 5), true, ((mkRat (223381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [282, 28, 10, 6, 37, 280], ⟨areaIndex (0, 1, 6), false, ((mkRat (379827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [282, 28, 10, 6, 0, 276], ⟨areaIndex (1, 3, 6), true, ((mkRat (72147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [41, 285, 12, 5, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (283179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 285, 12, 5, 4, 273], ⟨areaIndex (0, 4, 5), true, ((mkRat (27309) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 285, 12, 5, 40, 284], ⟨areaIndex (3, 4, 5), false, ((mkRat (261837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 283, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (583051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 32, 283, 57, 1, 272, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (103191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 5, false⟩, [41, 32, 283, 57, 5, 45], ⟨areaIndex (3, 5, 9), false, ((mkRat (82703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [281, 279, 10, 292, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (54847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [286, 292, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (81653) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [287, 292, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (37807) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 290], ⟨areaIndex (1, 2, 3), true, ((mkRat (165147) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 297, 278], ⟨areaIndex (3, 5, 8), true, ((mkRat (303387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [288, 6, 28, 4, 291], ⟨areaIndex (3, 4, 6), true, ((mkRat (34859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [284, 1, 20, 4, 42], ⟨areaIndex (1, 3, 4), true, ((mkRat (31807) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [284, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (23979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 292, 277, 5, 293], ⟨areaIndex (0, 2, 5), true, ((mkRat (2147) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 283, 32, 299, 294], ⟨areaIndex (4, 8, 9), true, ((mkRat (106033) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [300, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (23103) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [303, 305, 4, 16, 1, 23, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (15171) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 283, 288, 13, 284, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (50359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [302, 40, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (90507) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [301, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (566357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 309], ⟨areaIndex (0, 8, 9), true, ((mkRat (143359) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 306], ⟨areaIndex (3, 4, 8), true, ((mkRat (292033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 297, 309], ⟨areaIndex (3, 5, 8), true, ((mkRat (75853) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [307, 296], ⟨areaIndex (1, 5, 9), true, ((mkRat (1954) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 307, 5, 48, 298, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (178723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [37, 307, 5, 48, 299, 295, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (148531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [289, 22, 10, 48, 4, 303, 302], ⟨areaIndex (3, 4, 5), true, ((mkRat (55849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [311, 28, 10, 6, 0, 307], ⟨areaIndex (1, 3, 6), true, ((mkRat (144309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 314, 12, 5, 4, 304], ⟨areaIndex (0, 4, 5), true, ((mkRat (136547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 3, 4, true⟩, [41, 314, 12, 5, 40, 313], ⟨areaIndex (3, 4, 5), false, ((mkRat (523667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [41, 32, 312, 57, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (291513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [310, 279, 10, 320, 57, 27, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (21939) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [315, 48, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (73133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [316, 320, 11], ⟨areaIndex (0, 4, 7), true, ((mkRat (40827) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [317, 320, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (189039) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 17, 319], ⟨areaIndex (1, 2, 3), true, ((mkRat (330309) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [32, 323, 309], ⟨areaIndex (3, 5, 8), true, ((mkRat (303413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [313, 0, 303, 7, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (310061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [313, 1, 20, 4, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (47959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 320, 308, 5, 321], ⟨areaIndex (0, 2, 5), true, ((mkRat (34353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [27, 312, 32, 326, 322], ⟨areaIndex (4, 8, 9), true, ((mkRat (106043) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [327, 12, 23, 2, 16, 7, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (7393) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [329, 331, 7, 16, 2, 23, 37], ⟨areaIndex (2, 5, 8), true, ((mkRat (196713) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [12, 27, 312, 318, 13, 313, 40], ⟨areaIndex (5, 8, 9), true, ((mkRat (10073) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [329, 10, 7, 22, 2, 28, 37], ⟨areaIndex (5, 6, 8), true, ((mkRat (13123) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [334, 331, 12], ⟨areaIndex (0, 2, 8), true, ((mkRat (3417) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [328, 41, 12], ⟨areaIndex (0, 3, 5), false, ((mkRat (566331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [12, 10, 336], ⟨areaIndex (0, 6, 8), true, ((mkRat (31723) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [12, 13, 335], ⟨areaIndex (0, 8, 9), true, ((mkRat (28673) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 32, 332], ⟨areaIndex (3, 4, 8), true, ((mkRat (292043) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [32, 323, 335], ⟨areaIndex (3, 5, 8), true, ((mkRat (12137) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [37, 333, 5, 48, 325, 19, 25], ⟨areaIndex (4, 5, 7), true, ((mkRat (7149) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [338, 28, 10, 6, 0, 333], ⟨areaIndex (1, 3, 6), true, ((mkRat (36079) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [338, 28, 10, 6, 325, 25, 343], ⟨areaIndex (4, 6, 7), true, ((mkRat (116443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [41, 342, 12, 5, 4, 330], ⟨areaIndex (0, 4, 5), true, ((mkRat (34137) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 337 (0, 2, 8) true, [((mkRat (-3417) 8000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 7 (0, 3, 8) true, [((mkRat (-823) 1000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 341 (3, 4, 8) false, [((mkRat (-1292043) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 48 (0, 1, 5) false, [((mkRat (-147609) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 67 (0, 1, 6) false, [((mkRat (-333609) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 332 (4, 8, 9) false, [((mkRat (-106043) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 324 (0, 1, 9) false, [((mkRat (-73133) 200000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 34 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 6 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 346 (0, 4, 5) false, [((mkRat (-34137) 250000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 12 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 326 (0, 4, 9) false, [((mkRat (-189039) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 333 (1, 3, 5) false, [((mkRat (-7393) 40000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 345 (4, 6, 7) true, [((mkRat (-116443) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 344 (1, 3, 6) false, [((mkRat (-36079) 250000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 339 (0, 6, 8) true, [((mkRat (-31723) 100000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 340 (0, 8, 9) false, [((mkRat (-28673) 100000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 3, 7, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (-1, [2, 8]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (3417) 8000))⟩,
    ⟨1, 11, true, ((mkRat (26883) 31250))⟩,
    ⟨2, 10, true, ((mkRat (414987) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (461683) 500000))⟩,
    ⟨4, 4, true, ((mkRat (159859) 1000000))⟩,
    ⟨5, 4, false, ((mkRat (585043) 1000000))⟩,
    ⟨5, 5, false, ((mkRat (341379) 500000))⟩,
    ⟨6, 6, true, ((mkRat (22581) 62500))⟩,
    ⟨7, 13, false, ((mkRat (277) 320))⟩,
    ⟨8, 12, true, ((mkRat (32991) 100000))⟩,
    ⟨9, 12, true, ((mkRat (396013) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (53631) 62500))⟩,
    ⟨11, 5, true, ((mkRat (146933) 500000))⟩,
    ⟨12, 7, true, ((mkRat (633) 5000))⟩,
    ⟨13, 4, true, ((mkRat (163877) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (4299) 20000))⟩,
    ⟨15, 12, true, ((mkRat (203611) 500000))⟩,
    ⟨16, 5, false, ((mkRat (156641) 250000))⟩,
    ⟨17, 7, false, ((mkRat (354189) 500000))⟩,
    ⟨18, 7, false, ((mkRat (118167) 200000))⟩,
    ⟨19, 6, true, ((mkRat (369767) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (416779) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (461683) 500000))⟩,
    ⟨22, 1, true, ((mkRat (469601) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (54297) 62500))⟩,
    ⟨23, 4, false, ((mkRat (468973) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (60509) 100000))⟩,
    ⟨25, 2, true, ((mkRat (50359) 500000))⟩,
    ⟨1, 11, true, ((mkRat (216199) 250000))⟩,
    ⟨26, 3, true, ((mkRat (50359) 500000))⟩,
    ⟨27, 9, true, ((mkRat (82193) 200000))⟩,
    ⟨2, 10, true, ((mkRat (425469) 1000000))⟩,
    ⟨28, 9, false, ((mkRat (13733) 15625))⟩,
    ⟨3, 0, false, ((mkRat (458623) 500000))⟩,
    ⟨5, 5, false, ((mkRat (603003) 1000000))⟩,
    ⟨29, 12, false, ((mkRat (880493) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (8091) 25000))⟩,
    ⟨10, 13, false, ((mkRat (854027) 1000000))⟩,
    ⟨30, 7, false, ((mkRat (130427) 250000))⟩,
    ⟨11, 5, true, ((mkRat (300649) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (65121) 500000))⟩,
    ⟨14, 4, true, ((mkRat (55229) 250000))⟩,
    ⟨19, 6, true, ((mkRat (372643) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (106107) 250000))⟩,
    ⟨21, 1, false, ((mkRat (458623) 500000))⟩,
    ⟨31, 2, false, ((mkRat (397293) 1000000))⟩,
    ⟨31, 3, false, ((mkRat (397293) 1000000))⟩,
    ⟨22, 1, true, ((mkRat (120197) 250000))⟩,
    ⟨22, 10, false, ((mkRat (861927) 1000000))⟩,
    ⟨32, 10, false, ((mkRat (860401) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (223337) 500000))⟩,
    ⟨24, 8, true, ((mkRat (309401) 500000))⟩,
    ⟨25, 2, true, ((mkRat (10139) 100000))⟩,
    ⟨1, 11, true, ((mkRat (433069) 500000))⟩,
    ⟨26, 3, true, ((mkRat (10139) 100000))⟩,
    ⟨27, 9, true, ((mkRat (411869) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (26649) 62500))⟩,
    ⟨28, 9, false, ((mkRat (877473) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (914021) 1000000))⟩,
    ⟨5, 1, true, ((mkRat (24041) 50000))⟩,
    ⟨5, 5, false, ((mkRat (148123) 250000))⟩,
    ⟨29, 12, false, ((mkRat (110021) 125000))⟩,
    ⟨8, 13, true, ((mkRat (64943) 200000))⟩,
    ⟨10, 13, false, ((mkRat (852461) 1000000))⟩,
    ⟨30, 7, false, ((mkRat (122531) 250000))⟩,
    ⟨11, 5, true, ((mkRat (150699) 500000))⟩,
    ⟨12, 7, true, ((mkRat (65391) 500000))⟩,
    ⟨14, 4, true, ((mkRat (221511) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (372993) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (425183) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (914021) 1000000))⟩,
    ⟨31, 2, false, ((mkRat (198421) 500000))⟩,
    ⟨31, 3, false, ((mkRat (198421) 500000))⟩,
    ⟨22, 1, true, ((mkRat (240883) 500000))⟩,
    ⟨22, 10, false, ((mkRat (858639) 1000000))⟩,
    ⟨23, 4, false, ((mkRat (110271) 250000))⟩,
    ⟨33, 13, true, ((mkRat (32543) 100000))⟩,
    ⟨24, 8, true, ((mkRat (24813) 40000))⟩],
    [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (240883) 500000), (mkRat (914021) 1000000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (24813) 40000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (858639) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (32543) 100000), (mkRat (852461) 1000000))]⟩⟩

def bittt_node_rmpppmmpmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (1491101841) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-22311401449) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-43445335919) 500000000000)),
    .box (1, 5, 7) true ((mkRat (1921109997) 31250000000)),
    .box (1, 5, 8) true ((mkRat (-8141184759) 100000000000)),
    .box (1, 6, 8) true ((mkRat (-17164127181) 125000000000)),
    .box (1, 8, 9) false ((mkRat (2514825733) 40000000000)),
    .box (2, 5, 7) false ((mkRat (-20775558821) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-605708543) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-3046916927) 50000000000)),
    .box (3, 5, 8) false ((mkRat (-9107870521) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-5842796033) 500000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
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
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (76864317) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (9247203) 31250000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (36300827217) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (210629106759) 250000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 6, 9], ((mkRat (823) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (13841577881) 100000000000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (835434388441) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (914021) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (914021) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (914021) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (9897200679) 10000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (57003299971) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5979805789) 6250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (332430870943) 500000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (81483805779) 100000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (205164806919) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (135052975911) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (68047152389) 100000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [14, 5, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (391931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 29, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (584769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [7, 3, 0, 10, 37], ⟨areaIndex (0, 1, 5), true, ((mkRat (153747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [13, 45, 14, 0, 31], ⟨areaIndex (1, 3, 5), true, ((mkRat (643) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [16, 7, 46, 6, 32], ⟨areaIndex (3, 4, 5), true, ((mkRat (16079) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (19421) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 46, 8, 36], ⟨areaIndex (1, 3, 6), true, ((mkRat (26841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [47, 8, 27, 6, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (163687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [26, 9, 29, 6, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (113813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [25, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (195251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [25, 12, 29, 52, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (100337) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [13, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (202451) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [7, 15, 27, 43, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (106857) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 17, 12, 54, 11, 48, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (25719) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [48, 5, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (55857) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [54, 32, 45], ⟨areaIndex (0, 3, 5), false, ((mkRat (557823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [49, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (21463) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [26, 6, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (350747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (292857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 61, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (17841) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 56], ⟨areaIndex (0, 8, 9), true, ((mkRat (72219) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (286337) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [34], ⟨areaIndex (2, 3, 8), true, ((mkRat (107957) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] true), [41], ⟨areaIndex (0, 2, 8), true, ((mkRat (240883) 500000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] true), [40], ⟨areaIndex (3, 5, 8), true, ((mkRat (33367) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 54, 61, 45, 60, 19, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (150089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [59, 20, 55, 45, 6, 16, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (239413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [58, 27, 55, 8, 0, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (29891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 67, 10, 61, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (158033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 2, false⟩, [37, 67, 10, 61, 4, 66], ⟨areaIndex (0, 2, 5), true, ((mkRat (156503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 67, 10, 61, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (530099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 67, 10, 61, 6, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (70829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 67, 10, 61, 34, 65], ⟨areaIndex (2, 5, 8), false, ((mkRat (534911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 63, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (574893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 63, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13339) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 29, 63, 51, 52, 64], ⟨areaIndex (4, 8, 9), true, ((mkRat (13179) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 62], ⟨areaIndex (3, 6, 8), false, ((mkRat (434559) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 72, 71], ⟨areaIndex (0, 1, 2), true, ((mkRat (25471) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [68, 74, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (384747) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 70], ⟨areaIndex (1, 2, 3), true, ((mkRat (67091) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (36429) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [83, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (319453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [26, 0, 16, 51, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (48523) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 54, 8, 73], ⟨areaIndex (1, 3, 6), true, ((mkRat (19659) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [69, 8, 27, 6, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (47453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 8⟩), [21, 10, 57, 61, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (80029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [83, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (39953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 63, 29, 81, 76], ⟨areaIndex (4, 8, 9), true, ((mkRat (108971) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [82, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (41639) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [61, 15, 27, 80, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (55489) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 8 9), [10, 85, 63, 91, 11, 84, 32], ⟨areaIndex (5, 8, 9), true, ((mkRat (108177) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [84, 88, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (57501) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [94, 8, 10, 22, 66, 27, 79], ⟨areaIndex (0, 2, 5), true, ((mkRat (43057) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [86, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (663749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [94, 95, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (7738) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (148489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 98, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (566791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 93], ⟨areaIndex (0, 8, 9), true, ((mkRat (294177) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 90], ⟨areaIndex (3, 4, 8), true, ((mkRat (294971) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [75], ⟨areaIndex (2, 3, 8), true, ((mkRat (209089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 91, 98, 71, 81, 77, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (163909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [96, 20, 92, 71, 6, 16, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (124653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [73, 27, 92, 8, 0, 91], ⟨areaIndex (1, 3, 6), true, ((mkRat (3957) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [73, 27, 92, 8, 6, 104], ⟨areaIndex (3, 4, 6), true, ((mkRat (47887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 67, 10, 98, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (159307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 67, 10, 98, 6, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (1439) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 67, 10, 98, 34, 102], ⟨areaIndex (2, 5, 8), false, ((mkRat (65143) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 100, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (71199) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 100, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (106963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 29, 100, 51, 89, 101], ⟨areaIndex (4, 8, 9), true, ((mkRat (3441) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 99], ⟨areaIndex (3, 6, 8), false, ((mkRat (216153) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 95, 107], ⟨areaIndex (0, 1, 2), true, ((mkRat (84907) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 105, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (662741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [103, 108, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (400809) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 105], ⟨areaIndex (1, 2, 3), true, ((mkRat (8607) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (18507) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [118, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (64547) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [118, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (40293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 100, 29, 116, 110], ⟨areaIndex (4, 8, 9), true, ((mkRat (113473) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [117, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (209093) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [98, 15, 27, 114, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (113933) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [119, 95, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (58719) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 100, 104, 11, 118, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (22133) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [124, 8, 10, 22, 97, 27, 113], ⟨areaIndex (0, 2, 5), true, ((mkRat (177071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [124, 126, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (504947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 123], ⟨areaIndex (0, 3, 5), true, ((mkRat (299933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 128, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (140959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 125], ⟨areaIndex (0, 8, 9), true, ((mkRat (59333) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (299473) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [109], ⟨areaIndex (2, 3, 8), true, ((mkRat (27857) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 122, 128, 107, 116, 111, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (41999) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [115, 20, 123, 107, 6, 16, 106], ⟨areaIndex (3, 4, 5), true, ((mkRat (249991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [73, 27, 123, 8, 0, 122], ⟨areaIndex (1, 3, 6), true, ((mkRat (158437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [73, 27, 123, 8, 6, 134], ⟨areaIndex (3, 4, 6), true, ((mkRat (47917) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 67, 10, 128, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (160221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 67, 10, 128, 6, 120], ⟨areaIndex (0, 4, 5), true, ((mkRat (2901) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 67, 10, 128, 34, 132], ⟨areaIndex (2, 5, 8), false, ((mkRat (258491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 130, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (8861) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 130, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (53541) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 129], ⟨areaIndex (3, 6, 8), false, ((mkRat (43069) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 126, 137], ⟨areaIndex (0, 1, 2), true, ((mkRat (107573) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 135, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (82823) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [133, 138, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (203023) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 135], ⟨areaIndex (1, 2, 3), true, ((mkRat (344437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [131, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (81273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [131, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (40537) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 130, 29, 145, 140], ⟨areaIndex (4, 8, 9), true, ((mkRat (57619) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [146, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (209109) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [128, 15, 27, 143, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (115151) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [147, 126, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (237043) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 130, 134, 11, 131, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (27953) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [152, 8, 10, 22, 127, 27, 142], ⟨areaIndex (0, 2, 5), true, ((mkRat (180301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [152, 154, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (63793) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 151], ⟨areaIndex (0, 3, 5), true, ((mkRat (301151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 156, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (281309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 153], ⟨areaIndex (0, 8, 9), true, ((mkRat (74453) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (150619) 500000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [139], ⟨areaIndex (2, 3, 8), true, ((mkRat (113509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 150, 156, 137, 145, 141, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (84629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [144, 20, 151, 137, 6, 16, 136], ⟨areaIndex (3, 4, 5), true, ((mkRat (6253) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [73, 27, 151, 8, 0, 150], ⟨areaIndex (1, 3, 6), true, ((mkRat (3961) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [73, 27, 151, 8, 6, 162], ⟨areaIndex (3, 4, 6), true, ((mkRat (19169) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 67, 10, 156, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (80299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 67, 10, 156, 6, 148], ⟨areaIndex (0, 4, 5), true, ((mkRat (145691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 67, 10, 156, 34, 160], ⟨areaIndex (2, 5, 8), false, ((mkRat (257707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 158, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (565957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 158, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (1674) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 157], ⟨areaIndex (3, 6, 8), false, ((mkRat (17201) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 154, 165], ⟨areaIndex (0, 1, 2), true, ((mkRat (433899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [32, 163, 8], ⟨areaIndex (0, 1, 6), false, ((mkRat (662581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [161, 166, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (407949) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 163], ⟨areaIndex (1, 2, 3), true, ((mkRat (8611) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [159, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (32633) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [159, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (101663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 158, 29, 173, 168], ⟨areaIndex (4, 8, 9), true, ((mkRat (115973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [174, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (20911) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [156, 15, 27, 171, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (57913) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 154, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (17677) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [175, 154, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (59609) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 158, 162, 11, 159, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (112307) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [181, 8, 10, 22, 155, 27, 170], ⟨areaIndex (0, 2, 5), true, ((mkRat (5689) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [181, 183, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (128371) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 179], ⟨areaIndex (0, 3, 5), true, ((mkRat (150913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 185, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (561943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 182], ⟨areaIndex (0, 8, 9), true, ((mkRat (298307) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (301973) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [167], ⟨areaIndex (2, 3, 8), true, ((mkRat (114293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 178, 185, 165, 173, 169, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (84861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [172, 20, 179, 165, 6, 16, 164], ⟨areaIndex (3, 4, 5), true, ((mkRat (62539) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [33, 180, 166, 183, 9, 189, 188], ⟨areaIndex (3, 5, 8), true, ((mkRat (335169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 192, 10, 185, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (160807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 192, 10, 185, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (2643) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 192, 10, 185, 6, 176], ⟨areaIndex (0, 4, 5), true, ((mkRat (36509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 192, 10, 185, 34, 189], ⟨areaIndex (2, 5, 8), false, ((mkRat (514617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 187, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (282731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 187, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (107159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 186], ⟨areaIndex (3, 6, 8), false, ((mkRat (85931) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 183, 193], ⟨areaIndex (0, 1, 2), true, ((mkRat (87171) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [190, 195, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (204379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [188, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (65369) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 178, 8, 194], ⟨areaIndex (1, 3, 6), true, ((mkRat (158889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [191, 8, 27, 6, 194], ⟨areaIndex (3, 4, 6), true, ((mkRat (2403) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [188, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (203593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 187, 29, 201, 197], ⟨areaIndex (4, 8, 9), true, ((mkRat (116289) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [185, 15, 27, 200, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (58097) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 183, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (1771) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [202, 183, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (119581) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 187, 191, 11, 188, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (1758) 15625))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [209, 8, 10, 22, 184, 27, 199], ⟨areaIndex (0, 2, 5), true, ((mkRat (91521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [203, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (165533) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [209, 211, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (128801) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 207], ⟨areaIndex (0, 3, 5), true, ((mkRat (151097) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 214, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (22463) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 210], ⟨areaIndex (0, 8, 9), true, ((mkRat (18657) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [22, 15, 203], ⟨areaIndex (1, 2, 3), true, ((mkRat (344889) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 206], ⟨areaIndex (3, 4, 8), true, ((mkRat (302289) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [196], ⟨areaIndex (2, 3, 8), true, ((mkRat (229383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 178, 214, 193, 201, 198, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (531) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [212, 20, 207, 193, 6, 16, 204], ⟨areaIndex (3, 4, 5), true, ((mkRat (125191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [33, 208, 195, 211, 9, 219, 218], ⟨areaIndex (3, 5, 8), true, ((mkRat (167999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 222, 10, 214, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (160921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 222, 10, 214, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (527771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 222, 10, 214, 6, 205], ⟨areaIndex (0, 4, 5), true, ((mkRat (73099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 222, 10, 214, 34, 219], ⟨areaIndex (2, 5, 8), false, ((mkRat (128547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 216, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (565257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 216, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (107169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 215], ⟨areaIndex (3, 6, 8), false, ((mkRat (214727) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 211, 223], ⟨areaIndex (0, 1, 2), true, ((mkRat (436963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [220, 225, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (204559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [218, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (163533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 178, 8, 224], ⟨areaIndex (1, 3, 6), true, ((mkRat (159139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [221, 8, 27, 6, 224], ⟨areaIndex (3, 4, 6), true, ((mkRat (96291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [218, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (50927) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 216, 29, 231, 227], ⟨areaIndex (4, 8, 9), true, ((mkRat (14553) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [217, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (41831) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [214, 15, 27, 230, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (116401) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 211, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (141831) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [232, 211, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (119781) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 216, 221, 11, 218, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (56331) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [240, 8, 10, 22, 213, 27, 229], ⟨areaIndex (0, 2, 5), true, ((mkRat (183587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [233, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (330941) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [240, 242, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (516149) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 238], ⟨areaIndex (0, 3, 5), true, ((mkRat (302401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 245, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (70171) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 241], ⟨areaIndex (0, 8, 9), true, ((mkRat (149331) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (37803) 125000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [226], ⟨areaIndex (2, 3, 8), true, ((mkRat (57453) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 237, 245, 223, 231, 228, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (21253) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [243, 20, 238, 223, 6, 16, 234], ⟨areaIndex (3, 4, 5), true, ((mkRat (250517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [33, 239, 225, 242, 9, 249, 248], ⟨areaIndex (3, 5, 8), true, ((mkRat (336443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [224, 27, 238, 8, 0, 237], ⟨areaIndex (1, 3, 6), true, ((mkRat (159147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 252, 10, 245, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (32197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 252, 10, 245, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (263663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 252, 10, 245, 6, 235], ⟨areaIndex (0, 4, 5), true, ((mkRat (146279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 252, 10, 245, 34, 249], ⟨areaIndex (2, 5, 8), false, ((mkRat (513949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 247, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (565107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 247, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (13397) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 246], ⟨areaIndex (3, 6, 8), false, ((mkRat (429341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 242, 254], ⟨areaIndex (0, 1, 2), true, ((mkRat (109393) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 256, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (409303) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 253], ⟨areaIndex (1, 2, 3), true, ((mkRat (345147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [248, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (327161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 237, 8, 255], ⟨areaIndex (1, 3, 6), true, ((mkRat (159281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [251, 8, 27, 6, 255], ⟨areaIndex (3, 4, 6), true, ((mkRat (192769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [248, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (203757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 247, 29, 262, 258], ⟨areaIndex (4, 8, 9), true, ((mkRat (11651) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [263, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (209181) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [245, 15, 27, 261, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (23303) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 242, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (141913) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [264, 242, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (7493) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 247, 251, 11, 248, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (112753) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [272, 8, 10, 22, 244, 27, 260], ⟨areaIndex (0, 2, 5), true, ((mkRat (91943) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [265, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (33087) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [272, 274, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (258331) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (60503) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 277, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (280627) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 273], ⟨areaIndex (0, 8, 9), true, ((mkRat (298753) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 268], ⟨areaIndex (3, 4, 8), true, ((mkRat (30251) 100000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [257], ⟨areaIndex (2, 3, 8), true, ((mkRat (230051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 269, 277, 254, 262, 259, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (1063) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [275, 20, 270, 254, 6, 16, 266], ⟨areaIndex (3, 4, 5), true, ((mkRat (250591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [33, 271, 256, 274, 9, 281, 280], ⟨areaIndex (3, 5, 8), true, ((mkRat (336691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [255, 27, 270, 8, 0, 269], ⟨areaIndex (1, 3, 6), true, ((mkRat (79643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 284, 10, 277, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (8051) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 284, 10, 277, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (263539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 284, 10, 277, 6, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (146319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 2, 8, true⟩, [37, 284, 10, 277, 34, 281], ⟨areaIndex (2, 5, 8), false, ((mkRat (64227) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 279, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (70627) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 29, 279, 51, 1, 16, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (107181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 5, false⟩, [37, 29, 279, 51, 277, 278], ⟨areaIndex (3, 5, 9), false, ((mkRat (151021) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 278], ⟨areaIndex (3, 6, 8), false, ((mkRat (429279) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 274, 286], ⟨areaIndex (0, 1, 2), true, ((mkRat (218953) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [282, 288, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (409399) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 285], ⟨areaIndex (1, 2, 3), true, ((mkRat (172643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [280, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (327221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 269, 8, 287], ⟨areaIndex (1, 3, 6), true, ((mkRat (159361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [283, 8, 27, 6, 287], ⟨areaIndex (3, 4, 6), true, ((mkRat (24109) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [280, 3, 18, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (50947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 279, 29, 295, 290], ⟨areaIndex (4, 8, 9), true, ((mkRat (116559) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [296, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (52299) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [277, 15, 27, 294, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (116577) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [16, 274, 6, 14, 1, 21, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (141959) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [297, 274, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (47979) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 279, 283, 11, 280, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (56403) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [305, 8, 10, 22, 276, 27, 293], ⟨areaIndex (0, 2, 5), true, ((mkRat (3681) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [298, 8, 32], ⟨areaIndex (0, 1, 6), false, ((mkRat (33083) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [305, 307, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (103389) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 303], ⟨areaIndex (0, 3, 5), true, ((mkRat (302577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [37, 310, 10], ⟨areaIndex (3, 5, 8), false, ((mkRat (70149) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 306], ⟨areaIndex (0, 8, 9), true, ((mkRat (149403) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 301], ⟨areaIndex (3, 4, 8), true, ((mkRat (302559) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [289], ⟨areaIndex (2, 3, 8), true, ((mkRat (28773) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [302, 292], ⟨areaIndex (1, 5, 9), true, ((mkRat (14743) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [32, 302, 310, 286, 295, 291, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (17011) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [308, 20, 303, 286, 6, 16, 299], ⟨areaIndex (3, 4, 5), true, ((mkRat (250633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [33, 304, 288, 307, 9, 314, 313], ⟨areaIndex (3, 5, 8), true, ((mkRat (336829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [287, 27, 303, 8, 0, 302], ⟨areaIndex (1, 3, 6), true, ((mkRat (159363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 1, true⟩, [37, 318, 10, 310, 0, 3], ⟨areaIndex (0, 1, 5), true, ((mkRat (161039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 3, true⟩, [37, 318, 10, 310, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (26347) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 0, 4, true⟩, [37, 318, 10, 310, 6, 300], ⟨areaIndex (0, 4, 5), true, ((mkRat (73171) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 29, 312, 51, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (564963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 3, 8, true⟩, [40, 27, 23, 22, 41, 311], ⟨areaIndex (3, 6, 8), false, ((mkRat (85849) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 307, 320], ⟨areaIndex (0, 1, 2), true, ((mkRat (438089) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [315, 320, 11], ⟨areaIndex (0, 1, 9), true, ((mkRat (401469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [316, 322, 11], ⟨areaIndex (0, 4, 9), true, ((mkRat (102363) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [22, 15, 319], ⟨areaIndex (1, 2, 3), true, ((mkRat (345363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [313, 0, 16, 9, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (40907) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [317, 8, 27, 6, 321], ⟨areaIndex (3, 4, 6), true, ((mkRat (19293) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 312, 29, 327, 323], ⟨areaIndex (4, 8, 9), true, ((mkRat (29147) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 5), [328, 10, 21, 3, 14, 9, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (209203) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [310, 15, 27, 325, 8, 14, 38], ⟨areaIndex (0, 5, 6), true, ((mkRat (29153) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [329, 307, 9, 14, 3, 21, 32], ⟨areaIndex (2, 5, 8), true, ((mkRat (239961) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [10, 26, 312, 317, 11, 313, 35], ⟨areaIndex (5, 8, 9), true, ((mkRat (112837) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 2 5 8), [334, 8, 10, 22, 309, 27, 324], ⟨areaIndex (0, 2, 5), true, ((mkRat (9207) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [329, 333, 9, 20, 3, 27, 32], ⟨areaIndex (5, 6, 8), true, ((mkRat (77799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [20, 320, 333], ⟨areaIndex (0, 1, 6), true, ((mkRat (370651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [334, 336, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (517101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [330, 35, 8], ⟨areaIndex (0, 4, 6), false, ((mkRat (703791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [27, 8, 333], ⟨areaIndex (0, 3, 5), true, ((mkRat (75653) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [10, 333, 337], ⟨areaIndex (0, 6, 8), true, ((mkRat (36521) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [10, 11, 335], ⟨areaIndex (0, 8, 9), true, ((mkRat (298837) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 331], ⟨areaIndex (3, 4, 8), true, ((mkRat (75647) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 339 (0, 2, 8) true, [((mkRat (-517101) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-823) 1000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 344 (3, 4, 8) false, [((mkRat (-325647) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 338 (0, 1, 6) false, [((mkRat (-370651) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 28 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 331 (4, 8, 9) false, [((mkRat (-29147) 250000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 326 (0, 1, 9) false, [((mkRat (-401469) 1000000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 27 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 341 (0, 3, 5) true, [((mkRat (-75653) 250000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 8 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 340 (0, 4, 6) false, [((mkRat (703791) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 327 (0, 4, 9) false, [((mkRat (-102363) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 332 (1, 3, 5) false, [((mkRat (-209203) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 342 (0, 6, 8) true, [((mkRat (-36521) 100000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 8) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [1, 2]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [6, 9] false), [((mkRat (-93) 125), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.relation (.quad (2, 3, 9, 5) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 12]), (-1, [4, 13]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 343 (0, 8, 9) false, [((mkRat (-298837) 1000000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 2, true, ((mkRat (25437) 250000))⟩,
    ⟨1, 1, true, ((mkRat (517101) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (866383) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (25437) 250000))⟩,
    ⟨4, 9, true, ((mkRat (412351) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (438611) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (877129) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (228359) 250000))⟩,
    ⟨8, 5, false, ((mkRat (590319) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (25361) 62500))⟩,
    ⟨10, 12, false, ((mkRat (880059) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (169193) 200000))⟩,
    ⟨12, 12, true, ((mkRat (87903) 200000))⟩,
    ⟨13, 7, false, ((mkRat (45479) 100000))⟩,
    ⟨14, 5, true, ((mkRat (6503) 20000))⟩,
    ⟨15, 7, true, ((mkRat (67143) 500000))⟩,
    ⟨16, 4, true, ((mkRat (117807) 500000))⟩,
    ⟨17, 6, false, ((mkRat (884271) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (442563) 1000000))⟩,
    ⟨19, 5, false, ((mkRat (582517) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (424109) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (228359) 250000))⟩,
    ⟨22, 2, false, ((mkRat (198301) 500000))⟩,
    ⟨22, 3, false, ((mkRat (198301) 500000))⟩,
    ⟨23, 10, false, ((mkRat (858021) 1000000))⟩,
    ⟨24, 4, false, ((mkRat (6561) 15625))⟩,
    ⟨25, 13, true, ((mkRat (359113) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (155257) 250000))⟩,
    ⟨0, 2, true, ((mkRat (101813) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (108457) 125000))⟩,
    ⟨3, 3, true, ((mkRat (101813) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (206219) 500000))⟩,
    ⟨5, 10, true, ((mkRat (4387) 10000))⟩,
    ⟨6, 9, false, ((mkRat (438509) 500000))⟩,
    ⟨7, 0, false, ((mkRat (456101) 500000))⟩,
    ⟨8, 1, true, ((mkRat (131133) 250000))⟩,
    ⟨8, 5, false, ((mkRat (575093) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (27501) 31250))⟩,
    ⟨11, 13, false, ((mkRat (422913) 500000))⟩,
    ⟨13, 7, false, ((mkRat (413481) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (1633) 5000))⟩,
    ⟨15, 7, true, ((mkRat (136179) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (236279) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (867779) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (223007) 500000))⟩,
    ⟨20, 6, true, ((mkRat (424951) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (456379) 1000000))⟩,
    ⟨21, 1, false, ((mkRat (456101) 500000))⟩,
    ⟨22, 2, false, ((mkRat (198279) 500000))⟩,
    ⟨22, 3, false, ((mkRat (198279) 500000))⟩,
    ⟨23, 10, false, ((mkRat (856781) 1000000))⟩,
    ⟨24, 4, false, ((mkRat (413247) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (183803) 500000))⟩,
    ⟨26, 8, true, ((mkRat (310659) 500000))⟩,
    ⟨0, 2, true, ((mkRat (101951) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (34709) 40000))⟩,
    ⟨3, 3, true, ((mkRat (101951) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (25789) 62500))⟩,
    ⟨5, 10, true, ((mkRat (43889) 100000))⟩,
    ⟨6, 9, false, ((mkRat (438397) 500000))⟩,
    ⟨7, 0, false, ((mkRat (911901) 1000000))⟩,
    ⟨8, 1, true, ((mkRat (65877) 125000))⟩,
    ⟨8, 5, false, ((mkRat (573749) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (109997) 125000))⟩,
    ⟨11, 13, false, ((mkRat (169109) 200000))⟩,
    ⟨28, 12, false, ((mkRat (436403) 500000))⟩,
    ⟨13, 7, false, ((mkRat (102929) 250000))⟩,
    ⟨14, 5, true, ((mkRat (3267) 10000))⟩,
    ⟨15, 7, true, ((mkRat (34081) 250000))⟩,
    ⟨16, 4, true, ((mkRat (47277) 200000))⟩,
    ⟨17, 6, false, ((mkRat (867061) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (425041) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (18407) 40000))⟩,
    ⟨21, 1, false, ((mkRat (911901) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (198233) 500000))⟩,
    ⟨22, 3, false, ((mkRat (198233) 500000))⟩,
    ⟨23, 10, false, ((mkRat (856467) 1000000))⟩,
    ⟨24, 4, false, ((mkRat (82287) 200000))⟩,
    ⟨25, 13, true, ((mkRat (187173) 500000))⟩,
    ⟨26, 8, true, ((mkRat (124323) 200000))⟩],
    [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))]⟩⟩

def bittt_node_rmpppmmpmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmpmStage0SignData1 : List SignStep := (bittt_node_rmpppmmpmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmpmStage0Facts1 : List SFact := bittt_node_rmpppmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage0Facts0
theorem bittt_node_rmpppmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts0 bittt_node_rmpppmmpmStage0SignData1 = some bittt_node_rmpppmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0SignData2 : List SignStep := (bittt_node_rmpppmmpmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmpmStage0Facts2 : List SFact := bittt_node_rmpppmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage0Facts1
theorem bittt_node_rmpppmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts1 bittt_node_rmpppmmpmStage0SignData2 = some bittt_node_rmpppmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0SignData3 : List SignStep := (bittt_node_rmpppmmpmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmpmStage0Facts3 : List SFact := bittt_node_rmpppmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage0Facts2
theorem bittt_node_rmpppmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts2 bittt_node_rmpppmmpmStage0SignData3 = some bittt_node_rmpppmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0SignData4 : List SignStep := (bittt_node_rmpppmmpmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmpmStage0Facts4 : List SFact := bittt_node_rmpppmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage0Facts3
theorem bittt_node_rmpppmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts3 bittt_node_rmpppmmpmStage0SignData4 = some bittt_node_rmpppmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0SignData5 : List SignStep := (bittt_node_rmpppmmpmStage0.signs.drop 32).take 5
def bittt_node_rmpppmmpmStage0Facts5 : List SFact := bittt_node_rmpppmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage0Facts4
theorem bittt_node_rmpppmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts4 bittt_node_rmpppmmpmStage0SignData5 = some bittt_node_rmpppmmpmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts0 bittt_node_rmpppmmpmStage0.signs = some bittt_node_rmpppmmpmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmpmStage0SignData1 ++ (bittt_node_rmpppmmpmStage0SignData2 ++ (bittt_node_rmpppmmpmStage0SignData3 ++ (bittt_node_rmpppmmpmStage0SignData4 ++ (bittt_node_rmpppmmpmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts0 steps = some bittt_node_rmpppmmpmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmpmStage0Signs4_checked (bittt_node_rmpppmmpmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmpmStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Seeds_checked : bittt_node_rmpppmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage0Seeds0_checked, bittt_node_rmpppmmpmStage0Seeds1_checked, bittt_node_rmpppmmpmStage0Seeds2_checked, bittt_node_rmpppmmpmStage0Seeds3_checked, bittt_node_rmpppmmpmStage0Seeds4_checked, bittt_node_rmpppmmpmStage0Seeds5_checked]

def bittt_node_rmpppmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (139010629) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (124226149) 226750000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (73843) 125000))⟩,
    ⟨35, false, ((mkRat (73843) 125000))⟩,
    ⟨39, false, ((mkRat (73843) 125000))⟩,
    ⟨15, true, ((mkRat (147609) 1000000))⟩,
    ⟨45, true, ((mkRat (53953) 500000))⟩,
    ⟨135, true, ((mkRat (26431) 250000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (117221) 1000000))⟩,
    ⟨138, true, ((mkRat (35059) 125000))⟩,
    ⟨136, true, ((mkRat (125899) 1000000))⟩,
    ⟨135, false, ((mkRat (622713) 1000000))⟩,
    ⟨346, true, ((mkRat (37597) 250000))⟩,
    ⟨39, true, ((mkRat (215823) 1000000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨48, true, ((mkRat (189623) 1000000))⟩,
    ⟨25, true, ((mkRat (53901) 500000))⟩,
    ⟨489, true, ((mkRat (9917) 100000))⟩,
    ⟨135, true, ((mkRat (180053) 1000000))⟩,
    ⟨245, true, ((mkRat (117443) 1000000))⟩,
    ⟨457, true, ((mkRat (29341) 250000))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨16, false, ((mkRat (781101) 1000000))⟩,
    ⟨16, true, ((mkRat (333609) 1000000))⟩,
    ⟨46, false, ((mkRat (747963) 1000000))⟩,
    ⟨49, true, ((mkRat (340313) 1000000))⟩,
    ⟨47, true, ((mkRat (31827) 100000))⟩,
    ⟨348, true, ((mkRat (28517) 100000))⟩,
    ⟨457, true, ((mkRat (32203) 200000))⟩,
    ⟨459, true, ((mkRat (137529) 1000000))⟩,
    ⟨345, true, ((mkRat (26903) 125000))⟩,
    ⟨136, true, ((mkRat (86) 625))⟩,
    ⟨346, true, ((mkRat (20727) 125000))⟩,
    ⟨45, true, ((mkRat (135907) 1000000))⟩,
    ⟨345, false, ((mkRat (65707) 125000))⟩,
    ⟨149, true, ((mkRat (51247) 500000))⟩,
    ⟨489, true, ((mkRat (50479) 500000))⟩,
    ⟨359, true, ((mkRat (109139) 1000000))⟩,
    ⟨16, false, ((mkRat (3847) 5000))⟩,
    ⟨46, false, ((mkRat (146507) 200000))⟩,
    ⟨47, true, ((mkRat (194961) 500000))⟩,
    ⟨49, true, ((mkRat (91609) 250000))⟩,
    ⟨123, true, ((mkRat (809) 2500))⟩,
    ⟨348, true, ((mkRat (143479) 500000))⟩,
    ⟨358, true, ((mkRat (295139) 1000000))⟩,
    ⟨134, true, ((mkRat (126659) 1000000))⟩,
    ⟨48, true, ((mkRat (95487) 500000))⟩,
    ⟨25, true, ((mkRat (134469) 1000000))⟩,
    ⟨489, true, ((mkRat (10161) 100000))⟩,
    ⟨135, true, ((mkRat (184201) 1000000))⟩,
    ⟨245, true, ((mkRat (60459) 500000))⟩,
    ⟨589, true, ((mkRat (19243) 200000))⟩,
    ⟨456, true, ((mkRat (98367) 1000000))⟩,
    ⟨15, false, ((mkRat (536799) 1000000))⟩,
    ⟨35, false, ((mkRat (114921) 200000))⟩,
    ⟨89, true, ((mkRat (56443) 200000))⟩,
    ⟨348, true, ((mkRat (28761) 100000))⟩,
    ⟨358, true, ((mkRat (149177) 500000))⟩,
    ⟨457, true, ((mkRat (43787) 250000))⟩,
    ⟨459, true, ((mkRat (4563) 31250))⟩,
    ⟨345, true, ((mkRat (688) 3125))⟩,
    ⟨16, false, ((mkRat (763181) 1000000))⟩,
    ⟨136, true, ((mkRat (142137) 1000000))⟩,
    ⟨35, false, ((mkRat (57139) 100000))⟩,
    ⟨45, true, ((mkRat (136299) 1000000))⟩,
    ⟨345, false, ((mkRat (524949) 1000000))⟩,
    ⟨39, false, ((mkRat (587529) 1000000))⟩,
    ⟨149, true, ((mkRat (51433) 500000))⟩,
    ⟨489, true, ((mkRat (25689) 250000))⟩,
    ⟨359, true, ((mkRat (109493) 1000000))⟩,
    ⟨47, true, ((mkRat (404447) 1000000))⟩,
    ⟨49, true, ((mkRat (75063) 200000))⟩,
    ⟨123, true, ((mkRat (328137) 1000000))⟩,
    ⟨348, true, ((mkRat (72189) 250000))⟩,
    ⟨358, true, ((mkRat (74677) 250000))⟩,
    ⟨346, true, ((mkRat (43059) 250000))⟩,
    ⟨134, true, ((mkRat (63431) 500000))⟩,
    ⟨48, true, ((mkRat (191279) 1000000))⟩,
    ⟨25, true, ((mkRat (27341) 200000))⟩,
    ⟨489, true, ((mkRat (1301) 12500))⟩,
    ⟨135, true, ((mkRat (184623) 1000000))⟩,
    ⟨245, true, ((mkRat (30307) 250000))⟩,
    ⟨589, true, ((mkRat (98487) 1000000))⟩,
    ⟨456, true, ((mkRat (49193) 500000))⟩,
    ⟨15, false, ((mkRat (536377) 1000000))⟩,
    ⟨46, false, ((mkRat (145223) 200000))⟩,
    ⟨35, false, ((mkRat (142759) 250000))⟩,
    ⟨89, true, ((mkRat (284487) 1000000))⟩,
    ⟨348, true, ((mkRat (1813) 6250))⟩,
    ⟨358, true, ((mkRat (15049) 50000))⟩,
    ⟨457, true, ((mkRat (35591) 200000))⟩,
    ⟨459, true, ((mkRat (73937) 500000))⟩,
    ⟨345, true, ((mkRat (222303) 1000000))⟩,
    ⟨16, false, ((mkRat (23801) 31250))⟩,
    ⟨136, true, ((mkRat (71547) 500000))⟩,
    ⟨35, false, ((mkRat (142191) 250000))⟩,
    ⟨45, true, ((mkRat (136387) 1000000))⟩,
    ⟨345, false, ((mkRat (524233) 1000000))⟩,
    ⟨39, false, ((mkRat (585257) 1000000))⟩,
    ⟨149, true, ((mkRat (51503) 500000))⟩,
    ⟨489, true, ((mkRat (52097) 500000))⟩,
    ⟨359, true, ((mkRat (54821) 500000))⟩,
    ⟨47, true, ((mkRat (203671) 500000))⟩,
    ⟨49, true, ((mkRat (377261) 1000000))⟩,
    ⟨123, true, ((mkRat (164547) 500000))⟩,
    ⟨348, true, ((mkRat (145097) 500000))⟩,
    ⟨358, true, ((mkRat (301129) 1000000))⟩,
    ⟨346, true, ((mkRat (86691) 500000))⟩,
    ⟨134, true, ((mkRat (7939) 62500))⟩,
    ⟨48, true, ((mkRat (191523) 1000000))⟩,
    ⟨25, true, ((mkRat (8569) 62500))⟩,
    ⟨489, true, ((mkRat (52577) 500000))⟩,
    ⟨135, true, ((mkRat (23089) 125000))⟩,
    ⟨245, true, ((mkRat (121301) 1000000))⟩,
    ⟨589, true, ((mkRat (49871) 500000))⟩,
    ⟨456, true, ((mkRat (98401) 1000000))⟩,
    ⟨15, false, ((mkRat (16759) 31250))⟩,
    ⟨46, false, ((mkRat (724969) 1000000))⟩,
    ⟨35, false, ((mkRat (113723) 200000))⟩,
    ⟨89, true, ((mkRat (142871) 500000))⟩,
    ⟨348, true, ((mkRat (145577) 500000))⟩,
    ⟨358, true, ((mkRat (18899) 62500))⟩,
    ⟨457, true, ((mkRat (89259) 500000))⟩,
    ⟨459, true, ((mkRat (74149) 500000))⟩,
    ⟨345, true, ((mkRat (22283) 100000))⟩,
    ⟨16, false, ((mkRat (760603) 1000000))⟩,
    ⟨136, true, ((mkRat (71859) 500000))⟩,
    ⟨35, false, ((mkRat (1773) 3125))⟩,
    ⟨45, true, ((mkRat (68229) 500000))⟩,
    ⟨345, false, ((mkRat (261961) 500000))⟩,
    ⟨39, false, ((mkRat (292001) 500000))⟩,
    ⟨149, true, ((mkRat (51549) 500000))⟩,
    ⟨359, true, ((mkRat (10967) 100000))⟩,
    ⟨47, true, ((mkRat (50997) 125000))⟩,
    ⟨49, true, ((mkRat (94439) 250000))⟩,
    ⟨123, true, ((mkRat (164859) 500000))⟩,
    ⟨358, true, ((mkRat (75603) 250000))⟩,
    ⟨346, true, ((mkRat (173897) 1000000))⟩,
    ⟨134, true, ((mkRat (31783) 250000))⟩,
    ⟨48, true, ((mkRat (95843) 500000))⟩,
    ⟨25, true, ((mkRat (68631) 500000))⟩,
    ⟨489, true, ((mkRat (105659) 1000000))⟩,
    ⟨135, true, ((mkRat (18477) 100000))⟩,
    ⟨245, true, ((mkRat (15167) 125000))⟩,
    ⟨589, true, ((mkRat (20053) 200000))⟩,
    ⟨456, true, ((mkRat (98411) 1000000))⟩,
    ⟨15, false, ((mkRat (53623) 100000))⟩,
    ⟨46, false, ((mkRat (362227) 500000))⟩,
    ⟨35, false, ((mkRat (141833) 250000))⟩,
    ⟨89, true, ((mkRat (57253) 200000))⟩,
    ⟨348, true, ((mkRat (291659) 1000000))⟩,
    ⟨358, true, ((mkRat (60587) 200000))⟩,
    ⟨457, true, ((mkRat (178653) 1000000))⟩,
    ⟨459, true, ((mkRat (148431) 1000000))⟩,
    ⟨345, true, ((mkRat (223133) 1000000))⟩,
    ⟨16, false, ((mkRat (190013) 250000))⟩,
    ⟨136, true, ((mkRat (36013) 250000))⟩,
    ⟨35, false, ((mkRat (566809) 1000000))⟩,
    ⟨45, true, ((mkRat (27301) 200000))⟩,
    ⟨345, false, ((mkRat (8184) 15625))⟩,
    ⟨39, false, ((mkRat (583479) 1000000))⟩,
    ⟨149, true, ((mkRat (25787) 250000))⟩,
    ⟨359, true, ((mkRat (27421) 250000))⟩,
    ⟨47, true, ((mkRat (204079) 500000))⟩,
    ⟨49, true, ((mkRat (23621) 62500))⟩,
    ⟨123, true, ((mkRat (82513) 250000))⟩,
    ⟨358, true, ((mkRat (302949) 1000000))⟩,
    ⟨346, true, ((mkRat (43529) 250000))⟩,
    ⟨134, true, ((mkRat (127189) 1000000))⟩,
    ⟨48, true, ((mkRat (47943) 250000))⟩,
    ⟨25, true, ((mkRat (2146) 15625))⟩,
    ⟨489, true, ((mkRat (52933) 500000))⟩,
    ⟨135, true, ((mkRat (184801) 1000000))⟩,
    ⟨245, true, ((mkRat (60677) 500000))⟩,
    ⟨589, true, ((mkRat (100517) 1000000))⟩,
    ⟨456, true, ((mkRat (6151) 62500))⟩,
    ⟨15, false, ((mkRat (536199) 1000000))⟩,
    ⟨46, false, ((mkRat (144847) 200000))⟩,
    ⟨35, false, ((mkRat (113359) 200000))⟩,
    ⟨89, true, ((mkRat (286517) 1000000))⟩,
    ⟨348, true, ((mkRat (145933) 500000))⟩,
    ⟨358, true, ((mkRat (303201) 1000000))⟩,
    ⟨457, true, ((mkRat (22337) 125000))⟩,
    ⟨459, true, ((mkRat (148487) 1000000))⟩,
    ⟨345, true, ((mkRat (55821) 250000))⟩,
    ⟨16, false, ((mkRat (759819) 1000000))⟩,
    ⟨136, true, ((mkRat (72097) 500000))⟩,
    ⟨35, false, ((mkRat (566543) 1000000))⟩,
    ⟨45, true, ((mkRat (13653) 100000))⟩,
    ⟨345, false, ((mkRat (130929) 250000))⟩,
    ⟨39, false, ((mkRat (583227) 1000000))⟩,
    ⟨149, true, ((mkRat (51587) 500000))⟩,
    ⟨359, true, ((mkRat (10969) 100000))⟩,
    ⟨47, true, ((mkRat (204113) 500000))⟩,
    ⟨49, true, ((mkRat (378017) 1000000))⟩,
    ⟨123, true, ((mkRat (165097) 500000))⟩,
    ⟨358, true, ((mkRat (303207) 1000000))⟩,
    ⟨346, true, ((mkRat (87111) 500000))⟩,
    ⟨134, true, ((mkRat (31803) 250000))⟩,
    ⟨48, true, ((mkRat (191807) 1000000))⟩,
    ⟨25, true, ((mkRat (68691) 500000))⟩,
    ⟨489, true, ((mkRat (21193) 200000))⟩,
    ⟨135, true, ((mkRat (92407) 500000))⟩,
    ⟨245, true, ((mkRat (60681) 500000))⟩,
    ⟨589, true, ((mkRat (100637) 1000000))⟩,
    ⟨456, true, ((mkRat (98419) 1000000))⟩,
    ⟨15, false, ((mkRat (268093) 500000))⟩,
    ⟨46, false, ((mkRat (724129) 1000000))⟩,
    ⟨35, false, ((mkRat (566537) 1000000))⟩,
    ⟨89, true, ((mkRat (286637) 1000000))⟩,
    ⟨348, true, ((mkRat (58393) 200000))⟩,
    ⟨358, true, ((mkRat (303327) 1000000))⟩,
    ⟨457, true, ((mkRat (178713) 1000000))⟩,
    ⟨459, true, ((mkRat (148513) 1000000))⟩,
    ⟨345, true, ((mkRat (4467) 20000))⟩,
    ⟨16, false, ((mkRat (189927) 250000))⟩,
    ⟨136, true, ((mkRat (144261) 1000000))⟩,
    ⟨35, false, ((mkRat (566417) 1000000))⟩,
    ⟨45, true, ((mkRat (6827) 50000))⟩,
    ⟨345, false, ((mkRat (523687) 1000000))⟩,
    ⟨39, false, ((mkRat (583107) 1000000))⟩,
    ⟨149, true, ((mkRat (20637) 200000))⟩,
    ⟨359, true, ((mkRat (109693) 1000000))⟩,
    ⟨47, true, ((mkRat (408253) 1000000))⟩,
    ⟨49, true, ((mkRat (378053) 1000000))⟩,
    ⟨123, true, ((mkRat (330261) 1000000))⟩,
    ⟨358, true, ((mkRat (30333) 100000))⟩,
    ⟨346, true, ((mkRat (2723) 15625))⟩,
    ⟨134, true, ((mkRat (127223) 1000000))⟩,
    ⟨48, true, ((mkRat (11989) 62500))⟩,
    ⟨25, true, ((mkRat (687) 5000))⟩,
    ⟨489, true, ((mkRat (106011) 1000000))⟩,
    ⟨135, true, ((mkRat (184821) 1000000))⟩,
    ⟨245, true, ((mkRat (60683) 500000))⟩,
    ⟨589, true, ((mkRat (100693) 1000000))⟩,
    ⟨456, true, ((mkRat (4921) 50000))⟩,
    ⟨15, false, ((mkRat (536179) 1000000))⟩,
    ⟨46, false, ((mkRat (724079) 1000000))⟩,
    ⟨35, false, ((mkRat (283207) 500000))⟩,
    ⟨89, true, ((mkRat (286693) 1000000))⟩,
    ⟨348, true, ((mkRat (292011) 1000000))⟩,
    ⟨358, true, ((mkRat (151693) 500000))⟩,
    ⟨457, true, ((mkRat (1117) 6250))⟩,
    ⟨459, true, ((mkRat (5941) 40000))⟩,
    ⟨345, true, ((mkRat (223381) 1000000))⟩,
    ⟨16, false, ((mkRat (379827) 500000))⟩,
    ⟨136, true, ((mkRat (72147) 500000))⟩,
    ⟨35, false, ((mkRat (283179) 500000))⟩,
    ⟨45, true, ((mkRat (27309) 200000))⟩,
    ⟨345, false, ((mkRat (261837) 500000))⟩,
    ⟨39, false, ((mkRat (583051) 1000000))⟩,
    ⟨149, true, ((mkRat (103191) 1000000))⟩,
    ⟨359, false, ((mkRat (82703) 250000))⟩,
    ⟨359, true, ((mkRat (54847) 500000))⟩,
    ⟨47, true, ((mkRat (81653) 200000))⟩,
    ⟨49, true, ((mkRat (37807) 100000))⟩,
    ⟨123, true, ((mkRat (165147) 500000))⟩,
    ⟨358, true, ((mkRat (303387) 1000000))⟩,
    ⟨346, true, ((mkRat (34859) 200000))⟩,
    ⟨134, true, ((mkRat (31807) 250000))⟩,
    ⟨48, true, ((mkRat (23979) 125000))⟩,
    ⟨25, true, ((mkRat (2147) 15625))⟩,
    ⟨489, true, ((mkRat (106033) 1000000))⟩,
    ⟨135, true, ((mkRat (23103) 125000))⟩,
    ⟨245, true, ((mkRat (15171) 125000))⟩,
    ⟨589, true, ((mkRat (50359) 500000))⟩,
    ⟨46, false, ((mkRat (90507) 125000))⟩,
    ⟨35, false, ((mkRat (566357) 1000000))⟩,
    ⟨89, true, ((mkRat (143359) 500000))⟩,
    ⟨348, true, ((mkRat (292033) 1000000))⟩,
    ⟨358, true, ((mkRat (75853) 250000))⟩,
    ⟨159, true, ((mkRat (1954) 15625))⟩,
    ⟨457, true, ((mkRat (178723) 1000000))⟩,
    ⟨459, true, ((mkRat (148531) 1000000))⟩,
    ⟨345, true, ((mkRat (55849) 250000))⟩,
    ⟨136, true, ((mkRat (144309) 1000000))⟩,
    ⟨45, true, ((mkRat (136547) 1000000))⟩,
    ⟨345, false, ((mkRat (523667) 1000000))⟩,
    ⟨39, false, ((mkRat (291513) 500000))⟩,
    ⟨359, true, ((mkRat (21939) 200000))⟩,
    ⟨19, true, ((mkRat (73133) 200000))⟩,
    ⟨47, true, ((mkRat (40827) 100000))⟩,
    ⟨49, true, ((mkRat (189039) 500000))⟩,
    ⟨123, true, ((mkRat (330309) 1000000))⟩,
    ⟨358, true, ((mkRat (303413) 1000000))⟩,
    ⟨138, true, ((mkRat (310061) 1000000))⟩,
    ⟨48, true, ((mkRat (47959) 250000))⟩,
    ⟨25, true, ((mkRat (34353) 250000))⟩,
    ⟨489, true, ((mkRat (106043) 1000000))⟩,
    ⟨135, true, ((mkRat (7393) 40000))⟩,
    ⟨258, true, ((mkRat (196713) 1000000))⟩,
    ⟨589, true, ((mkRat (10073) 100000))⟩,
    ⟨568, true, ((mkRat (13123) 100000))⟩,
    ⟨28, true, ((mkRat (3417) 8000))⟩,
    ⟨35, false, ((mkRat (566331) 1000000))⟩,
    ⟨68, true, ((mkRat (31723) 100000))⟩,
    ⟨89, true, ((mkRat (28673) 100000))⟩,
    ⟨348, true, ((mkRat (292043) 1000000))⟩,
    ⟨358, true, ((mkRat (12137) 40000))⟩,
    ⟨457, true, ((mkRat (7149) 40000))⟩,
    ⟨136, true, ((mkRat (36079) 250000))⟩,
    ⟨467, true, ((mkRat (116443) 500000))⟩,
    ⟨45, true, ((mkRat (34137) 250000))⟩]
theorem bittt_node_rmpppmmpmStage0Records_eq : bittt_node_rmpppmmpmStage0Records = bittt_node_rmpppmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpmStage0Area0_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area1_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area2_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area3_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area4_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area5_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area6_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area7_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area8_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area9_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area10_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area11_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area12_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area13_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area14_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area15_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area16_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area17_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area18_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area19_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area20_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area21_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area22_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area23_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area24_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area25_checked :
    bittt_node_rmpppmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records (300,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Area_checked :
    bittt_node_rmpppmmpmStage0.area.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 2)] bittt_node_rmpppmmpmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage0Area0_checked, bittt_node_rmpppmmpmStage0Area1_checked, bittt_node_rmpppmmpmStage0Area2_checked, bittt_node_rmpppmmpmStage0Area3_checked, bittt_node_rmpppmmpmStage0Area4_checked, bittt_node_rmpppmmpmStage0Area5_checked, bittt_node_rmpppmmpmStage0Area6_checked, bittt_node_rmpppmmpmStage0Area7_checked, bittt_node_rmpppmmpmStage0Area8_checked, bittt_node_rmpppmmpmStage0Area9_checked, bittt_node_rmpppmmpmStage0Area10_checked, bittt_node_rmpppmmpmStage0Area11_checked, bittt_node_rmpppmmpmStage0Area12_checked, bittt_node_rmpppmmpmStage0Area13_checked, bittt_node_rmpppmmpmStage0Area14_checked, bittt_node_rmpppmmpmStage0Area15_checked, bittt_node_rmpppmmpmStage0Area16_checked, bittt_node_rmpppmmpmStage0Area17_checked, bittt_node_rmpppmmpmStage0Area18_checked, bittt_node_rmpppmmpmStage0Area19_checked, bittt_node_rmpppmmpmStage0Area20_checked, bittt_node_rmpppmmpmStage0Area21_checked, bittt_node_rmpppmmpmStage0Area22_checked, bittt_node_rmpppmmpmStage0Area23_checked, bittt_node_rmpppmmpmStage0Area24_checked, bittt_node_rmpppmmpmStage0Area25_checked]

theorem bittt_node_rmpppmmpmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmpmStage0.coordinate.factors (32,2)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Factors_checked : bittt_node_rmpppmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage0Factors0_checked, bittt_node_rmpppmmpmStage0Factors1_checked, bittt_node_rmpppmmpmStage0Factors2_checked, bittt_node_rmpppmmpmStage0Factors3_checked, bittt_node_rmpppmmpmStage0Factors4_checked]

def bittt_node_rmpppmmpmStage0CutData1 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (3417) 8000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (159859) 1000000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (441077) 500000)), ((mkRat (26883) 31250), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0CutData1 = some bittt_node_rmpppmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData2 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (3417) 8000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (159859) 1000000), (mkRat (585043) 1000000)), ((mkRat (145079) 500000), (mkRat (341379) 500000)), ((mkRat (22581) 62500), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (441077) 500000)), ((mkRat (26883) 31250), 1), ((mkRat (32991) 100000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (277) 320))]
theorem bittt_node_rmpppmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox1 bittt_node_rmpppmmpmStage0CutData2 = some bittt_node_rmpppmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData3 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (3417) 8000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (163877) 1000000), (mkRat (585043) 1000000)), ((mkRat (146933) 500000), (mkRat (341379) 500000)), ((mkRat (22581) 62500), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (441077) 500000)), ((mkRat (26883) 31250), 1), ((mkRat (396013) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (53631) 62500))]
theorem bittt_node_rmpppmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox2 bittt_node_rmpppmmpmStage0CutData3 = some bittt_node_rmpppmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData4 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (3417) 8000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4299) 20000), (mkRat (585043) 1000000)), ((mkRat (146933) 500000), (mkRat (156641) 250000)), ((mkRat (22581) 62500), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (118167) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (441077) 500000)), ((mkRat (26883) 31250), 1), ((mkRat (203611) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (53631) 62500))]
theorem bittt_node_rmpppmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox3 bittt_node_rmpppmmpmStage0CutData4 = some bittt_node_rmpppmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData5 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (469601) 1000000), (mkRat (461683) 500000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (4299) 20000), (mkRat (585043) 1000000)), ((mkRat (146933) 500000), (mkRat (156641) 250000)), ((mkRat (369767) 1000000), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (118167) 200000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (54297) 62500)), ((mkRat (26883) 31250), 1), ((mkRat (416779) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (53631) 62500))]
theorem bittt_node_rmpppmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox4 bittt_node_rmpppmmpmStage0CutData5 = some bittt_node_rmpppmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData6 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (461683) 500000)), ((mkRat (469601) 1000000), (mkRat (461683) 500000)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (4299) 20000), (mkRat (468973) 1000000)), ((mkRat (146933) 500000), (mkRat (156641) 250000)), ((mkRat (369767) 1000000), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (118167) 200000)), ((mkRat (60509) 100000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (414987) 1000000), (mkRat (54297) 62500)), ((mkRat (216199) 250000), 1), ((mkRat (416779) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (53631) 62500))]
theorem bittt_node_rmpppmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox5 bittt_node_rmpppmmpmStage0CutData6 = some bittt_node_rmpppmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData7 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (458623) 500000)), ((mkRat (469601) 1000000), (mkRat (461683) 500000)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (4299) 20000), (mkRat (468973) 1000000)), ((mkRat (146933) 500000), (mkRat (603003) 1000000)), ((mkRat (369767) 1000000), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (118167) 200000)), ((mkRat (60509) 100000), 1), ((mkRat (82193) 200000), (mkRat (13733) 15625)), ((mkRat (425469) 1000000), (mkRat (54297) 62500)), ((mkRat (216199) 250000), 1), ((mkRat (416779) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (53631) 62500))]
theorem bittt_node_rmpppmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox6 bittt_node_rmpppmmpmStage0CutData7 = some bittt_node_rmpppmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData8 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (458623) 500000)), ((mkRat (469601) 1000000), (mkRat (461683) 500000)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (4299) 20000), (mkRat (468973) 1000000)), ((mkRat (300649) 1000000), (mkRat (603003) 1000000)), ((mkRat (369767) 1000000), (mkRat (907) 1000)), ((mkRat (633) 5000), (mkRat (130427) 250000)), ((mkRat (60509) 100000), 1), ((mkRat (82193) 200000), (mkRat (13733) 15625)), ((mkRat (425469) 1000000), (mkRat (54297) 62500)), ((mkRat (216199) 250000), 1), ((mkRat (416779) 1000000), (mkRat (880493) 1000000)), ((mkRat (8091) 25000), (mkRat (854027) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox7 bittt_node_rmpppmmpmStage0CutData8 = some bittt_node_rmpppmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData9 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (458623) 500000)), ((mkRat (469601) 1000000), (mkRat (458623) 500000)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (50359) 500000), (mkRat (91249) 226750)), ((mkRat (55229) 250000), (mkRat (468973) 1000000)), ((mkRat (300649) 1000000), (mkRat (603003) 1000000)), ((mkRat (372643) 1000000), (mkRat (907) 1000)), ((mkRat (65121) 500000), (mkRat (130427) 250000)), ((mkRat (60509) 100000), 1), ((mkRat (82193) 200000), (mkRat (13733) 15625)), ((mkRat (425469) 1000000), (mkRat (54297) 62500)), ((mkRat (216199) 250000), 1), ((mkRat (106107) 250000), (mkRat (880493) 1000000)), ((mkRat (8091) 25000), (mkRat (854027) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox8 bittt_node_rmpppmmpmStage0CutData9 = some bittt_node_rmpppmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData10 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (458623) 500000)), ((mkRat (120197) 250000), (mkRat (458623) 500000)), ((mkRat (50359) 500000), (mkRat (397293) 1000000)), ((mkRat (50359) 500000), (mkRat (397293) 1000000)), ((mkRat (55229) 250000), (mkRat (468973) 1000000)), ((mkRat (300649) 1000000), (mkRat (603003) 1000000)), ((mkRat (372643) 1000000), (mkRat (907) 1000)), ((mkRat (65121) 500000), (mkRat (130427) 250000)), ((mkRat (60509) 100000), 1), ((mkRat (82193) 200000), (mkRat (13733) 15625)), ((mkRat (425469) 1000000), (mkRat (860401) 1000000)), ((mkRat (216199) 250000), 1), ((mkRat (106107) 250000), (mkRat (880493) 1000000)), ((mkRat (8091) 25000), (mkRat (854027) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox9 bittt_node_rmpppmmpmStage0CutData10 = some bittt_node_rmpppmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData11 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (458623) 500000)), ((mkRat (120197) 250000), (mkRat (458623) 500000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (55229) 250000), (mkRat (223337) 500000)), ((mkRat (300649) 1000000), (mkRat (603003) 1000000)), ((mkRat (372643) 1000000), (mkRat (907) 1000)), ((mkRat (65121) 500000), (mkRat (130427) 250000)), ((mkRat (309401) 500000), 1), ((mkRat (82193) 200000), (mkRat (13733) 15625)), ((mkRat (425469) 1000000), (mkRat (860401) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (106107) 250000), (mkRat (880493) 1000000)), ((mkRat (8091) 25000), (mkRat (854027) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox10 bittt_node_rmpppmmpmStage0CutData11 = some bittt_node_rmpppmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData12 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (24041) 50000), (mkRat (458623) 500000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (55229) 250000), (mkRat (223337) 500000)), ((mkRat (300649) 1000000), (mkRat (603003) 1000000)), ((mkRat (372643) 1000000), (mkRat (907) 1000)), ((mkRat (65121) 500000), (mkRat (130427) 250000)), ((mkRat (309401) 500000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (860401) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (106107) 250000), (mkRat (880493) 1000000)), ((mkRat (8091) 25000), (mkRat (854027) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox11 bittt_node_rmpppmmpmStage0CutData12 = some bittt_node_rmpppmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData13 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (24041) 50000), (mkRat (458623) 500000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (55229) 250000), (mkRat (223337) 500000)), ((mkRat (300649) 1000000), (mkRat (148123) 250000)), ((mkRat (372643) 1000000), (mkRat (907) 1000)), ((mkRat (65121) 500000), (mkRat (122531) 250000)), ((mkRat (309401) 500000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (860401) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (106107) 250000), (mkRat (110021) 125000)), ((mkRat (64943) 200000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox12 bittt_node_rmpppmmpmStage0CutData13 = some bittt_node_rmpppmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData14 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (24041) 50000), (mkRat (458623) 500000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (10139) 100000), (mkRat (397293) 1000000)), ((mkRat (221511) 1000000), (mkRat (223337) 500000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (309401) 500000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (860401) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (64943) 200000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox13 bittt_node_rmpppmmpmStage0CutData14 = some bittt_node_rmpppmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData15 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmpmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (240883) 500000), (mkRat (914021) 1000000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (223337) 500000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (309401) 500000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (858639) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (64943) 200000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox14 bittt_node_rmpppmmpmStage0CutData15 = some bittt_node_rmpppmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmpmStage0CutData16 : List Cut := (bittt_node_rmpppmmpmStage0.coordinate.updates.drop 75).take 3
def bittt_node_rmpppmmpmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (240883) 500000), (mkRat (914021) 1000000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (24813) 40000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (858639) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (32543) 100000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0CutBox15 bittt_node_rmpppmmpmStage0CutData16 = some bittt_node_rmpppmmpmStage0CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0.coordinate.updates = some bittt_node_rmpppmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmpmStage0CutData1 ++ (bittt_node_rmpppmmpmStage0CutData2 ++ (bittt_node_rmpppmmpmStage0CutData3 ++ (bittt_node_rmpppmmpmStage0CutData4 ++ (bittt_node_rmpppmmpmStage0CutData5 ++ (bittt_node_rmpppmmpmStage0CutData6 ++ (bittt_node_rmpppmmpmStage0CutData7 ++ (bittt_node_rmpppmmpmStage0CutData8 ++ (bittt_node_rmpppmmpmStage0CutData9 ++ (bittt_node_rmpppmmpmStage0CutData10 ++ (bittt_node_rmpppmmpmStage0CutData11 ++ (bittt_node_rmpppmmpmStage0CutData12 ++ (bittt_node_rmpppmmpmStage0CutData13 ++ (bittt_node_rmpppmmpmStage0CutData14 ++ (bittt_node_rmpppmmpmStage0CutData15 ++ (bittt_node_rmpppmmpmStage0CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpmStage0CutBox16 = bittt_node_rmpppmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0Input updates = some bittt_node_rmpppmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage0Cut15_checked (bittt_node_rmpppmmpmStage0Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmpmStage0Coordinate_checked :
    bittt_node_rmpppmmpmStage0.coordinate.check .bittt bittt_node_rmpppmmpmStage0Input bittt_node_rmpppmmpmStage0Facts5 bittt_node_rmpppmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpmStage0Factors_checked bittt_node_rmpppmmpmStage0Cuts_checked

theorem bittt_node_rmpppmmpmStage0_checked : bittt_node_rmpppmmpmStage0.check .bittt bittt_node_rmpppmmpmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpmStage0Signs_checked bittt_node_rmpppmmpmStage0Area_checked (bittt_node_rmpppmmpmStage0Records_eq ▸ bittt_node_rmpppmmpmStage0Coordinate_checked)

def bittt_node_rmpppmmpmStage1Input : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (240883) 500000), (mkRat (914021) 1000000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (10139) 100000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (24813) 40000), 1), ((mkRat (411869) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (858639) 1000000)), ((mkRat (433069) 500000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (32543) 100000), (mkRat (852461) 1000000))]

def bittt_node_rmpppmmpmStage1Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmpppmmpmStage1SignData1 : List SignStep := (bittt_node_rmpppmmpmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmpmStage1Facts1 : List SFact := bittt_node_rmpppmmpmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage1Facts0
theorem bittt_node_rmpppmmpmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts0 bittt_node_rmpppmmpmStage1SignData1 = some bittt_node_rmpppmmpmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1SignData2 : List SignStep := (bittt_node_rmpppmmpmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmpmStage1Facts2 : List SFact := bittt_node_rmpppmmpmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage1Facts1
theorem bittt_node_rmpppmmpmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts1 bittt_node_rmpppmmpmStage1SignData2 = some bittt_node_rmpppmmpmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1SignData3 : List SignStep := (bittt_node_rmpppmmpmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmpmStage1Facts3 : List SFact := bittt_node_rmpppmmpmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage1Facts2
theorem bittt_node_rmpppmmpmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts2 bittt_node_rmpppmmpmStage1SignData3 = some bittt_node_rmpppmmpmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1SignData4 : List SignStep := (bittt_node_rmpppmmpmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmpmStage1Facts4 : List SFact := bittt_node_rmpppmmpmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage1Facts3
theorem bittt_node_rmpppmmpmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts3 bittt_node_rmpppmmpmStage1SignData4 = some bittt_node_rmpppmmpmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1SignData5 : List SignStep := (bittt_node_rmpppmmpmStage1.signs.drop 32).take 5
def bittt_node_rmpppmmpmStage1Facts5 : List SFact := bittt_node_rmpppmmpmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmpmStage1Facts4
theorem bittt_node_rmpppmmpmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts4 bittt_node_rmpppmmpmStage1SignData5 = some bittt_node_rmpppmmpmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts0 bittt_node_rmpppmmpmStage1.signs = some bittt_node_rmpppmmpmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmpmStage1SignData1 ++ (bittt_node_rmpppmmpmStage1SignData2 ++ (bittt_node_rmpppmmpmStage1SignData3 ++ (bittt_node_rmpppmmpmStage1SignData4 ++ (bittt_node_rmpppmmpmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmpmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts0 steps = some bittt_node_rmpppmmpmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmpmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmpmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmpmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmpmStage1Signs4_checked (bittt_node_rmpppmmpmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmpmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmpmStage1.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Seeds_checked : bittt_node_rmpppmmpmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage1Seeds0_checked, bittt_node_rmpppmmpmStage1Seeds1_checked, bittt_node_rmpppmmpmStage1Seeds2_checked, bittt_node_rmpppmmpmStage1Seeds3_checked, bittt_node_rmpppmmpmStage1Seeds4_checked, bittt_node_rmpppmmpmStage1Seeds5_checked]

def bittt_node_rmpppmmpmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (76864317) 500000000))⟩,
    ⟨18, true, ((mkRat (9247203) 31250000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (36300827217) 250000000000))⟩,
    ⟨34, true, ((mkRat (210629106759) 250000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (823) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (13841577881) 100000000000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (835434388441) 1000000000000))⟩,
    ⟨13, false, ((mkRat (914021) 1000000))⟩,
    ⟨24, false, ((mkRat (914021) 1000000))⟩,
    ⟨28, false, ((mkRat (914021) 1000000))⟩,
    ⟨34, false, ((mkRat (9897200679) 10000000000))⟩,
    ⟨35, false, ((mkRat (57003299971) 100000000000))⟩,
    ⟨38, false, ((mkRat (5979805789) 6250000000))⟩,
    ⟨123, false, ((mkRat (332430870943) 500000000000))⟩,
    ⟨138, false, ((mkRat (81483805779) 100000000000))⟩,
    ⟨235, false, ((mkRat (205164806919) 500000000000))⟩,
    ⟨238, false, ((mkRat (135052975911) 250000000000))⟩,
    ⟨348, false, ((mkRat (68047152389) 100000000000))⟩,
    ⟨12, true, ((mkRat (391931) 1000000))⟩,
    ⟨39, false, ((mkRat (584769) 1000000))⟩,
    ⟨15, true, ((mkRat (153747) 1000000))⟩,
    ⟨135, true, ((mkRat (643) 5000))⟩,
    ⟨345, true, ((mkRat (16079) 100000))⟩,
    ⟨138, true, ((mkRat (19421) 62500))⟩,
    ⟨136, true, ((mkRat (26841) 200000))⟩,
    ⟨346, true, ((mkRat (163687) 1000000))⟩,
    ⟨39, true, ((mkRat (113813) 500000))⟩,
    ⟨48, true, ((mkRat (195251) 1000000))⟩,
    ⟨489, true, ((mkRat (100337) 1000000))⟩,
    ⟨135, true, ((mkRat (202451) 1000000))⟩,
    ⟨56, true, ((mkRat (106857) 1000000))⟩,
    ⟨589, true, ((mkRat (25719) 250000))⟩,
    ⟨258, true, ((mkRat (55857) 250000))⟩,
    ⟨35, false, ((mkRat (557823) 1000000))⟩,
    ⟨16, false, ((mkRat (21463) 31250))⟩,
    ⟨49, true, ((mkRat (350747) 1000000))⟩,
    ⟨35, true, ((mkRat (292857) 1000000))⟩,
    ⟨358, false, ((mkRat (17841) 31250))⟩,
    ⟨89, true, ((mkRat (72219) 250000))⟩,
    ⟨348, true, ((mkRat (286337) 1000000))⟩,
    ⟨238, true, ((mkRat (107957) 1000000))⟩,
    ⟨28, true, ((mkRat (240883) 500000))⟩,
    ⟨358, true, ((mkRat (33367) 100000))⟩,
    ⟨459, true, ((mkRat (150089) 1000000))⟩,
    ⟨345, true, ((mkRat (239413) 1000000))⟩,
    ⟨136, true, ((mkRat (29891) 200000))⟩,
    ⟨15, true, ((mkRat (158033) 1000000))⟩,
    ⟨25, true, ((mkRat (156503) 1000000))⟩,
    ⟨35, false, ((mkRat (530099) 1000000))⟩,
    ⟨45, true, ((mkRat (70829) 500000))⟩,
    ⟨258, false, ((mkRat (534911) 1000000))⟩,
    ⟨39, false, ((mkRat (574893) 1000000))⟩,
    ⟨149, true, ((mkRat (13339) 125000))⟩,
    ⟨489, true, ((mkRat (13179) 125000))⟩,
    ⟨368, false, ((mkRat (434559) 1000000))⟩,
    ⟨12, true, ((mkRat (25471) 62500))⟩,
    ⟨49, true, ((mkRat (384747) 1000000))⟩,
    ⟨123, true, ((mkRat (67091) 200000))⟩,
    ⟨348, true, ((mkRat (36429) 125000))⟩,
    ⟨138, true, ((mkRat (319453) 1000000))⟩,
    ⟨139, true, ((mkRat (48523) 500000))⟩,
    ⟨136, true, ((mkRat (19659) 125000))⟩,
    ⟨346, true, ((mkRat (47453) 250000))⟩,
    ⟨25, true, ((mkRat (80029) 500000))⟩,
    ⟨48, true, ((mkRat (39953) 200000))⟩,
    ⟨489, true, ((mkRat (108971) 1000000))⟩,
    ⟨135, true, ((mkRat (41639) 200000))⟩,
    ⟨56, true, ((mkRat (55489) 500000))⟩,
    ⟨589, true, ((mkRat (108177) 1000000))⟩,
    ⟨258, true, ((mkRat (57501) 250000))⟩,
    ⟨25, true, ((mkRat (43057) 250000))⟩,
    ⟨16, false, ((mkRat (663749) 1000000))⟩,
    ⟨28, true, ((mkRat (7738) 15625))⟩,
    ⟨35, true, ((mkRat (148489) 500000))⟩,
    ⟨358, false, ((mkRat (566791) 1000000))⟩,
    ⟨89, true, ((mkRat (294177) 1000000))⟩,
    ⟨348, true, ((mkRat (294971) 1000000))⟩,
    ⟨238, true, ((mkRat (209089) 1000000))⟩,
    ⟨459, true, ((mkRat (163909) 1000000))⟩,
    ⟨345, true, ((mkRat (124653) 500000))⟩,
    ⟨136, true, ((mkRat (3957) 25000))⟩,
    ⟨346, true, ((mkRat (47887) 250000))⟩,
    ⟨15, true, ((mkRat (159307) 1000000))⟩,
    ⟨45, true, ((mkRat (1439) 10000))⟩,
    ⟨258, false, ((mkRat (65143) 125000))⟩,
    ⟨39, false, ((mkRat (71199) 125000))⟩,
    ⟨149, true, ((mkRat (106963) 1000000))⟩,
    ⟨489, true, ((mkRat (3441) 31250))⟩,
    ⟨368, false, ((mkRat (216153) 500000))⟩,
    ⟨12, true, ((mkRat (84907) 200000))⟩,
    ⟨16, false, ((mkRat (662741) 1000000))⟩,
    ⟨49, true, ((mkRat (400809) 1000000))⟩,
    ⟨123, true, ((mkRat (8607) 25000))⟩,
    ⟨348, true, ((mkRat (18507) 62500))⟩,
    ⟨138, true, ((mkRat (64547) 200000))⟩,
    ⟨48, true, ((mkRat (40293) 200000))⟩,
    ⟨489, true, ((mkRat (113473) 1000000))⟩,
    ⟨135, true, ((mkRat (209093) 1000000))⟩,
    ⟨56, true, ((mkRat (113933) 1000000))⟩,
    ⟨258, true, ((mkRat (58719) 250000))⟩,
    ⟨589, true, ((mkRat (22133) 200000))⟩,
    ⟨25, true, ((mkRat (177071) 1000000))⟩,
    ⟨28, true, ((mkRat (504947) 1000000))⟩,
    ⟨35, true, ((mkRat (299933) 1000000))⟩,
    ⟨358, false, ((mkRat (140959) 250000))⟩,
    ⟨89, true, ((mkRat (59333) 200000))⟩,
    ⟨348, true, ((mkRat (299473) 1000000))⟩,
    ⟨238, true, ((mkRat (27857) 125000))⟩,
    ⟨459, true, ((mkRat (41999) 250000))⟩,
    ⟨345, true, ((mkRat (249991) 1000000))⟩,
    ⟨136, true, ((mkRat (158437) 1000000))⟩,
    ⟨346, true, ((mkRat (47917) 250000))⟩,
    ⟨15, true, ((mkRat (160221) 1000000))⟩,
    ⟨45, true, ((mkRat (2901) 20000))⟩,
    ⟨258, false, ((mkRat (258491) 500000))⟩,
    ⟨39, false, ((mkRat (8861) 15625))⟩,
    ⟨149, true, ((mkRat (53541) 500000))⟩,
    ⟨368, false, ((mkRat (43069) 100000))⟩,
    ⟨12, true, ((mkRat (107573) 250000))⟩,
    ⟨16, false, ((mkRat (82823) 125000))⟩,
    ⟨49, true, ((mkRat (203023) 500000))⟩,
    ⟨123, true, ((mkRat (344437) 1000000))⟩,
    ⟨138, true, ((mkRat (81273) 250000))⟩,
    ⟨48, true, ((mkRat (40537) 200000))⟩,
    ⟨489, true, ((mkRat (57619) 500000))⟩,
    ⟨135, true, ((mkRat (209109) 1000000))⟩,
    ⟨56, true, ((mkRat (115151) 1000000))⟩,
    ⟨258, true, ((mkRat (237043) 1000000))⟩,
    ⟨589, true, ((mkRat (27953) 250000))⟩,
    ⟨25, true, ((mkRat (180301) 1000000))⟩,
    ⟨28, true, ((mkRat (63793) 125000))⟩,
    ⟨35, true, ((mkRat (301151) 1000000))⟩,
    ⟨358, false, ((mkRat (281309) 500000))⟩,
    ⟨89, true, ((mkRat (74453) 250000))⟩,
    ⟨348, true, ((mkRat (150619) 500000))⟩,
    ⟨238, true, ((mkRat (113509) 500000))⟩,
    ⟨459, true, ((mkRat (84629) 500000))⟩,
    ⟨345, true, ((mkRat (6253) 25000))⟩,
    ⟨136, true, ((mkRat (3961) 25000))⟩,
    ⟨346, true, ((mkRat (19169) 100000))⟩,
    ⟨15, true, ((mkRat (80299) 500000))⟩,
    ⟨45, true, ((mkRat (145691) 1000000))⟩,
    ⟨258, false, ((mkRat (257707) 500000))⟩,
    ⟨39, false, ((mkRat (565957) 1000000))⟩,
    ⟨149, true, ((mkRat (1674) 15625))⟩,
    ⟨368, false, ((mkRat (17201) 40000))⟩,
    ⟨12, true, ((mkRat (433899) 1000000))⟩,
    ⟨16, false, ((mkRat (662581) 1000000))⟩,
    ⟨49, true, ((mkRat (407949) 1000000))⟩,
    ⟨123, true, ((mkRat (8611) 25000))⟩,
    ⟨138, true, ((mkRat (32633) 100000))⟩,
    ⟨48, true, ((mkRat (101663) 500000))⟩,
    ⟨489, true, ((mkRat (115973) 1000000))⟩,
    ⟨135, true, ((mkRat (20911) 100000))⟩,
    ⟨56, true, ((mkRat (57913) 500000))⟩,
    ⟨245, true, ((mkRat (17677) 125000))⟩,
    ⟨258, true, ((mkRat (59609) 250000))⟩,
    ⟨589, true, ((mkRat (112307) 1000000))⟩,
    ⟨25, true, ((mkRat (5689) 31250))⟩,
    ⟨28, true, ((mkRat (128371) 250000))⟩,
    ⟨35, true, ((mkRat (150913) 500000))⟩,
    ⟨358, false, ((mkRat (561943) 1000000))⟩,
    ⟨89, true, ((mkRat (298307) 1000000))⟩,
    ⟨348, true, ((mkRat (301973) 1000000))⟩,
    ⟨238, true, ((mkRat (114293) 500000))⟩,
    ⟨459, true, ((mkRat (84861) 500000))⟩,
    ⟨345, true, ((mkRat (62539) 250000))⟩,
    ⟨358, true, ((mkRat (335169) 1000000))⟩,
    ⟨15, true, ((mkRat (160807) 1000000))⟩,
    ⟨35, false, ((mkRat (2643) 5000))⟩,
    ⟨45, true, ((mkRat (36509) 250000))⟩,
    ⟨258, false, ((mkRat (514617) 1000000))⟩,
    ⟨39, false, ((mkRat (282731) 500000))⟩,
    ⟨149, true, ((mkRat (107159) 1000000))⟩,
    ⟨368, false, ((mkRat (85931) 200000))⟩,
    ⟨12, true, ((mkRat (87171) 200000))⟩,
    ⟨49, true, ((mkRat (204379) 500000))⟩,
    ⟨138, true, ((mkRat (65369) 200000))⟩,
    ⟨136, true, ((mkRat (158889) 1000000))⟩,
    ⟨346, true, ((mkRat (2403) 12500))⟩,
    ⟨48, true, ((mkRat (203593) 1000000))⟩,
    ⟨489, true, ((mkRat (116289) 1000000))⟩,
    ⟨56, true, ((mkRat (58097) 500000))⟩,
    ⟨245, true, ((mkRat (1771) 12500))⟩,
    ⟨258, true, ((mkRat (119581) 500000))⟩,
    ⟨589, true, ((mkRat (1758) 15625))⟩,
    ⟨25, true, ((mkRat (91521) 500000))⟩,
    ⟨16, false, ((mkRat (165533) 250000))⟩,
    ⟨28, true, ((mkRat (128801) 250000))⟩,
    ⟨35, true, ((mkRat (151097) 500000))⟩,
    ⟨358, false, ((mkRat (22463) 40000))⟩,
    ⟨89, true, ((mkRat (18657) 62500))⟩,
    ⟨123, true, ((mkRat (344889) 1000000))⟩,
    ⟨348, true, ((mkRat (302289) 1000000))⟩,
    ⟨238, true, ((mkRat (229383) 1000000))⟩,
    ⟨459, true, ((mkRat (531) 3125))⟩,
    ⟨345, true, ((mkRat (125191) 500000))⟩,
    ⟨358, true, ((mkRat (167999) 500000))⟩,
    ⟨15, true, ((mkRat (160921) 1000000))⟩,
    ⟨35, false, ((mkRat (527771) 1000000))⟩,
    ⟨45, true, ((mkRat (73099) 500000))⟩,
    ⟨258, false, ((mkRat (128547) 250000))⟩,
    ⟨39, false, ((mkRat (565257) 1000000))⟩,
    ⟨149, true, ((mkRat (107169) 1000000))⟩,
    ⟨368, false, ((mkRat (214727) 500000))⟩,
    ⟨12, true, ((mkRat (436963) 1000000))⟩,
    ⟨49, true, ((mkRat (204559) 500000))⟩,
    ⟨138, true, ((mkRat (163533) 500000))⟩,
    ⟨136, true, ((mkRat (159139) 1000000))⟩,
    ⟨346, true, ((mkRat (96291) 500000))⟩,
    ⟨48, true, ((mkRat (50927) 250000))⟩,
    ⟨489, true, ((mkRat (14553) 125000))⟩,
    ⟨135, true, ((mkRat (41831) 200000))⟩,
    ⟨56, true, ((mkRat (116401) 1000000))⟩,
    ⟨245, true, ((mkRat (141831) 1000000))⟩,
    ⟨258, true, ((mkRat (119781) 500000))⟩,
    ⟨589, true, ((mkRat (56331) 500000))⟩,
    ⟨25, true, ((mkRat (183587) 1000000))⟩,
    ⟨16, false, ((mkRat (330941) 500000))⟩,
    ⟨28, true, ((mkRat (516149) 1000000))⟩,
    ⟨35, true, ((mkRat (302401) 1000000))⟩,
    ⟨358, false, ((mkRat (70171) 125000))⟩,
    ⟨89, true, ((mkRat (149331) 500000))⟩,
    ⟨348, true, ((mkRat (37803) 125000))⟩,
    ⟨238, true, ((mkRat (57453) 250000))⟩,
    ⟨459, true, ((mkRat (21253) 125000))⟩,
    ⟨345, true, ((mkRat (250517) 1000000))⟩,
    ⟨358, true, ((mkRat (336443) 1000000))⟩,
    ⟨136, true, ((mkRat (159147) 1000000))⟩,
    ⟨15, true, ((mkRat (32197) 200000))⟩,
    ⟨35, false, ((mkRat (263663) 500000))⟩,
    ⟨45, true, ((mkRat (146279) 1000000))⟩,
    ⟨258, false, ((mkRat (513949) 1000000))⟩,
    ⟨39, false, ((mkRat (565107) 1000000))⟩,
    ⟨149, true, ((mkRat (13397) 125000))⟩,
    ⟨368, false, ((mkRat (429341) 1000000))⟩,
    ⟨12, true, ((mkRat (109393) 250000))⟩,
    ⟨49, true, ((mkRat (409303) 1000000))⟩,
    ⟨123, true, ((mkRat (345147) 1000000))⟩,
    ⟨138, true, ((mkRat (327161) 1000000))⟩,
    ⟨136, true, ((mkRat (159281) 1000000))⟩,
    ⟨346, true, ((mkRat (192769) 1000000))⟩,
    ⟨48, true, ((mkRat (203757) 1000000))⟩,
    ⟨489, true, ((mkRat (11651) 100000))⟩,
    ⟨135, true, ((mkRat (209181) 1000000))⟩,
    ⟨56, true, ((mkRat (23303) 200000))⟩,
    ⟨245, true, ((mkRat (141913) 1000000))⟩,
    ⟨258, true, ((mkRat (7493) 31250))⟩,
    ⟨589, true, ((mkRat (112753) 1000000))⟩,
    ⟨25, true, ((mkRat (91943) 500000))⟩,
    ⟨16, false, ((mkRat (33087) 50000))⟩,
    ⟨28, true, ((mkRat (258331) 500000))⟩,
    ⟨35, true, ((mkRat (60503) 200000))⟩,
    ⟨358, false, ((mkRat (280627) 500000))⟩,
    ⟨89, true, ((mkRat (298753) 1000000))⟩,
    ⟨348, true, ((mkRat (30251) 100000))⟩,
    ⟨238, true, ((mkRat (230051) 1000000))⟩,
    ⟨459, true, ((mkRat (1063) 6250))⟩,
    ⟨345, true, ((mkRat (250591) 1000000))⟩,
    ⟨358, true, ((mkRat (336691) 1000000))⟩,
    ⟨136, true, ((mkRat (79643) 500000))⟩,
    ⟨15, true, ((mkRat (8051) 50000))⟩,
    ⟨35, false, ((mkRat (263539) 500000))⟩,
    ⟨45, true, ((mkRat (146319) 1000000))⟩,
    ⟨258, false, ((mkRat (64227) 125000))⟩,
    ⟨39, false, ((mkRat (70627) 125000))⟩,
    ⟨149, true, ((mkRat (107181) 1000000))⟩,
    ⟨359, false, ((mkRat (151021) 500000))⟩,
    ⟨368, false, ((mkRat (429279) 1000000))⟩,
    ⟨12, true, ((mkRat (218953) 500000))⟩,
    ⟨49, true, ((mkRat (409399) 1000000))⟩,
    ⟨123, true, ((mkRat (172643) 500000))⟩,
    ⟨138, true, ((mkRat (327221) 1000000))⟩,
    ⟨136, true, ((mkRat (159361) 1000000))⟩,
    ⟨346, true, ((mkRat (24109) 125000))⟩,
    ⟨48, true, ((mkRat (50947) 250000))⟩,
    ⟨489, true, ((mkRat (116559) 1000000))⟩,
    ⟨135, true, ((mkRat (52299) 250000))⟩,
    ⟨56, true, ((mkRat (116577) 1000000))⟩,
    ⟨245, true, ((mkRat (141959) 1000000))⟩,
    ⟨258, true, ((mkRat (47979) 200000))⟩,
    ⟨589, true, ((mkRat (56403) 500000))⟩,
    ⟨25, true, ((mkRat (3681) 20000))⟩,
    ⟨16, false, ((mkRat (33083) 50000))⟩,
    ⟨28, true, ((mkRat (103389) 200000))⟩,
    ⟨35, true, ((mkRat (302577) 1000000))⟩,
    ⟨358, false, ((mkRat (70149) 125000))⟩,
    ⟨89, true, ((mkRat (149403) 500000))⟩,
    ⟨348, true, ((mkRat (302559) 1000000))⟩,
    ⟨238, true, ((mkRat (28773) 125000))⟩,
    ⟨159, true, ((mkRat (14743) 100000))⟩,
    ⟨459, true, ((mkRat (17011) 100000))⟩,
    ⟨345, true, ((mkRat (250633) 1000000))⟩,
    ⟨358, true, ((mkRat (336829) 1000000))⟩,
    ⟨136, true, ((mkRat (159363) 1000000))⟩,
    ⟨15, true, ((mkRat (161039) 1000000))⟩,
    ⟨35, false, ((mkRat (26347) 50000))⟩,
    ⟨45, true, ((mkRat (73171) 500000))⟩,
    ⟨39, false, ((mkRat (564963) 1000000))⟩,
    ⟨368, false, ((mkRat (85849) 200000))⟩,
    ⟨12, true, ((mkRat (438089) 1000000))⟩,
    ⟨19, true, ((mkRat (401469) 1000000))⟩,
    ⟨49, true, ((mkRat (102363) 250000))⟩,
    ⟨123, true, ((mkRat (345363) 1000000))⟩,
    ⟨138, true, ((mkRat (40907) 125000))⟩,
    ⟨346, true, ((mkRat (19293) 100000))⟩,
    ⟨489, true, ((mkRat (29147) 250000))⟩,
    ⟨135, true, ((mkRat (209203) 1000000))⟩,
    ⟨56, true, ((mkRat (29153) 250000))⟩,
    ⟨258, true, ((mkRat (239961) 1000000))⟩,
    ⟨589, true, ((mkRat (112837) 1000000))⟩,
    ⟨25, true, ((mkRat (9207) 50000))⟩,
    ⟨568, true, ((mkRat (77799) 500000))⟩,
    ⟨16, true, ((mkRat (370651) 1000000))⟩,
    ⟨28, true, ((mkRat (517101) 1000000))⟩,
    ⟨46, false, ((mkRat (703791) 1000000))⟩,
    ⟨35, true, ((mkRat (75653) 250000))⟩,
    ⟨68, true, ((mkRat (36521) 100000))⟩,
    ⟨89, true, ((mkRat (298837) 1000000))⟩,
    ⟨348, true, ((mkRat (75647) 250000))⟩]
theorem bittt_node_rmpppmmpmStage1Records_eq : bittt_node_rmpppmmpmStage1Records = bittt_node_rmpppmmpmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmpmStage1Area0_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area1_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area2_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area3_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area4_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area5_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area6_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area7_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area8_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area9_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area10_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area11_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area12_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area13_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area14_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area15_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area16_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area17_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area18_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area19_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area20_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area21_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area22_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area23_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area24_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area25_checked :
    bittt_node_rmpppmmpmStage1.area.checkSlice .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records (300,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Area_checked :
    bittt_node_rmpppmmpmStage1.area.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmpmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 2)] bittt_node_rmpppmmpmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmpmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage1Area0_checked, bittt_node_rmpppmmpmStage1Area1_checked, bittt_node_rmpppmmpmStage1Area2_checked, bittt_node_rmpppmmpmStage1Area3_checked, bittt_node_rmpppmmpmStage1Area4_checked, bittt_node_rmpppmmpmStage1Area5_checked, bittt_node_rmpppmmpmStage1Area6_checked, bittt_node_rmpppmmpmStage1Area7_checked, bittt_node_rmpppmmpmStage1Area8_checked, bittt_node_rmpppmmpmStage1Area9_checked, bittt_node_rmpppmmpmStage1Area10_checked, bittt_node_rmpppmmpmStage1Area11_checked, bittt_node_rmpppmmpmStage1Area12_checked, bittt_node_rmpppmmpmStage1Area13_checked, bittt_node_rmpppmmpmStage1Area14_checked, bittt_node_rmpppmmpmStage1Area15_checked, bittt_node_rmpppmmpmStage1Area16_checked, bittt_node_rmpppmmpmStage1Area17_checked, bittt_node_rmpppmmpmStage1Area18_checked, bittt_node_rmpppmmpmStage1Area19_checked, bittt_node_rmpppmmpmStage1Area20_checked, bittt_node_rmpppmmpmStage1Area21_checked, bittt_node_rmpppmmpmStage1Area22_checked, bittt_node_rmpppmmpmStage1Area23_checked, bittt_node_rmpppmmpmStage1Area24_checked, bittt_node_rmpppmmpmStage1Area25_checked]

theorem bittt_node_rmpppmmpmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmpmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmpmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmpmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmpmStage1.coordinate.factors (24,5)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Factors_checked : bittt_node_rmpppmmpmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmpmStage1Factors0_checked, bittt_node_rmpppmmpmStage1Factors1_checked, bittt_node_rmpppmmpmStage1Factors2_checked, bittt_node_rmpppmmpmStage1Factors3_checked]

def bittt_node_rmpppmmpmStage1CutData1 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmpmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (914021) 1000000)), ((mkRat (517101) 1000000), (mkRat (914021) 1000000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (150699) 500000), (mkRat (148123) 250000)), ((mkRat (372993) 1000000), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (24813) 40000), 1), ((mkRat (412351) 1000000), (mkRat (877473) 1000000)), ((mkRat (26649) 62500), (mkRat (858639) 1000000)), ((mkRat (866383) 1000000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (32543) 100000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1CutData1 = some bittt_node_rmpppmmpmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData2 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmpmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (228359) 250000)), ((mkRat (517101) 1000000), (mkRat (914021) 1000000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (150699) 500000), (mkRat (590319) 1000000)), ((mkRat (25361) 62500), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (122531) 250000)), ((mkRat (24813) 40000), 1), ((mkRat (412351) 1000000), (mkRat (877129) 1000000)), ((mkRat (438611) 1000000), (mkRat (858639) 1000000)), ((mkRat (866383) 1000000), 1), ((mkRat (425183) 1000000), (mkRat (110021) 125000)), ((mkRat (32543) 100000), (mkRat (852461) 1000000))]
theorem bittt_node_rmpppmmpmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox1 bittt_node_rmpppmmpmStage1CutData2 = some bittt_node_rmpppmmpmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData3 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmpmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (228359) 250000)), ((mkRat (517101) 1000000), (mkRat (914021) 1000000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (221511) 1000000), (mkRat (110271) 250000)), ((mkRat (6503) 20000), (mkRat (590319) 1000000)), ((mkRat (25361) 62500), (mkRat (907) 1000)), ((mkRat (65391) 500000), (mkRat (45479) 100000)), ((mkRat (24813) 40000), 1), ((mkRat (412351) 1000000), (mkRat (877129) 1000000)), ((mkRat (438611) 1000000), (mkRat (858639) 1000000)), ((mkRat (866383) 1000000), 1), ((mkRat (87903) 200000), (mkRat (880059) 1000000)), ((mkRat (32543) 100000), (mkRat (169193) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox2 bittt_node_rmpppmmpmStage1CutData3 = some bittt_node_rmpppmmpmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData4 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmpmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (228359) 250000)), ((mkRat (517101) 1000000), (mkRat (914021) 1000000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (25437) 250000), (mkRat (198421) 500000)), ((mkRat (117807) 500000), (mkRat (110271) 250000)), ((mkRat (6503) 20000), (mkRat (582517) 1000000)), ((mkRat (25361) 62500), (mkRat (884271) 1000000)), ((mkRat (67143) 500000), (mkRat (45479) 100000)), ((mkRat (24813) 40000), 1), ((mkRat (412351) 1000000), (mkRat (877129) 1000000)), ((mkRat (438611) 1000000), (mkRat (858639) 1000000)), ((mkRat (866383) 1000000), 1), ((mkRat (442563) 1000000), (mkRat (880059) 1000000)), ((mkRat (32543) 100000), (mkRat (169193) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox3 bittt_node_rmpppmmpmStage1CutData4 = some bittt_node_rmpppmmpmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData5 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmpmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (228359) 250000)), ((mkRat (517101) 1000000), (mkRat (228359) 250000)), ((mkRat (25437) 250000), (mkRat (198301) 500000)), ((mkRat (25437) 250000), (mkRat (198301) 500000)), ((mkRat (117807) 500000), (mkRat (110271) 250000)), ((mkRat (6503) 20000), (mkRat (582517) 1000000)), ((mkRat (424109) 1000000), (mkRat (884271) 1000000)), ((mkRat (67143) 500000), (mkRat (45479) 100000)), ((mkRat (24813) 40000), 1), ((mkRat (412351) 1000000), (mkRat (877129) 1000000)), ((mkRat (438611) 1000000), (mkRat (858021) 1000000)), ((mkRat (866383) 1000000), 1), ((mkRat (442563) 1000000), (mkRat (880059) 1000000)), ((mkRat (32543) 100000), (mkRat (169193) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox4 bittt_node_rmpppmmpmStage1CutData5 = some bittt_node_rmpppmmpmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData6 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmpmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (228359) 250000)), ((mkRat (517101) 1000000), (mkRat (228359) 250000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (25437) 250000), (mkRat (198301) 500000)), ((mkRat (117807) 500000), (mkRat (6561) 15625)), ((mkRat (6503) 20000), (mkRat (582517) 1000000)), ((mkRat (424109) 1000000), (mkRat (884271) 1000000)), ((mkRat (67143) 500000), (mkRat (45479) 100000)), ((mkRat (155257) 250000), 1), ((mkRat (412351) 1000000), (mkRat (877129) 1000000)), ((mkRat (438611) 1000000), (mkRat (858021) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (442563) 1000000), (mkRat (880059) 1000000)), ((mkRat (359113) 1000000), (mkRat (169193) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox5 bittt_node_rmpppmmpmStage1CutData6 = some bittt_node_rmpppmmpmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData7 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmpmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (517101) 1000000), (mkRat (228359) 250000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (117807) 500000), (mkRat (6561) 15625)), ((mkRat (6503) 20000), (mkRat (582517) 1000000)), ((mkRat (424109) 1000000), (mkRat (884271) 1000000)), ((mkRat (67143) 500000), (mkRat (45479) 100000)), ((mkRat (155257) 250000), 1), ((mkRat (206219) 500000), (mkRat (438509) 500000)), ((mkRat (4387) 10000), (mkRat (858021) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (442563) 1000000), (mkRat (880059) 1000000)), ((mkRat (359113) 1000000), (mkRat (169193) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox6 bittt_node_rmpppmmpmStage1CutData7 = some bittt_node_rmpppmmpmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData8 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmpmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (131133) 250000), (mkRat (228359) 250000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (117807) 500000), (mkRat (6561) 15625)), ((mkRat (6503) 20000), (mkRat (575093) 1000000)), ((mkRat (424109) 1000000), (mkRat (884271) 1000000)), ((mkRat (67143) 500000), (mkRat (413481) 1000000)), ((mkRat (155257) 250000), 1), ((mkRat (206219) 500000), (mkRat (438509) 500000)), ((mkRat (4387) 10000), (mkRat (858021) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (442563) 1000000), (mkRat (27501) 31250)), ((mkRat (359113) 1000000), (mkRat (422913) 500000))]
theorem bittt_node_rmpppmmpmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox7 bittt_node_rmpppmmpmStage1CutData8 = some bittt_node_rmpppmmpmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData9 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmpmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (131133) 250000), (mkRat (228359) 250000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (101813) 1000000), (mkRat (198301) 500000)), ((mkRat (236279) 1000000), (mkRat (6561) 15625)), ((mkRat (1633) 5000), (mkRat (575093) 1000000)), ((mkRat (424109) 1000000), (mkRat (867779) 1000000)), ((mkRat (136179) 1000000), (mkRat (413481) 1000000)), ((mkRat (155257) 250000), 1), ((mkRat (206219) 500000), (mkRat (438509) 500000)), ((mkRat (4387) 10000), (mkRat (858021) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (223007) 500000), (mkRat (27501) 31250)), ((mkRat (359113) 1000000), (mkRat (422913) 500000))]
theorem bittt_node_rmpppmmpmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox8 bittt_node_rmpppmmpmStage1CutData9 = some bittt_node_rmpppmmpmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData10 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmpmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (131133) 250000), (mkRat (456101) 500000)), ((mkRat (101813) 1000000), (mkRat (198279) 500000)), ((mkRat (101813) 1000000), (mkRat (198279) 500000)), ((mkRat (236279) 1000000), (mkRat (6561) 15625)), ((mkRat (1633) 5000), (mkRat (575093) 1000000)), ((mkRat (424951) 1000000), (mkRat (867779) 1000000)), ((mkRat (136179) 1000000), (mkRat (413481) 1000000)), ((mkRat (155257) 250000), 1), ((mkRat (206219) 500000), (mkRat (438509) 500000)), ((mkRat (4387) 10000), (mkRat (858021) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (456379) 1000000), (mkRat (27501) 31250)), ((mkRat (359113) 1000000), (mkRat (422913) 500000))]
theorem bittt_node_rmpppmmpmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox9 bittt_node_rmpppmmpmStage1CutData10 = some bittt_node_rmpppmmpmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData11 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmpmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (131133) 250000), (mkRat (456101) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (101813) 1000000), (mkRat (198279) 500000)), ((mkRat (236279) 1000000), (mkRat (413247) 1000000)), ((mkRat (1633) 5000), (mkRat (575093) 1000000)), ((mkRat (424951) 1000000), (mkRat (867779) 1000000)), ((mkRat (136179) 1000000), (mkRat (413481) 1000000)), ((mkRat (310659) 500000), 1), ((mkRat (206219) 500000), (mkRat (438509) 500000)), ((mkRat (4387) 10000), (mkRat (856781) 1000000)), ((mkRat (108457) 125000), 1), ((mkRat (456379) 1000000), (mkRat (27501) 31250)), ((mkRat (183803) 500000), (mkRat (422913) 500000))]
theorem bittt_node_rmpppmmpmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox10 bittt_node_rmpppmmpmStage1CutData11 = some bittt_node_rmpppmmpmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData12 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmpmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (456101) 500000)), ((mkRat (131133) 250000), (mkRat (456101) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (236279) 1000000), (mkRat (413247) 1000000)), ((mkRat (1633) 5000), (mkRat (575093) 1000000)), ((mkRat (424951) 1000000), (mkRat (867779) 1000000)), ((mkRat (136179) 1000000), (mkRat (413481) 1000000)), ((mkRat (310659) 500000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856781) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (456379) 1000000), (mkRat (27501) 31250)), ((mkRat (183803) 500000), (mkRat (422913) 500000))]
theorem bittt_node_rmpppmmpmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox11 bittt_node_rmpppmmpmStage1CutData12 = some bittt_node_rmpppmmpmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData13 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmpmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (456101) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (236279) 1000000), (mkRat (413247) 1000000)), ((mkRat (1633) 5000), (mkRat (573749) 1000000)), ((mkRat (424951) 1000000), (mkRat (867779) 1000000)), ((mkRat (136179) 1000000), (mkRat (413481) 1000000)), ((mkRat (310659) 500000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856781) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (456379) 1000000), (mkRat (109997) 125000)), ((mkRat (183803) 500000), (mkRat (169109) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox12 bittt_node_rmpppmmpmStage1CutData13 = some bittt_node_rmpppmmpmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData14 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmpmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (456101) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (47277) 200000), (mkRat (413247) 1000000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (424951) 1000000), (mkRat (867779) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (310659) 500000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856781) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (456379) 1000000), (mkRat (436403) 500000)), ((mkRat (183803) 500000), (mkRat (169109) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox13 bittt_node_rmpppmmpmStage1CutData14 = some bittt_node_rmpppmmpmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData15 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmpmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198279) 500000)), ((mkRat (47277) 200000), (mkRat (413247) 1000000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (310659) 500000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856781) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (183803) 500000), (mkRat (169109) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox14 bittt_node_rmpppmmpmStage1CutData15 = some bittt_node_rmpppmmpmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmpmStage1CutData16 : List Cut := (bittt_node_rmpppmmpmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmpmStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (911901) 1000000)), ((mkRat (65877) 125000), (mkRat (911901) 1000000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (101951) 1000000), (mkRat (198233) 500000)), ((mkRat (47277) 200000), (mkRat (82287) 200000)), ((mkRat (3267) 10000), (mkRat (573749) 1000000)), ((mkRat (425041) 1000000), (mkRat (867061) 1000000)), ((mkRat (34081) 250000), (mkRat (102929) 250000)), ((mkRat (124323) 200000), 1), ((mkRat (25789) 62500), (mkRat (438397) 500000)), ((mkRat (43889) 100000), (mkRat (856467) 1000000)), ((mkRat (34709) 40000), 1), ((mkRat (18407) 40000), (mkRat (436403) 500000)), ((mkRat (187173) 500000), (mkRat (169109) 200000))]
theorem bittt_node_rmpppmmpmStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1CutBox15 bittt_node_rmpppmmpmStage1CutData16 = some bittt_node_rmpppmmpmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppmmpmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1.coordinate.updates = some bittt_node_rmpppmmpmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmpmStage1CutData1 ++ (bittt_node_rmpppmmpmStage1CutData2 ++ (bittt_node_rmpppmmpmStage1CutData3 ++ (bittt_node_rmpppmmpmStage1CutData4 ++ (bittt_node_rmpppmmpmStage1CutData5 ++ (bittt_node_rmpppmmpmStage1CutData6 ++ (bittt_node_rmpppmmpmStage1CutData7 ++ (bittt_node_rmpppmmpmStage1CutData8 ++ (bittt_node_rmpppmmpmStage1CutData9 ++ (bittt_node_rmpppmmpmStage1CutData10 ++ (bittt_node_rmpppmmpmStage1CutData11 ++ (bittt_node_rmpppmmpmStage1CutData12 ++ (bittt_node_rmpppmmpmStage1CutData13 ++ (bittt_node_rmpppmmpmStage1CutData14 ++ (bittt_node_rmpppmmpmStage1CutData15 ++ (bittt_node_rmpppmmpmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmpmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmpmStage1CutBox16 = bittt_node_rmpppmmpmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1Input updates = some bittt_node_rmpppmmpmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmpmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmpmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmpmStage1Cut15_checked (bittt_node_rmpppmmpmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppmmpmStage1Coordinate_checked :
    bittt_node_rmpppmmpmStage1.coordinate.check .bittt bittt_node_rmpppmmpmStage1Input bittt_node_rmpppmmpmStage1Facts5 bittt_node_rmpppmmpmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmpmStage1Factors_checked bittt_node_rmpppmmpmStage1Cuts_checked

theorem bittt_node_rmpppmmpmStage1_checked : bittt_node_rmpppmmpmStage1.check .bittt bittt_node_rmpppmmpmStage1Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmpmStage1Signs_checked bittt_node_rmpppmmpmStage1Area_checked (bittt_node_rmpppmmpmStage1Records_eq ▸ bittt_node_rmpppmmpmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
