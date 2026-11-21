module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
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
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 7⟩ ((0, 6, 7), true),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 8⟩ ((1, 6, 8), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 1, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 1, 3, 6, 9⟩ ((5, 6, 9), true)],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (209360021) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 6], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (5631180741) 22675000000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 4, 5) false .box, ((mkRat (79650069249) 226750000000)))], #[⟨.relation (.fan (0, 3, 7) 5), [35, 5, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 2, 0, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (219557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [4, 11, 5, 9, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (17823) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [24, 0, 15, 7, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (13021) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 7⟩), [40, 29, 43, 5, 7], ⟨areaIndex (1, 3, 5), false, ((mkRat (274779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 7, 27, 4, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 37], ⟨areaIndex (1, 3, 4), true, ((mkRat (125763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [20, 41, 13, 5, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (158679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 2, 19, 7, 38], ⟨areaIndex (0, 7, 8), true, ((mkRat (13113) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [12, 11, 20, 2, 13, 7, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (58751) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [43, 47, 7, 13, 2, 20, 29], ⟨areaIndex (2, 5, 7), true, ((mkRat (6959) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [46, 10, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (24571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [49, 5, 41], ⟨areaIndex (0, 1, 3), true, ((mkRat (733561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [45, 4, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (147041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [29, 49, 5, 41, 1, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (227923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [29, 49, 5, 41, 4, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (116017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 5, 0, 3, true⟩, [32, 50, 11, 47, 3, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (520637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [34, 55, 42, 5, 7, 45], ⟨areaIndex (3, 5, 7), true, ((mkRat (241821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 8, false⟩, [34, 55, 42, 5, 8, 25], ⟨areaIndex (3, 5, 8), true, ((mkRat (60239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [56, 26, 10, 6, 34, 54], ⟨areaIndex (0, 4, 6), false, ((mkRat (718613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [56, 26, 10, 6, 52, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (43253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [56, 26, 10, 6, 7, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (167163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [56, 26, 10, 6, 8, 58], ⟨areaIndex (3, 6, 8), true, ((mkRat (5219) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 57, 11, 5, 52, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (22401) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 57, 11, 5, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (96839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 57, 11, 5, 29, 43], ⟨areaIndex (1, 3, 5), false, ((mkRat (461707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [59, 51, 10, 64, 7, 45, 61], ⟨areaIndex (3, 5, 7), true, ((mkRat (254089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [59, 51, 10, 64, 8, 25, 62], ⟨areaIndex (3, 5, 8), true, ((mkRat (253577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [49, 5, 63], ⟨areaIndex (0, 1, 3), true, ((mkRat (369007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 66, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (478961) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (89753) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [5, 2, 68, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (3508) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [45, 68, 46, 7, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (298031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 68, 46, 8, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (295743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 68, 49, 6, 69], ⟨areaIndex (1, 3, 6), true, ((mkRat (188931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [55, 6, 26, 4, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (207779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [66, 6, 26, 7, 69], ⟨areaIndex (3, 6, 7), true, ((mkRat (18409) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [67, 6, 26, 8, 69], ⟨areaIndex (3, 6, 8), true, ((mkRat (183991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 71, 18, 5, 65], ⟨areaIndex (0, 5, 6), true, ((mkRat (5071) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [70, 11, 20, 2, 13, 7, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (243439) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [46, 78, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (99343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [79, 5, 71], ⟨areaIndex (0, 1, 3), true, ((mkRat (746951) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [74, 6, 29], ⟨areaIndex (0, 1, 6), false, ((mkRat (718069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [75, 34, 6], ⟨areaIndex (0, 4, 6), false, ((mkRat (172643) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 78], ⟨areaIndex (0, 3, 5), true, ((mkRat (14371) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 79, 84, 71, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (469141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [82, 18, 78, 71, 4, 46, 75], ⟨areaIndex (3, 4, 5), true, ((mkRat (121829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [82, 18, 78, 71, 7, 72, 76], ⟨areaIndex (3, 5, 7), true, ((mkRat (266223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [82, 18, 78, 71, 8, 73, 77], ⟨areaIndex (3, 5, 8), true, ((mkRat (66457) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [69, 26, 78, 6, 29, 85], ⟨areaIndex (0, 1, 6), false, ((mkRat (702753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [69, 26, 78, 6, 81, 79], ⟨areaIndex (1, 3, 6), true, ((mkRat (12019) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [69, 26, 78, 6, 7, 87], ⟨areaIndex (3, 6, 7), true, ((mkRat (93223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [69, 26, 78, 6, 8, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (18637) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 87, 11, 84, 81, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (114893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 87, 11, 84, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (49169) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 87, 11, 84, 29, 72], ⟨areaIndex (1, 3, 5), false, ((mkRat (108943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 87, 11, 84, 34, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (436659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [83, 80, 78, 94, 7, 45, 91], ⟨areaIndex (3, 5, 7), true, ((mkRat (54701) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [83, 80, 78, 94, 8, 25, 92], ⟨areaIndex (3, 5, 8), true, ((mkRat (272999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [79, 84, 93], ⟨areaIndex (0, 1, 3), true, ((mkRat (152129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 97, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (91909) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 90], ⟨areaIndex (1, 2, 3), true, ((mkRat (5911) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [84, 2, 99, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (7229) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [45, 99, 46, 7, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (304471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 99, 46, 8, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (9441) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [86, 6, 26, 4, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (218911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [97, 6, 26, 7, 100], ⟨areaIndex (3, 6, 7), true, ((mkRat (195797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [98, 6, 26, 8, 100], ⟨areaIndex (3, 6, 8), true, ((mkRat (39139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 102, 18, 84, 95], ⟨areaIndex (0, 5, 6), true, ((mkRat (27677) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [101, 11, 20, 2, 13, 7, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (245473) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [46, 108, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (100511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [109, 84, 102], ⟨areaIndex (0, 1, 3), true, ((mkRat (764221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 108], ⟨areaIndex (0, 3, 5), true, ((mkRat (74177) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [35, 112, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (218171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [96, 109, 39], ⟨areaIndex (1, 3, 4), false, ((mkRat (108491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 109, 112, 102, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (457819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [29, 109, 112, 102, 1, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (213133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [89, 18, 108, 102, 4, 46, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (250687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [89, 18, 108, 102, 7, 103, 106], ⟨areaIndex (3, 5, 7), true, ((mkRat (278847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [89, 18, 108, 102, 8, 104, 107], ⟨areaIndex (3, 5, 8), true, ((mkRat (278403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [34, 117, 94, 112, 30, 114], ⟨areaIndex (1, 4, 5), false, ((mkRat (34469) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [34, 117, 94, 112, 48, 27, 28], ⟨areaIndex (5, 7, 8), true, ((mkRat (51321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [100, 26, 108, 6, 29, 115], ⟨areaIndex (0, 1, 6), false, ((mkRat (687903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [100, 26, 108, 6, 34, 116], ⟨areaIndex (0, 4, 6), false, ((mkRat (676369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [100, 26, 108, 6, 111, 109], ⟨areaIndex (1, 3, 6), true, ((mkRat (40867) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [100, 26, 108, 6, 7, 118], ⟨areaIndex (3, 6, 7), true, ((mkRat (196879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [100, 26, 108, 6, 8, 119], ⟨areaIndex (3, 6, 8), true, ((mkRat (196789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 118, 11, 112, 111, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (118219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 118, 11, 112, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (199983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [35, 118, 11, 112, 8, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (125233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 118, 11, 112, 29, 103], ⟨areaIndex (1, 3, 5), false, ((mkRat (26179) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 2, 7, true⟩, [35, 118, 11, 112, 32, 22], ⟨areaIndex (2, 5, 7), false, ((mkRat (455511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 118, 11, 112, 34, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (21117) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [123, 110, 108, 128, 7, 45, 125], ⟨areaIndex (3, 5, 7), true, ((mkRat (284697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [123, 110, 108, 128, 8, 25, 126], ⟨areaIndex (3, 5, 8), true, ((mkRat (71033) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [109, 112, 127], ⟨areaIndex (0, 1, 3), true, ((mkRat (778619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 133, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (448353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [134, 112, 129], ⟨areaIndex (0, 3, 8), true, ((mkRat (706073) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 124], ⟨areaIndex (1, 2, 3), true, ((mkRat (78067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [112, 2, 135, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (238059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [45, 135, 46, 7, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (61917) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 135, 46, 137, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (154351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [117, 6, 26, 4, 136], ⟨areaIndex (3, 4, 6), true, ((mkRat (225833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [133, 6, 26, 7, 136], ⟨areaIndex (3, 6, 7), true, ((mkRat (203007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [134, 6, 26, 137, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (102697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 139, 18, 112, 130], ⟨areaIndex (0, 5, 6), true, ((mkRat (118733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [134, 11, 112, 121, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (65177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [131, 130, 133, 13, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (294481) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [138, 11, 20, 2, 13, 7, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (123371) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [46, 145, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (1269) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [148, 112, 139], ⟨areaIndex (0, 1, 3), true, ((mkRat (781509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 145], ⟨areaIndex (0, 3, 5), true, ((mkRat (304733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [35, 151, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (428317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [134, 151, 146], ⟨areaIndex (0, 3, 8), true, ((mkRat (719219) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [132, 148, 120], ⟨areaIndex (1, 3, 4), false, ((mkRat (16259) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 7)), [152, 148, 147], ⟨areaIndex (1, 3, 7), false, ((mkRat (770537) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 7)), [20, 131, 133], ⟨areaIndex (2, 3, 7), true, ((mkRat (54093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 148, 151, 139, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (17941) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [29, 148, 151, 139, 1, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (208153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [122, 18, 145, 139, 4, 46, 142], ⟨areaIndex (3, 4, 5), true, ((mkRat (256691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [122, 18, 145, 139, 7, 140, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (287781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [122, 18, 145, 139, 153, 141, 144], ⟨areaIndex (3, 5, 8), true, ((mkRat (29269) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [34, 159, 128, 151, 30, 154], ⟨areaIndex (1, 4, 5), false, ((mkRat (329837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [34, 159, 128, 151, 48, 27, 28], ⟨areaIndex (5, 7, 8), true, ((mkRat (102873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [136, 26, 145, 6, 29, 157], ⟨areaIndex (0, 1, 6), false, ((mkRat (84773) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [136, 26, 145, 6, 34, 158], ⟨areaIndex (0, 4, 6), false, ((mkRat (16661) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [136, 26, 145, 6, 150, 148], ⟨areaIndex (1, 3, 6), true, ((mkRat (42657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [136, 26, 145, 6, 7, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (101823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [136, 26, 145, 6, 153, 161], ⟨areaIndex (3, 6, 8), true, ((mkRat (26237) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 160, 11, 151, 150, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (242453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 160, 11, 151, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (5071) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 160, 11, 151, 29, 140], ⟨areaIndex (1, 3, 5), false, ((mkRat (80861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 2, 7, true⟩, [35, 160, 11, 151, 32, 156], ⟨areaIndex (2, 5, 7), false, ((mkRat (445231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 160, 11, 151, 34, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (409969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [35, 160, 11, 151, 36, 27], ⟨areaIndex (3, 5, 8), false, ((mkRat (232443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [165, 149, 145, 170, 7, 45, 167], ⟨areaIndex (3, 5, 7), true, ((mkRat (58463) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [165, 149, 145, 170, 153, 25, 168], ⟨areaIndex (3, 5, 8), true, ((mkRat (299793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [148, 151, 169], ⟨areaIndex (0, 1, 3), true, ((mkRat (99241) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 175, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (88147) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [176, 151, 146], ⟨areaIndex (0, 3, 8), true, ((mkRat (4593) 6250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 166], ⟨areaIndex (1, 2, 3), true, ((mkRat (79857) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [151, 2, 177, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (243851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [179, 11, 151, 48, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (13111) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [45, 177, 46, 7, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (313941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 177, 46, 179, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (63333) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [159, 6, 26, 4, 178], ⟨areaIndex (3, 4, 6), true, ((mkRat (57751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [175, 6, 26, 7, 178], ⟨areaIndex (3, 6, 7), true, ((mkRat (208123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [176, 6, 26, 179, 178], ⟨areaIndex (3, 6, 8), true, ((mkRat (218327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 181, 18, 151, 171], ⟨areaIndex (0, 5, 6), true, ((mkRat (126187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [174, 158, 159, 182, 151], ⟨areaIndex (4, 5, 8), false, ((mkRat (524657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [176, 11, 151, 163, 152], ⟨areaIndex (0, 5, 8), true, ((mkRat (34571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [172, 171, 175, 13, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (136939) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 2, 19, 7, 155], ⟨areaIndex (0, 7, 8), true, ((mkRat (134299) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [180, 11, 20, 2, 13, 7, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (49537) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [46, 188, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (102457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [193, 151, 181], ⟨areaIndex (0, 1, 3), true, ((mkRat (796269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (312187) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [175, 196, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (348751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [35, 196, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (420863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [176, 196, 190], ⟨areaIndex (0, 3, 8), true, ((mkRat (93783) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [189, 158, 190], ⟨areaIndex (0, 4, 8), false, ((mkRat (802679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [173, 193, 162], ⟨areaIndex (1, 3, 4), false, ((mkRat (492121) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 7)), [198, 193, 191], ⟨areaIndex (1, 3, 7), false, ((mkRat (360467) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 7)), [20, 172, 175], ⟨areaIndex (2, 3, 7), true, ((mkRat (31521) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 193, 196, 181, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (6877) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [29, 193, 196, 181, 1, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (50911) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [164, 18, 188, 181, 4, 46, 185], ⟨areaIndex (3, 4, 5), true, ((mkRat (261281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [164, 18, 188, 181, 197, 183, 186], ⟨areaIndex (3, 5, 7), true, ((mkRat (294921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [164, 18, 188, 181, 199, 184, 187], ⟨areaIndex (3, 5, 8), true, ((mkRat (309569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [34, 206, 170, 196, 30, 201], ⟨areaIndex (1, 4, 5), false, ((mkRat (156753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [34, 206, 170, 196, 192, 27, 28], ⟨areaIndex (5, 7, 8), true, ((mkRat (25971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [178, 26, 188, 6, 29, 204], ⟨areaIndex (0, 1, 6), false, ((mkRat (13417) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [178, 26, 188, 6, 34, 205], ⟨areaIndex (0, 4, 6), false, ((mkRat (329461) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [178, 26, 188, 6, 195, 193], ⟨areaIndex (1, 3, 6), true, ((mkRat (44057) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [178, 26, 188, 6, 197, 207], ⟨areaIndex (3, 6, 7), true, ((mkRat (52353) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [178, 26, 188, 6, 199, 208], ⟨areaIndex (3, 6, 8), true, ((mkRat (55909) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 207, 11, 196, 195, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (247893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 207, 11, 196, 4, 53], ⟨areaIndex (0, 4, 5), true, ((mkRat (205493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 207, 11, 196, 29, 183], ⟨areaIndex (1, 3, 5), false, ((mkRat (390841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 2, 7, true⟩, [35, 207, 11, 196, 32, 203], ⟨areaIndex (2, 5, 7), false, ((mkRat (87051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 207, 11, 196, 34, 45], ⟨areaIndex (3, 4, 5), false, ((mkRat (199239) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [35, 207, 11, 196, 36, 27], ⟨areaIndex (3, 5, 8), false, ((mkRat (455359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [36, 208, 190, 196, 1, 46, 17], ⟨areaIndex (1, 4, 5), true, ((mkRat (19541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [212, 194, 188, 217, 197, 45, 214], ⟨areaIndex (3, 5, 7), true, ((mkRat (299221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [212, 194, 188, 217, 199, 25, 215], ⟨areaIndex (3, 5, 8), true, ((mkRat (79031) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [193, 196, 216], ⟨areaIndex (0, 1, 3), true, ((mkRat (161553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [223, 196, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (88051) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 223, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (433829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [224, 196, 190], ⟨areaIndex (0, 3, 8), true, ((mkRat (153319) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 213], ⟨areaIndex (1, 2, 3), true, ((mkRat (81257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [196, 2, 225, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (249187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [229, 222, 13, 46, 218], ⟨areaIndex (1, 2, 4), true, ((mkRat (13149) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [45, 225, 46, 226, 34], ⟨areaIndex (1, 3, 7), true, ((mkRat (159599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 225, 46, 228, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (324583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [206, 6, 26, 4, 227], ⟨areaIndex (3, 4, 6), true, ((mkRat (47133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 226, 27, 4, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (28509) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [223, 6, 26, 226, 227], ⟨areaIndex (3, 6, 7), true, ((mkRat (53787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [224, 6, 26, 228, 227], ⟨areaIndex (3, 6, 8), true, ((mkRat (116051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 200], ⟨areaIndex (1, 3, 4), true, ((mkRat (8089) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 201], ⟨areaIndex (0, 4, 8), true, ((mkRat (211099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [20, 230, 13, 196, 218], ⟨areaIndex (0, 2, 5), true, ((mkRat (50433) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 230, 18, 196, 218], ⟨areaIndex (0, 5, 6), true, ((mkRat (66789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [221, 204, 193, 190, 196], ⟨areaIndex (1, 5, 8), false, ((mkRat (532263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [221, 205, 206, 190, 196], ⟨areaIndex (4, 5, 8), false, ((mkRat (23917) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [224, 11, 196, 210, 198], ⟨areaIndex (0, 5, 8), true, ((mkRat (73457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 7⟩), [219, 218, 223, 13, 20], ⟨areaIndex (1, 5, 7), false, ((mkRat (509993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 2, 19, 226, 202], ⟨areaIndex (0, 7, 8), true, ((mkRat (72441) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [229, 11, 20, 2, 13, 226, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (3119) 12500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [238, 240, 4, 13, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (68261) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [232, 240, 226, 13, 2, 20, 29], ⟨areaIndex (2, 5, 7), true, ((mkRat (262823) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [25, 240, 239, 20, 228, 248, 34], ⟨areaIndex (2, 5, 8), true, ((mkRat (58987) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [238, 241, 4, 18, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (25969) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [232, 241, 226, 18, 2, 26, 29], ⟨areaIndex (5, 6, 7), true, ((mkRat (9193) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [247, 196, 230], ⟨areaIndex (0, 1, 3), true, ((mkRat (405447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [247, 196, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (438293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [242, 254, 244], ⟨areaIndex (0, 1, 8), false, ((mkRat (411821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [249, 240, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (151997) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [235, 4, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (148549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 241], ⟨areaIndex (0, 3, 5), true, ((mkRat (159789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [223, 258, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (711799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [35, 258, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (12921) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [224, 258, 244], ⟨areaIndex (0, 3, 8), true, ((mkRat (97827) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [243, 205, 244], ⟨areaIndex (0, 4, 8), false, ((mkRat (369357) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 241, 252], ⟨areaIndex (0, 6, 7), true, ((mkRat (186833) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [220, 247, 209], ⟨areaIndex (1, 3, 4), false, ((mkRat (7226) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 7)), [260, 247, 245], ⟨areaIndex (1, 3, 7), false, ((mkRat (134789) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [221, 247, 242], ⟨areaIndex (1, 3, 8), false, ((mkRat (369051) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 7)), [20, 219, 223], ⟨areaIndex (2, 3, 7), true, ((mkRat (71483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 247, 258, 230, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (215451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [29, 247, 258, 230, 1, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (79491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [29, 247, 258, 230, 257, 16, 235], ⟨areaIndex (4, 5, 7), true, ((mkRat (11987) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [211, 18, 241, 230, 4, 238, 234], ⟨areaIndex (3, 4, 5), true, ((mkRat (2137) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [211, 18, 241, 230, 259, 232, 236], ⟨areaIndex (3, 5, 7), true, ((mkRat (76179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [211, 18, 241, 230, 261, 233, 237], ⟨areaIndex (3, 5, 8), true, ((mkRat (163417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 5, 1, 4, true⟩, [33, 250, 244, 240, 1, 231, 17], ⟨areaIndex (1, 4, 5), true, ((mkRat (49327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 4, false⟩, [34, 271, 217, 258, 30, 264], ⟨areaIndex (1, 4, 5), false, ((mkRat (297203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [34, 271, 217, 258, 255, 266, 17], ⟨areaIndex (1, 5, 8), false, ((mkRat (510417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [34, 271, 217, 258, 246, 27, 28], ⟨areaIndex (5, 7, 8), true, ((mkRat (106979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [227, 26, 241, 6, 29, 268], ⟨areaIndex (0, 1, 6), false, ((mkRat (663633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [227, 26, 241, 6, 34, 269], ⟨areaIndex (0, 4, 6), false, ((mkRat (325761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [227, 26, 241, 6, 253, 247], ⟨areaIndex (1, 3, 6), true, ((mkRat (227321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [227, 26, 241, 6, 259, 272], ⟨areaIndex (3, 6, 7), true, ((mkRat (21791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [227, 26, 241, 6, 261, 273], ⟨areaIndex (3, 6, 8), true, ((mkRat (29729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 5, 7, false⟩, [227, 26, 241, 6, 11, 260], ⟨areaIndex (5, 6, 7), false, ((mkRat (27033) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 272, 11, 258, 253, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (126643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [35, 272, 11, 258, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (214167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 272, 11, 258, 4, 257], ⟨areaIndex (0, 4, 5), true, ((mkRat (209291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 272, 11, 258, 29, 232], ⟨areaIndex (1, 3, 5), false, ((mkRat (377051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 2, 7, true⟩, [35, 272, 11, 258, 32, 267], ⟨areaIndex (2, 5, 7), false, ((mkRat (212731) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 272, 11, 258, 34, 235], ⟨areaIndex (3, 4, 5), false, ((mkRat (192959) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [35, 272, 11, 258, 36, 27], ⟨areaIndex (3, 5, 8), false, ((mkRat (445913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [279, 251, 241, 286, 259, 235, 281], ⟨areaIndex (3, 5, 7), true, ((mkRat (310427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [279, 251, 241, 286, 261, 25, 282], ⟨areaIndex (3, 5, 8), true, ((mkRat (33313) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 3, 2, 5, 1), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 5, 8) false .box), ((mkRat (193735511083) 250000000000))⟩, ⟨.seed (.cost (1, 5, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 5) false .box), ((mkRat (72349496259) 113375000000))⟩⟩) ⟨areaIndex (1, 3, 8), areaIndex (1, 5, 8), areaIndex (3, 5, 8), (mkRat (20164) 15625)⟩, [290, 276], ⟨areaIndex (1, 3, 8), false, ((mkRat (737681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [247, 258, 284], ⟨areaIndex (0, 1, 3), true, ((mkRat (51399) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [285, 26, 6], ⟨areaIndex (0, 5, 6), false, ((mkRat (121167) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [291, 258, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (144601) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 291, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (422623) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [292, 258, 244], ⟨areaIndex (0, 3, 8), true, ((mkRat (399811) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 14, 280], ⟨areaIndex (1, 2, 3), true, ((mkRat (413321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [258, 2, 294, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (254579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [233, 1, 17, 294, 255], ⟨areaIndex (1, 3, 4), true, ((mkRat (129507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 294, 301, 298, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (335907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [27, 294, 302, 296, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (165851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [271, 6, 26, 4, 297], ⟨areaIndex (3, 4, 6), true, ((mkRat (152) 625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 296, 27, 4, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (290479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [291, 6, 26, 296, 297], ⟨areaIndex (3, 6, 7), true, ((mkRat (227411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [292, 6, 26, 298, 297], ⟨areaIndex (3, 6, 8), true, ((mkRat (124633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [267, 292, 20, 27, 260], ⟨areaIndex (2, 3, 8), true, ((mkRat (8897) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 262], ⟨areaIndex (1, 3, 4), true, ((mkRat (140631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (56159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [20, 300, 13, 258, 287], ⟨areaIndex (0, 2, 5), true, ((mkRat (167) 625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 300, 18, 258, 287], ⟨areaIndex (0, 5, 6), true, ((mkRat (8851) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [290, 268, 247, 244, 258], ⟨areaIndex (1, 5, 8), false, ((mkRat (243269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [290, 269, 271, 244, 258], ⟨areaIndex (4, 5, 8), false, ((mkRat (13493) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [292, 11, 258, 277, 260], ⟨areaIndex (0, 5, 8), true, ((mkRat (78807) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [20, 274, 271, 13, 287], ⟨areaIndex (2, 4, 5), true, ((mkRat (27777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 7⟩), [288, 289, 316, 291, 20], ⟨areaIndex (4, 5, 7), false, ((mkRat (216989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [27, 2, 19, 296, 265], ⟨areaIndex (0, 7, 8), true, ((mkRat (3151) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [299, 11, 20, 2, 13, 296, 32], ⟨areaIndex (1, 3, 5), true, ((mkRat (252223) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 5 6), [13, 263, 23, 2, 14, 11, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (4667) 50000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [309, 311, 4, 13, 1, 20, 29], ⟨areaIndex (2, 4, 5), true, ((mkRat (70731) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [25, 311, 310, 20, 298, 321, 34], ⟨areaIndex (2, 5, 8), true, ((mkRat (126261) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 4 8), [1, 292, 17, 258, 310, 319, 289], ⟨areaIndex (0, 1, 8), true, ((mkRat (152053) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [294, 28, 298, 16, 323, 305, 293], ⟨areaIndex (0, 4, 7), true, ((mkRat (81059) 250000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 5 8), [20, 28, 322, 305, 308, 270, 290], ⟨areaIndex (2, 4, 7), true, ((mkRat (299221) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [309, 312, 4, 320, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (26697) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [303, 312, 296, 320, 2, 26, 29], ⟨areaIndex (5, 6, 7), true, ((mkRat (767) 5000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 7), [296, 23, 256, 26, 31, 283, 295], ⟨areaIndex (2, 3, 7), true, ((mkRat (151663) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 2 3 4 7), [305, 23, 325, 26, 328, 326, 283], ⟨areaIndex (2, 3, 4), true, ((mkRat (328477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [319, 258, 300], ⟨areaIndex (0, 1, 3), true, ((mkRat (41319) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [319, 258, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (428199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [313, 331, 315], ⟨areaIndex (0, 1, 8), false, ((mkRat (757123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 312], ⟨areaIndex (0, 3, 5), true, ((mkRat (5119) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [291, 333, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (731043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [35, 333, 11], ⟨areaIndex (3, 5, 7), false, ((mkRat (202717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [292, 333, 315], ⟨areaIndex (0, 3, 8), true, ((mkRat (20459) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [314, 269, 315], ⟨areaIndex (0, 4, 8), false, ((mkRat (671617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [11, 312, 327], ⟨areaIndex (0, 6, 7), true, ((mkRat (24251) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [289, 319, 275], ⟨areaIndex (1, 3, 4), false, ((mkRat (215449) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 8)), [290, 319, 313], ⟨areaIndex (1, 3, 8), false, ((mkRat (170057) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 7)), [271, 335, 317], ⟨areaIndex (3, 4, 7), false, ((mkRat (572287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 319, 333, 300, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (420161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [29, 319, 333, 300, 310, 17, 25], ⟨areaIndex (4, 5, 8), true, ((mkRat (173553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [278, 320, 312, 300, 4, 309, 304], ⟨areaIndex (3, 4, 5), true, ((mkRat (27807) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [278, 320, 312, 300, 334, 303, 306], ⟨areaIndex (3, 5, 7), true, ((mkRat (160251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [278, 320, 312, 300, 336, 302, 307], ⟨areaIndex (3, 5, 8), true, ((mkRat (347797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 344, 286, 333, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (77133) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [34, 344, 286, 333, 332, 340, 17], ⟨areaIndex (1, 5, 8), false, ((mkRat (229973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [34, 344, 286, 333, 318, 27, 28], ⟨areaIndex (5, 7, 8), true, ((mkRat (55553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [297, 26, 312, 6, 29, 342], ⟨areaIndex (0, 1, 6), false, ((mkRat (13047) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [297, 26, 312, 6, 34, 347], ⟨areaIndex (0, 4, 6), false, ((mkRat (639917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [297, 26, 312, 6, 334, 345], ⟨areaIndex (3, 6, 7), true, ((mkRat (57849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [297, 26, 312, 6, 336, 346], ⟨areaIndex (3, 6, 8), true, ((mkRat (256617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 345, 11, 333, 330, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (8097) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 345, 11, 333, 4, 324], ⟨areaIndex (0, 4, 5), true, ((mkRat (44589) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 3, false⟩, [35, 345, 11, 333, 29, 303], ⟨areaIndex (1, 3, 5), false, ((mkRat (71851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 345, 11, 333, 34, 305], ⟨areaIndex (3, 4, 5), false, ((mkRat (2321) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [35, 345, 11, 333, 36, 27], ⟨areaIndex (3, 5, 8), false, ((mkRat (10891) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 7, false⟩, [35, 352, 338, 6, 35], ⟨areaIndex (0, 6, 7), false, ((mkRat (250827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [36, 346, 315, 333, 1, 309, 17], ⟨areaIndex (1, 4, 5), true, ((mkRat (100797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [351, 326, 312, 355, 334, 305, 352], ⟨areaIndex (3, 5, 7), true, ((mkRat (327851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [351, 326, 312, 355, 336, 25, 353], ⟨areaIndex (3, 5, 8), true, ((mkRat (22207) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(8, 3, 2, 5, 1), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 2, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 5, 8) false .box), ((mkRat (193735511083) 250000000000))⟩, ⟨.seed (.cost (1, 5, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 3, 5) false .box), ((mkRat (72349496259) 113375000000))⟩⟩) ⟨areaIndex (1, 3, 8), areaIndex (1, 5, 8), areaIndex (3, 5, 8), (mkRat (20164) 15625)⟩, [358, 348], ⟨areaIndex (1, 3, 8), false, ((mkRat (676891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [319, 333, 354], ⟨areaIndex (0, 1, 3), true, ((mkRat (838943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [361, 333, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (748467) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [35, 361, 11], ⟨areaIndex (0, 3, 5), false, ((mkRat (405199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [362, 333, 315], ⟨areaIndex (0, 3, 8), true, ((mkRat (420271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [333, 2, 364, 11, 35], ⟨areaIndex (0, 1, 5), true, ((mkRat (130259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [302, 1, 17, 364, 332], ⟨areaIndex (1, 3, 4), true, ((mkRat (14431) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 364, 369, 367, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (5601) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [26, 364, 319, 6, 366], ⟨areaIndex (1, 3, 6), true, ((mkRat (6261) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [27, 364, 370, 365, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (179861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [344, 6, 26, 4, 366], ⟨areaIndex (3, 4, 6), true, ((mkRat (25617) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 365, 27, 4, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (148929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 7⟩), [361, 6, 26, 365, 366], ⟨areaIndex (3, 6, 7), true, ((mkRat (247033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 6, 8⟩), [362, 6, 26, 367, 366], ⟨areaIndex (3, 6, 8), true, ((mkRat (68617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 337], ⟨areaIndex (1, 3, 4), true, ((mkRat (3867) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 4, 339], ⟨areaIndex (0, 4, 8), true, ((mkRat (60273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 368, 320, 333, 356], ⟨areaIndex (0, 5, 6), true, ((mkRat (152559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [344, 315, 343, 333, 358], ⟨areaIndex (0, 4, 5), true, ((mkRat (231123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [362, 11, 333, 349, 335], ⟨areaIndex (0, 5, 8), true, ((mkRat (171283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [20, 360, 344, 13, 356], ⟨areaIndex (2, 4, 5), true, ((mkRat (150263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [27, 324, 28, 365, 341], ⟨areaIndex (0, 7, 8), true, ((mkRat (2179) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 5 6), [13, 338, 23, 2, 14, 11, 32], ⟨areaIndex (1, 5, 6), true, ((mkRat (23713) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [26, 2, 384, 365, 371, 11, 359], ⟨areaIndex (1, 3, 5), true, ((mkRat (66393) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 5), [357, 32, 329, 11, 382, 365, 20], ⟨areaIndex (0, 4, 7), false, ((mkRat (661591) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 4 8), [1, 362, 17, 333, 378, 385, 357], ⟨areaIndex (0, 1, 8), true, ((mkRat (343439) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 7 8), [19, 333, 383, 385, 387, 361, 358], ⟨areaIndex (0, 1, 7), true, ((mkRat (434669) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [364, 28, 367, 16, 387, 374, 386], ⟨areaIndex (1, 3, 8), true, ((mkRat (195353) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [364, 28, 367, 16, 387, 374, 363], ⟨areaIndex (0, 4, 7), true, ((mkRat (611) 1600))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [377, 379, 4, 384, 1, 26, 29], ⟨areaIndex (4, 5, 6), true, ((mkRat (55869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [385, 333, 368], ⟨areaIndex (0, 1, 3), true, ((mkRat (426853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [26, 6, 379], ⟨areaIndex (0, 3, 5), true, ((mkRat (338559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [361, 393, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (75941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 8)), [362, 393, 381], ⟨areaIndex (0, 3, 8), true, ((mkRat (432577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 1, false⟩, [29, 385, 393, 368, 29], ⟨areaIndex (0, 1, 5), false, ((mkRat (395869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [350, 384, 379, 368, 4, 377, 373], ⟨areaIndex (3, 4, 5), true, ((mkRat (294573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 7, false⟩, [350, 384, 379, 368, 394, 372, 375], ⟨areaIndex (3, 5, 7), true, ((mkRat (173943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [350, 384, 379, 368, 395, 389, 376], ⟨areaIndex (3, 5, 8), true, ((mkRat (387537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [34, 397, 380, 393, 34], ⟨areaIndex (0, 4, 5), false, ((mkRat (358219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [366, 26, 379, 6, 29, 396], ⟨areaIndex (0, 1, 6), false, ((mkRat (25273) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 4, false⟩, [366, 26, 379, 6, 34, 400], ⟨areaIndex (0, 4, 6), false, ((mkRat (123701) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [366, 26, 379, 6, 394, 398], ⟨areaIndex (3, 6, 7), true, ((mkRat (254143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [366, 26, 379, 6, 395, 399], ⟨areaIndex (3, 6, 8), true, ((mkRat (287513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 5, true⟩, [366, 26, 379, 6, 380, 357], ⟨areaIndex (4, 5, 6), false, ((mkRat (147847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 1, true⟩, [35, 398, 11, 393, 392, 388], ⟨areaIndex (0, 1, 5), true, ((mkRat (34283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 3, true⟩, [35, 398, 11, 393, 35], ⟨areaIndex (0, 3, 5), false, ((mkRat (96291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 4, true⟩, [35, 398, 11, 393, 4, 390], ⟨areaIndex (0, 4, 5), true, ((mkRat (15679) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 8, true⟩, [35, 398, 11, 393, 387, 389, 19], ⟨areaIndex (1, 5, 8), true, ((mkRat (231987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 4, true⟩, [35, 398, 11, 393, 34, 374], ⟨areaIndex (3, 4, 5), false, ((mkRat (175677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [35, 398, 11, 393, 36, 27], ⟨areaIndex (3, 5, 8), false, ((mkRat (210827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 5, 1, 4, true⟩, [36, 399, 381, 393, 1, 377, 17], ⟨areaIndex (1, 4, 5), true, ((mkRat (103973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 0, 4, false⟩, [402, 391, 379, 408, 402], ⟨areaIndex (0, 4, 5), false, ((mkRat (11069) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [402, 391, 379, 408, 394, 374, 403], ⟨areaIndex (3, 5, 7), true, ((mkRat (178103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [402, 391, 379, 408, 395, 25, 404], ⟨areaIndex (3, 5, 8), true, ((mkRat (194173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [385, 393, 406], ⟨areaIndex (0, 1, 3), true, ((mkRat (175679) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [401, 384, 379], ⟨areaIndex (0, 1, 5), false, ((mkRat (192207) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [397, 393, 408], ⟨areaIndex (0, 3, 4), true, ((mkRat (220999) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [407, 26, 6], ⟨areaIndex (0, 5, 6), false, ((mkRat (49791) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [414, 393, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (157553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 5), [415, 393, 381], ⟨areaIndex (0, 3, 8), true, ((mkRat (224547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [36, 417, 416, 381, 393], ⟨areaIndex (0, 1, 8), false, ((mkRat (81093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [418, 11, 393, 390, 35], ⟨areaIndex (0, 4, 5), true, ((mkRat (64009) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [35, 413, 418, 11, 393], ⟨areaIndex (0, 4, 7), false, ((mkRat (621403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [421, 11, 393, 383, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (172567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [389, 1, 17, 416, 422], ⟨areaIndex (1, 3, 4), true, ((mkRat (18193) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [426, 393, 385, 418, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (148179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [25, 416, 426, 421, 34], ⟨areaIndex (1, 3, 8), true, ((mkRat (412043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 8⟩), [411, 29, 385, 421, 393], ⟨areaIndex (1, 3, 8), false, ((mkRat (270441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 8⟩), [411, 29, 428, 393, 421], ⟨areaIndex (1, 3, 5), false, ((mkRat (39267) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 420, 27, 418, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (78421) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 8⟩), [410, 429, 25, 385, 415], ⟨areaIndex (1, 3, 4), false, ((mkRat (59713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [25, 1, 17, 418, 432], ⟨areaIndex (0, 4, 8), true, ((mkRat (362261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [431, 433, 28, 418, 424], ⟨areaIndex (3, 4, 8), true, ((mkRat (315169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [434, 412, 427, 17, 432], ⟨areaIndex (4, 5, 8), true, ((mkRat (202067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [385, 423, 412, 393, 410], ⟨areaIndex (0, 1, 5), true, ((mkRat (18357) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 436, 384, 393, 419], ⟨areaIndex (1, 3, 5), true, ((mkRat (74597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [26, 436, 384, 393, 430], ⟨areaIndex (0, 5, 6), true, ((mkRat (189179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [430, 419, 384, 393, 26], ⟨areaIndex (0, 1, 5), false, ((mkRat (327437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [437, 425, 409, 393, 411], ⟨areaIndex (0, 1, 5), true, ((mkRat (77097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 8⟩), [411, 439, 437, 425, 393], ⟨areaIndex (1, 5, 8), false, ((mkRat (255711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [405, 439, 412, 438, 384], ⟨areaIndex (0, 4, 5), false, ((mkRat (30301) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [435, 440, 412, 425, 442], ⟨areaIndex (1, 5, 8), true, ((mkRat (132433) 500000))⟩⟩]⟩, .interval 443 441⟩

def bittt_node_rmpppmpEndInput : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmpEndFacts0 : List SFact := (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))

def bittt_node_rmpppmpEndSignData1 : List SignStep := (bittt_node_rmpppmpEnd.signs.drop 0).take 8
def bittt_node_rmpppmpEndFacts1 : List SFact := bittt_node_rmpppmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmpEndFacts0
theorem bittt_node_rmpppmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts0 bittt_node_rmpppmpEndSignData1 = some bittt_node_rmpppmpEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmpEndSignData2 : List SignStep := (bittt_node_rmpppmpEnd.signs.drop 8).take 8
def bittt_node_rmpppmpEndFacts2 : List SFact := bittt_node_rmpppmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmpEndFacts1
theorem bittt_node_rmpppmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts1 bittt_node_rmpppmpEndSignData2 = some bittt_node_rmpppmpEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmpEndSignData3 : List SignStep := (bittt_node_rmpppmpEnd.signs.drop 16).take 8
def bittt_node_rmpppmpEndFacts3 : List SFact := bittt_node_rmpppmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmpEndFacts2
theorem bittt_node_rmpppmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts2 bittt_node_rmpppmpEndSignData3 = some bittt_node_rmpppmpEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmpEndSignData4 : List SignStep := (bittt_node_rmpppmpEnd.signs.drop 24).take 8
def bittt_node_rmpppmpEndFacts4 : List SFact := bittt_node_rmpppmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmpEndFacts3
theorem bittt_node_rmpppmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts3 bittt_node_rmpppmpEndSignData4 = some bittt_node_rmpppmpEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmpEndSignData5 : List SignStep := (bittt_node_rmpppmpEnd.signs.drop 32).take 4
def bittt_node_rmpppmpEndFacts5 : List SFact := bittt_node_rmpppmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmpEndFacts4
theorem bittt_node_rmpppmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts4 bittt_node_rmpppmpEndSignData5 = some bittt_node_rmpppmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts0 bittt_node_rmpppmpEnd.signs = some bittt_node_rmpppmpEndFacts5 := by
  let chunks := bittt_node_rmpppmpEndSignData1 ++ (bittt_node_rmpppmpEndSignData2 ++ (bittt_node_rmpppmpEndSignData3 ++ (bittt_node_rmpppmpEndSignData4 ++ (bittt_node_rmpppmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts0 steps = some bittt_node_rmpppmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmpEndSigns1_checked (replaySigns_compose bittt_node_rmpppmpEndSigns2_checked (replaySigns_compose bittt_node_rmpppmpEndSigns3_checked (replaySigns_compose bittt_node_rmpppmpEndSigns4_checked (bittt_node_rmpppmpEndSigns5_checked)))))

theorem bittt_node_rmpppmpEndSeeds0_checked :
    (listSlice bittt_node_rmpppmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndSeeds1_checked :
    (listSlice bittt_node_rmpppmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndSeeds2_checked :
    (listSlice bittt_node_rmpppmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndSeeds3_checked :
    (listSlice bittt_node_rmpppmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndSeeds4_checked :
    (listSlice bittt_node_rmpppmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndSeeds_checked : bittt_node_rmpppmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmpEndSeeds0_checked, bittt_node_rmpppmpEndSeeds1_checked, bittt_node_rmpppmpEndSeeds2_checked, bittt_node_rmpppmpEndSeeds3_checked, bittt_node_rmpppmpEndSeeds4_checked]

def bittt_node_rmpppmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (209360021) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (5631180741) 22675000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨145, false, ((mkRat (79650069249) 226750000000))⟩,
    ⟨357, false, ((mkRat (9081) 20000))⟩,
    ⟨15, true, ((mkRat (219557) 1000000))⟩,
    ⟨45, true, ((mkRat (17823) 100000))⟩,
    ⟨137, true, ((mkRat (13021) 50000))⟩,
    ⟨135, false, ((mkRat (274779) 500000))⟩,
    ⟨347, true, ((mkRat (141037) 500000))⟩,
    ⟨134, true, ((mkRat (125763) 1000000))⟩,
    ⟨25, true, ((mkRat (158679) 1000000))⟩,
    ⟨78, true, ((mkRat (13113) 100000))⟩,
    ⟨135, true, ((mkRat (58751) 250000))⟩,
    ⟨257, true, ((mkRat (6959) 31250))⟩,
    ⟨456, true, ((mkRat (24571) 250000))⟩,
    ⟨13, true, ((mkRat (733561) 1000000))⟩,
    ⟨47, true, ((mkRat (147041) 500000))⟩,
    ⟨45, false, ((mkRat (227923) 500000))⟩,
    ⟨345, true, ((mkRat (116017) 500000))⟩,
    ⟨35, false, ((mkRat (520637) 1000000))⟩,
    ⟨357, true, ((mkRat (241821) 1000000))⟩,
    ⟨358, true, ((mkRat (60239) 250000))⟩,
    ⟨46, false, ((mkRat (718613) 1000000))⟩,
    ⟨136, true, ((mkRat (43253) 250000))⟩,
    ⟨367, true, ((mkRat (167163) 1000000))⟩,
    ⟨368, true, ((mkRat (5219) 31250))⟩,
    ⟨15, true, ((mkRat (22401) 100000))⟩,
    ⟨45, true, ((mkRat (96839) 500000))⟩,
    ⟨135, false, ((mkRat (461707) 1000000))⟩,
    ⟨357, true, ((mkRat (254089) 1000000))⟩,
    ⟨358, true, ((mkRat (253577) 1000000))⟩,
    ⟨13, true, ((mkRat (369007) 500000))⟩,
    ⟨35, false, ((mkRat (478961) 1000000))⟩,
    ⟨123, true, ((mkRat (89753) 250000))⟩,
    ⟨15, true, ((mkRat (3508) 15625))⟩,
    ⟨137, true, ((mkRat (298031) 1000000))⟩,
    ⟨138, true, ((mkRat (295743) 1000000))⟩,
    ⟨136, true, ((mkRat (188931) 1000000))⟩,
    ⟨346, true, ((mkRat (207779) 1000000))⟩,
    ⟨367, true, ((mkRat (18409) 100000))⟩,
    ⟨368, true, ((mkRat (183991) 1000000))⟩,
    ⟨56, true, ((mkRat (5071) 50000))⟩,
    ⟨135, true, ((mkRat (243439) 1000000))⟩,
    ⟨456, true, ((mkRat (99343) 1000000))⟩,
    ⟨13, true, ((mkRat (746951) 1000000))⟩,
    ⟨16, false, ((mkRat (718069) 1000000))⟩,
    ⟨46, false, ((mkRat (172643) 250000))⟩,
    ⟨35, true, ((mkRat (14371) 50000))⟩,
    ⟨15, false, ((mkRat (469141) 1000000))⟩,
    ⟨345, true, ((mkRat (121829) 500000))⟩,
    ⟨357, true, ((mkRat (266223) 1000000))⟩,
    ⟨358, true, ((mkRat (66457) 250000))⟩,
    ⟨16, false, ((mkRat (702753) 1000000))⟩,
    ⟨136, true, ((mkRat (12019) 62500))⟩,
    ⟨367, true, ((mkRat (93223) 500000))⟩,
    ⟨368, true, ((mkRat (18637) 100000))⟩,
    ⟨15, true, ((mkRat (114893) 500000))⟩,
    ⟨45, true, ((mkRat (49169) 250000))⟩,
    ⟨135, false, ((mkRat (108943) 250000))⟩,
    ⟨345, false, ((mkRat (436659) 1000000))⟩,
    ⟨357, true, ((mkRat (54701) 200000))⟩,
    ⟨358, true, ((mkRat (272999) 1000000))⟩,
    ⟨13, true, ((mkRat (152129) 200000))⟩,
    ⟨35, false, ((mkRat (91909) 200000))⟩,
    ⟨123, true, ((mkRat (5911) 15625))⟩,
    ⟨15, true, ((mkRat (7229) 31250))⟩,
    ⟨137, true, ((mkRat (304471) 1000000))⟩,
    ⟨138, true, ((mkRat (9441) 31250))⟩,
    ⟨346, true, ((mkRat (218911) 1000000))⟩,
    ⟨367, true, ((mkRat (195797) 1000000))⟩,
    ⟨368, true, ((mkRat (39139) 200000))⟩,
    ⟨56, true, ((mkRat (27677) 250000))⟩,
    ⟨135, true, ((mkRat (245473) 1000000))⟩,
    ⟨456, true, ((mkRat (100511) 1000000))⟩,
    ⟨13, true, ((mkRat (764221) 1000000))⟩,
    ⟨35, true, ((mkRat (74177) 250000))⟩,
    ⟨357, false, ((mkRat (218171) 500000))⟩,
    ⟨134, false, ((mkRat (108491) 200000))⟩,
    ⟨15, false, ((mkRat (457819) 1000000))⟩,
    ⟨45, false, ((mkRat (213133) 500000))⟩,
    ⟨345, true, ((mkRat (250687) 1000000))⟩,
    ⟨357, true, ((mkRat (278847) 1000000))⟩,
    ⟨358, true, ((mkRat (278403) 1000000))⟩,
    ⟨145, false, ((mkRat (34469) 100000))⟩,
    ⟨578, true, ((mkRat (51321) 500000))⟩,
    ⟨16, false, ((mkRat (687903) 1000000))⟩,
    ⟨46, false, ((mkRat (676369) 1000000))⟩,
    ⟨136, true, ((mkRat (40867) 200000))⟩,
    ⟨367, true, ((mkRat (196879) 1000000))⟩,
    ⟨368, true, ((mkRat (196789) 1000000))⟩,
    ⟨15, true, ((mkRat (118219) 500000))⟩,
    ⟨45, true, ((mkRat (199983) 1000000))⟩,
    ⟨58, true, ((mkRat (125233) 1000000))⟩,
    ⟨135, false, ((mkRat (26179) 62500))⟩,
    ⟨257, false, ((mkRat (455511) 1000000))⟩,
    ⟨345, false, ((mkRat (21117) 50000))⟩,
    ⟨357, true, ((mkRat (284697) 1000000))⟩,
    ⟨358, true, ((mkRat (71033) 250000))⟩,
    ⟨13, true, ((mkRat (778619) 1000000))⟩,
    ⟨35, false, ((mkRat (448353) 1000000))⟩,
    ⟨38, true, ((mkRat (706073) 1000000))⟩,
    ⟨123, true, ((mkRat (78067) 200000))⟩,
    ⟨15, true, ((mkRat (238059) 1000000))⟩,
    ⟨137, true, ((mkRat (61917) 200000))⟩,
    ⟨138, true, ((mkRat (154351) 500000))⟩,
    ⟨346, true, ((mkRat (225833) 1000000))⟩,
    ⟨367, true, ((mkRat (203007) 1000000))⟩,
    ⟨368, true, ((mkRat (102697) 500000))⟩,
    ⟨56, true, ((mkRat (118733) 1000000))⟩,
    ⟨58, true, ((mkRat (65177) 500000))⟩,
    ⟨157, false, ((mkRat (294481) 500000))⟩,
    ⟨135, true, ((mkRat (123371) 500000))⟩,
    ⟨456, true, ((mkRat (1269) 12500))⟩,
    ⟨13, true, ((mkRat (781509) 1000000))⟩,
    ⟨35, true, ((mkRat (304733) 1000000))⟩,
    ⟨357, false, ((mkRat (428317) 1000000))⟩,
    ⟨38, true, ((mkRat (719219) 1000000))⟩,
    ⟨134, false, ((mkRat (16259) 31250))⟩,
    ⟨137, false, ((mkRat (770537) 1000000))⟩,
    ⟨237, true, ((mkRat (54093) 500000))⟩,
    ⟨15, false, ((mkRat (17941) 40000))⟩,
    ⟨45, false, ((mkRat (208153) 500000))⟩,
    ⟨345, true, ((mkRat (256691) 1000000))⟩,
    ⟨357, true, ((mkRat (287781) 1000000))⟩,
    ⟨358, true, ((mkRat (29269) 100000))⟩,
    ⟨145, false, ((mkRat (329837) 1000000))⟩,
    ⟨578, true, ((mkRat (102873) 1000000))⟩,
    ⟨16, false, ((mkRat (84773) 125000))⟩,
    ⟨46, false, ((mkRat (16661) 25000))⟩,
    ⟨136, true, ((mkRat (42657) 200000))⟩,
    ⟨367, true, ((mkRat (101823) 500000))⟩,
    ⟨368, true, ((mkRat (26237) 125000))⟩,
    ⟨15, true, ((mkRat (242453) 1000000))⟩,
    ⟨45, true, ((mkRat (5071) 25000))⟩,
    ⟨135, false, ((mkRat (80861) 200000))⟩,
    ⟨257, false, ((mkRat (445231) 1000000))⟩,
    ⟨345, false, ((mkRat (409969) 1000000))⟩,
    ⟨358, false, ((mkRat (232443) 500000))⟩,
    ⟨357, true, ((mkRat (58463) 200000))⟩,
    ⟨358, true, ((mkRat (299793) 1000000))⟩,
    ⟨13, true, ((mkRat (99241) 125000))⟩,
    ⟨35, false, ((mkRat (88147) 200000))⟩,
    ⟨38, true, ((mkRat (4593) 6250))⟩,
    ⟨123, true, ((mkRat (79857) 200000))⟩,
    ⟨15, true, ((mkRat (243851) 1000000))⟩,
    ⟨58, true, ((mkRat (13111) 100000))⟩,
    ⟨137, true, ((mkRat (313941) 1000000))⟩,
    ⟨138, true, ((mkRat (63333) 200000))⟩,
    ⟨346, true, ((mkRat (57751) 250000))⟩,
    ⟨367, true, ((mkRat (208123) 1000000))⟩,
    ⟨368, true, ((mkRat (218327) 1000000))⟩,
    ⟨56, true, ((mkRat (126187) 1000000))⟩,
    ⟨458, false, ((mkRat (524657) 1000000))⟩,
    ⟨58, true, ((mkRat (34571) 250000))⟩,
    ⟨157, false, ((mkRat (136939) 250000))⟩,
    ⟨78, true, ((mkRat (134299) 1000000))⟩,
    ⟨135, true, ((mkRat (49537) 200000))⟩,
    ⟨456, true, ((mkRat (102457) 1000000))⟩,
    ⟨13, true, ((mkRat (796269) 1000000))⟩,
    ⟨35, true, ((mkRat (312187) 1000000))⟩,
    ⟨37, true, ((mkRat (348751) 500000))⟩,
    ⟨357, false, ((mkRat (420863) 1000000))⟩,
    ⟨38, true, ((mkRat (93783) 125000))⟩,
    ⟨48, false, ((mkRat (802679) 1000000))⟩,
    ⟨134, false, ((mkRat (492121) 1000000))⟩,
    ⟨137, false, ((mkRat (360467) 500000))⟩,
    ⟨237, true, ((mkRat (31521) 250000))⟩,
    ⟨15, false, ((mkRat (6877) 15625))⟩,
    ⟨45, false, ((mkRat (50911) 125000))⟩,
    ⟨345, true, ((mkRat (261281) 1000000))⟩,
    ⟨357, true, ((mkRat (294921) 1000000))⟩,
    ⟨358, true, ((mkRat (309569) 1000000))⟩,
    ⟨145, false, ((mkRat (156753) 500000))⟩,
    ⟨578, true, ((mkRat (25971) 250000))⟩,
    ⟨16, false, ((mkRat (13417) 20000))⟩,
    ⟨46, false, ((mkRat (329461) 500000))⟩,
    ⟨136, true, ((mkRat (44057) 200000))⟩,
    ⟨367, true, ((mkRat (52353) 250000))⟩,
    ⟨368, true, ((mkRat (55909) 250000))⟩,
    ⟨15, true, ((mkRat (247893) 1000000))⟩,
    ⟨45, true, ((mkRat (205493) 1000000))⟩,
    ⟨135, false, ((mkRat (390841) 1000000))⟩,
    ⟨257, false, ((mkRat (87051) 200000))⟩,
    ⟨345, false, ((mkRat (199239) 500000))⟩,
    ⟨358, false, ((mkRat (455359) 1000000))⟩,
    ⟨145, true, ((mkRat (19541) 200000))⟩,
    ⟨357, true, ((mkRat (299221) 1000000))⟩,
    ⟨358, true, ((mkRat (79031) 250000))⟩,
    ⟨13, true, ((mkRat (161553) 200000))⟩,
    ⟨37, true, ((mkRat (88051) 125000))⟩,
    ⟨35, false, ((mkRat (433829) 1000000))⟩,
    ⟨38, true, ((mkRat (153319) 200000))⟩,
    ⟨123, true, ((mkRat (81257) 200000))⟩,
    ⟨15, true, ((mkRat (249187) 1000000))⟩,
    ⟨124, true, ((mkRat (13149) 100000))⟩,
    ⟨137, true, ((mkRat (159599) 500000))⟩,
    ⟨138, true, ((mkRat (324583) 1000000))⟩,
    ⟨346, true, ((mkRat (47133) 200000))⟩,
    ⟨347, true, ((mkRat (28509) 100000))⟩,
    ⟨367, true, ((mkRat (53787) 250000))⟩,
    ⟨368, true, ((mkRat (116051) 500000))⟩,
    ⟨134, true, ((mkRat (8089) 62500))⟩,
    ⟨48, true, ((mkRat (211099) 1000000))⟩,
    ⟨25, true, ((mkRat (50433) 200000))⟩,
    ⟨56, true, ((mkRat (66789) 500000))⟩,
    ⟨158, false, ((mkRat (532263) 1000000))⟩,
    ⟨458, false, ((mkRat (23917) 50000))⟩,
    ⟨58, true, ((mkRat (73457) 500000))⟩,
    ⟨157, false, ((mkRat (509993) 1000000))⟩,
    ⟨78, true, ((mkRat (72441) 500000))⟩,
    ⟨135, true, ((mkRat (3119) 12500))⟩,
    ⟨245, true, ((mkRat (68261) 500000))⟩,
    ⟨257, true, ((mkRat (262823) 1000000))⟩,
    ⟨258, true, ((mkRat (58987) 250000))⟩,
    ⟨456, true, ((mkRat (25969) 250000))⟩,
    ⟨567, true, ((mkRat (9193) 62500))⟩,
    ⟨13, true, ((mkRat (405447) 500000))⟩,
    ⟨15, false, ((mkRat (438293) 1000000))⟩,
    ⟨18, false, ((mkRat (411821) 500000))⟩,
    ⟨27, true, ((mkRat (151997) 250000))⟩,
    ⟨47, true, ((mkRat (148549) 500000))⟩,
    ⟨35, true, ((mkRat (159789) 500000))⟩,
    ⟨37, true, ((mkRat (711799) 1000000))⟩,
    ⟨357, false, ((mkRat (12921) 31250))⟩,
    ⟨38, true, ((mkRat (97827) 125000))⟩,
    ⟨48, false, ((mkRat (369357) 500000))⟩,
    ⟨67, true, ((mkRat (186833) 500000))⟩,
    ⟨134, false, ((mkRat (7226) 15625))⟩,
    ⟨137, false, ((mkRat (134789) 200000))⟩,
    ⟨138, false, ((mkRat (369051) 500000))⟩,
    ⟨237, true, ((mkRat (71483) 500000))⟩,
    ⟨15, false, ((mkRat (215451) 500000))⟩,
    ⟨45, false, ((mkRat (79491) 200000))⟩,
    ⟨457, true, ((mkRat (11987) 62500))⟩,
    ⟨345, true, ((mkRat (2137) 8000))⟩,
    ⟨357, true, ((mkRat (76179) 250000))⟩,
    ⟨358, true, ((mkRat (163417) 500000))⟩,
    ⟨145, true, ((mkRat (49327) 500000))⟩,
    ⟨145, false, ((mkRat (297203) 1000000))⟩,
    ⟨158, false, ((mkRat (510417) 1000000))⟩,
    ⟨578, true, ((mkRat (106979) 1000000))⟩,
    ⟨16, false, ((mkRat (663633) 1000000))⟩,
    ⟨46, false, ((mkRat (325761) 500000))⟩,
    ⟨136, true, ((mkRat (227321) 1000000))⟩,
    ⟨367, true, ((mkRat (21791) 100000))⟩,
    ⟨368, true, ((mkRat (29729) 125000))⟩,
    ⟨567, false, ((mkRat (27033) 125000))⟩,
    ⟨15, true, ((mkRat (126643) 500000))⟩,
    ⟨35, false, ((mkRat (214167) 500000))⟩,
    ⟨45, true, ((mkRat (209291) 1000000))⟩,
    ⟨135, false, ((mkRat (377051) 1000000))⟩,
    ⟨257, false, ((mkRat (212731) 500000))⟩,
    ⟨345, false, ((mkRat (192959) 500000))⟩,
    ⟨358, false, ((mkRat (445913) 1000000))⟩,
    ⟨357, true, ((mkRat (310427) 1000000))⟩,
    ⟨358, true, ((mkRat (33313) 100000))⟩,
    ⟨138, false, ((mkRat (737681) 1000000))⟩,
    ⟨13, true, ((mkRat (51399) 62500))⟩,
    ⟨56, false, ((mkRat (121167) 500000))⟩,
    ⟨37, true, ((mkRat (144601) 200000))⟩,
    ⟨35, false, ((mkRat (422623) 1000000))⟩,
    ⟨38, true, ((mkRat (399811) 500000))⟩,
    ⟨123, true, ((mkRat (413321) 1000000))⟩,
    ⟨15, true, ((mkRat (254579) 1000000))⟩,
    ⟨134, true, ((mkRat (129507) 1000000))⟩,
    ⟨138, true, ((mkRat (335907) 1000000))⟩,
    ⟨137, true, ((mkRat (165851) 500000))⟩,
    ⟨346, true, ((mkRat (152) 625))⟩,
    ⟨347, true, ((mkRat (290479) 1000000))⟩,
    ⟨367, true, ((mkRat (227411) 1000000))⟩,
    ⟨368, true, ((mkRat (124633) 500000))⟩,
    ⟨238, true, ((mkRat (8897) 50000))⟩,
    ⟨134, true, ((mkRat (140631) 1000000))⟩,
    ⟨48, true, ((mkRat (56159) 250000))⟩,
    ⟨25, true, ((mkRat (167) 625))⟩,
    ⟨56, true, ((mkRat (8851) 62500))⟩,
    ⟨158, false, ((mkRat (243269) 500000))⟩,
    ⟨458, false, ((mkRat (13493) 31250))⟩,
    ⟨58, true, ((mkRat (78807) 500000))⟩,
    ⟨245, true, ((mkRat (27777) 200000))⟩,
    ⟨457, false, ((mkRat (216989) 500000))⟩,
    ⟨78, true, ((mkRat (3151) 20000))⟩,
    ⟨135, true, ((mkRat (252223) 1000000))⟩,
    ⟨156, true, ((mkRat (4667) 50000))⟩,
    ⟨245, true, ((mkRat (70731) 500000))⟩,
    ⟨258, true, ((mkRat (126261) 500000))⟩,
    ⟨18, true, ((mkRat (152053) 500000))⟩,
    ⟨47, true, ((mkRat (81059) 250000))⟩,
    ⟨247, true, ((mkRat (299221) 1000000))⟩,
    ⟨456, true, ((mkRat (26697) 250000))⟩,
    ⟨567, true, ((mkRat (767) 5000))⟩,
    ⟨237, true, ((mkRat (151663) 1000000))⟩,
    ⟨234, true, ((mkRat (328477) 1000000))⟩,
    ⟨13, true, ((mkRat (41319) 50000))⟩,
    ⟨15, false, ((mkRat (428199) 1000000))⟩,
    ⟨18, false, ((mkRat (757123) 1000000))⟩,
    ⟨35, true, ((mkRat (5119) 15625))⟩,
    ⟨37, true, ((mkRat (731043) 1000000))⟩,
    ⟨357, false, ((mkRat (202717) 500000))⟩,
    ⟨38, true, ((mkRat (20459) 25000))⟩,
    ⟨48, false, ((mkRat (671617) 1000000))⟩,
    ⟨67, true, ((mkRat (24251) 62500))⟩,
    ⟨134, false, ((mkRat (215449) 500000))⟩,
    ⟨138, false, ((mkRat (170057) 250000))⟩,
    ⟨347, false, ((mkRat (572287) 1000000))⟩,
    ⟨15, false, ((mkRat (420161) 1000000))⟩,
    ⟨458, true, ((mkRat (173553) 1000000))⟩,
    ⟨345, true, ((mkRat (27807) 100000))⟩,
    ⟨357, true, ((mkRat (160251) 500000))⟩,
    ⟨358, true, ((mkRat (347797) 1000000))⟩,
    ⟨45, false, ((mkRat (77133) 200000))⟩,
    ⟨158, false, ((mkRat (229973) 500000))⟩,
    ⟨578, true, ((mkRat (55553) 500000))⟩,
    ⟨16, false, ((mkRat (13047) 20000))⟩,
    ⟨46, false, ((mkRat (639917) 1000000))⟩,
    ⟨367, true, ((mkRat (57849) 250000))⟩,
    ⟨368, true, ((mkRat (256617) 1000000))⟩,
    ⟨15, true, ((mkRat (8097) 31250))⟩,
    ⟨45, true, ((mkRat (44589) 200000))⟩,
    ⟨135, false, ((mkRat (71851) 200000))⟩,
    ⟨345, false, ((mkRat (2321) 6250))⟩,
    ⟨358, false, ((mkRat (10891) 25000))⟩,
    ⟨67, false, ((mkRat (250827) 500000))⟩,
    ⟨145, true, ((mkRat (100797) 1000000))⟩,
    ⟨357, true, ((mkRat (327851) 1000000))⟩,
    ⟨358, true, ((mkRat (22207) 62500))⟩,
    ⟨138, false, ((mkRat (676891) 1000000))⟩,
    ⟨13, true, ((mkRat (838943) 1000000))⟩,
    ⟨37, true, ((mkRat (748467) 1000000))⟩,
    ⟨35, false, ((mkRat (405199) 1000000))⟩,
    ⟨38, true, ((mkRat (420271) 500000))⟩,
    ⟨15, true, ((mkRat (130259) 500000))⟩,
    ⟨134, true, ((mkRat (14431) 100000))⟩,
    ⟨138, true, ((mkRat (5601) 15625))⟩,
    ⟨136, true, ((mkRat (6261) 25000))⟩,
    ⟨137, true, ((mkRat (179861) 500000))⟩,
    ⟨346, true, ((mkRat (25617) 100000))⟩,
    ⟨347, true, ((mkRat (148929) 500000))⟩,
    ⟨367, true, ((mkRat (247033) 1000000))⟩,
    ⟨368, true, ((mkRat (68617) 250000))⟩,
    ⟨134, true, ((mkRat (3867) 25000))⟩,
    ⟨48, true, ((mkRat (60273) 250000))⟩,
    ⟨56, true, ((mkRat (152559) 1000000))⟩,
    ⟨45, true, ((mkRat (231123) 1000000))⟩,
    ⟨58, true, ((mkRat (171283) 1000000))⟩,
    ⟨245, true, ((mkRat (150263) 1000000))⟩,
    ⟨78, true, ((mkRat (2179) 12500))⟩,
    ⟨156, true, ((mkRat (23713) 250000))⟩,
    ⟨135, true, ((mkRat (66393) 250000))⟩,
    ⟨47, false, ((mkRat (661591) 1000000))⟩,
    ⟨18, true, ((mkRat (343439) 1000000))⟩,
    ⟨17, true, ((mkRat (434669) 1000000))⟩,
    ⟨138, true, ((mkRat (195353) 500000))⟩,
    ⟨47, true, ((mkRat (611) 1600))⟩,
    ⟨456, true, ((mkRat (55869) 500000))⟩,
    ⟨13, true, ((mkRat (426853) 500000))⟩,
    ⟨35, true, ((mkRat (338559) 1000000))⟩,
    ⟨37, true, ((mkRat (75941) 100000))⟩,
    ⟨38, true, ((mkRat (432577) 500000))⟩,
    ⟨15, false, ((mkRat (395869) 1000000))⟩,
    ⟨345, true, ((mkRat (294573) 1000000))⟩,
    ⟨357, true, ((mkRat (173943) 500000))⟩,
    ⟨358, true, ((mkRat (387537) 1000000))⟩,
    ⟨45, false, ((mkRat (358219) 1000000))⟩,
    ⟨16, false, ((mkRat (25273) 40000))⟩,
    ⟨46, false, ((mkRat (123701) 200000))⟩,
    ⟨367, true, ((mkRat (254143) 1000000))⟩,
    ⟨368, true, ((mkRat (287513) 1000000))⟩,
    ⟨456, false, ((mkRat (147847) 1000000))⟩,
    ⟨15, true, ((mkRat (34283) 125000))⟩,
    ⟨35, false, ((mkRat (96291) 250000))⟩,
    ⟨45, true, ((mkRat (15679) 62500))⟩,
    ⟨158, true, ((mkRat (231987) 1000000))⟩,
    ⟨345, false, ((mkRat (175677) 500000))⟩,
    ⟨358, false, ((mkRat (210827) 500000))⟩,
    ⟨145, true, ((mkRat (103973) 1000000))⟩,
    ⟨45, false, ((mkRat (11069) 31250))⟩,
    ⟨357, true, ((mkRat (178103) 500000))⟩,
    ⟨358, true, ((mkRat (194173) 500000))⟩,
    ⟨13, true, ((mkRat (175679) 200000))⟩,
    ⟨15, false, ((mkRat (192207) 500000))⟩,
    ⟨34, true, ((mkRat (220999) 250000))⟩,
    ⟨56, false, ((mkRat (49791) 250000))⟩,
    ⟨37, true, ((mkRat (157553) 200000))⟩,
    ⟨38, true, ((mkRat (224547) 250000))⟩,
    ⟨18, false, ((mkRat (81093) 125000))⟩,
    ⟨45, true, ((mkRat (64009) 250000))⟩,
    ⟨47, false, ((mkRat (621403) 1000000))⟩,
    ⟨58, true, ((mkRat (172567) 1000000))⟩,
    ⟨134, true, ((mkRat (18193) 100000))⟩,
    ⟨345, true, ((mkRat (148179) 500000))⟩,
    ⟨138, true, ((mkRat (412043) 1000000))⟩,
    ⟨138, false, ((mkRat (270441) 500000))⟩,
    ⟨135, false, ((mkRat (39267) 125000))⟩,
    ⟨347, true, ((mkRat (78421) 250000))⟩,
    ⟨134, false, ((mkRat (59713) 200000))⟩,
    ⟨48, true, ((mkRat (362261) 1000000))⟩,
    ⟨348, true, ((mkRat (315169) 1000000))⟩,
    ⟨458, true, ((mkRat (202067) 1000000))⟩,
    ⟨15, true, ((mkRat (18357) 62500))⟩,
    ⟨135, true, ((mkRat (74597) 250000))⟩,
    ⟨56, true, ((mkRat (189179) 1000000))⟩,
    ⟨15, false, ((mkRat (327437) 1000000))⟩,
    ⟨15, true, ((mkRat (77097) 250000))⟩,
    ⟨158, false, ((mkRat (255711) 1000000))⟩,
    ⟨45, false, ((mkRat (30301) 100000))⟩,
    ⟨158, true, ((mkRat (132433) 500000))⟩]
theorem bittt_node_rmpppmpEndRecords_eq : bittt_node_rmpppmpEndRecords = bittt_node_rmpppmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmpEndArea0_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea1_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea2_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea3_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea4_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea5_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea6_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea7_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea8_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea9_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea10_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea11_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea12_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea13_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea14_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea15_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea16_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea17_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea18_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea19_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea20_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea21_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea22_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea23_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea24_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea25_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea26_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea27_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea28_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea29_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea30_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea31_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea32_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea33_checked :
    bittt_node_rmpppmpEnd.area.checkSlice .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 bittt_node_rmpppmpEndRecords (396,8) = true := by
  decide +kernel

theorem bittt_node_rmpppmpEndArea_checked :
    bittt_node_rmpppmpEnd.area.check .bittt bittt_node_rmpppmpEndInput bittt_node_rmpppmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 8)] bittt_node_rmpppmpEndRecords_eq (by decide +kernel) bittt_node_rmpppmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmpEndArea0_checked, bittt_node_rmpppmpEndArea1_checked, bittt_node_rmpppmpEndArea2_checked, bittt_node_rmpppmpEndArea3_checked, bittt_node_rmpppmpEndArea4_checked, bittt_node_rmpppmpEndArea5_checked, bittt_node_rmpppmpEndArea6_checked, bittt_node_rmpppmpEndArea7_checked, bittt_node_rmpppmpEndArea8_checked, bittt_node_rmpppmpEndArea9_checked, bittt_node_rmpppmpEndArea10_checked, bittt_node_rmpppmpEndArea11_checked, bittt_node_rmpppmpEndArea12_checked, bittt_node_rmpppmpEndArea13_checked, bittt_node_rmpppmpEndArea14_checked, bittt_node_rmpppmpEndArea15_checked, bittt_node_rmpppmpEndArea16_checked, bittt_node_rmpppmpEndArea17_checked, bittt_node_rmpppmpEndArea18_checked, bittt_node_rmpppmpEndArea19_checked, bittt_node_rmpppmpEndArea20_checked, bittt_node_rmpppmpEndArea21_checked, bittt_node_rmpppmpEndArea22_checked, bittt_node_rmpppmpEndArea23_checked, bittt_node_rmpppmpEndArea24_checked, bittt_node_rmpppmpEndArea25_checked, bittt_node_rmpppmpEndArea26_checked, bittt_node_rmpppmpEndArea27_checked, bittt_node_rmpppmpEndArea28_checked, bittt_node_rmpppmpEndArea29_checked, bittt_node_rmpppmpEndArea30_checked, bittt_node_rmpppmpEndArea31_checked, bittt_node_rmpppmpEndArea32_checked, bittt_node_rmpppmpEndArea33_checked]

theorem bittt_node_rmpppmpEnd_checked : bittt_node_rmpppmpEnd.check .bittt bittt_node_rmpppmpEndInput (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmpEndSigns_checked bittt_node_rmpppmpEndArea_checked
  rw [← bittt_node_rmpppmpEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmp : Branch :=
  .area bittt_node_rmpppmpEnd

theorem bittt_node_rmpppmp_checked : bittt_node_rmpppmp.check .bittt [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true := by
  change bittt_node_rmpppmpEnd.check .bittt bittt_node_rmpppmpEndInput (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))) = true
  rw [bittt_node_rmpppmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
