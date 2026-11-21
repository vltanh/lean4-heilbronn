module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (779778553) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-228909601669) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-17623094037) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-4465426211) 15625000000)),
    .box (0, 6, 8) true ((mkRat (51759077219) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-74387629351) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-206132164963) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-881868803) 15625000000)),
    .box (1, 6, 7) true ((mkRat (463291349) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-126679414883) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (17156249) 1953125000)),
    .box (2, 4, 9) false ((mkRat (-5623965059) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-10134141037) 250000000000)),
    .box (3, 6, 8) false ((mkRat (147426587) 100000000000)),
    .box (3, 6, 9) false ((mkRat (172889121) 1953125000)),
    .box (4, 6, 7) true ((mkRat (-12239519319) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (38891437) 488281250)),
    .box (6, 7, 9) true ((mkRat (-61238817) 31250000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (208559) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (29669907431) 31250000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (22609164909) 31250000000))),
    (.floor (0, 4, 8) false, ((mkRat (193377) 500000))),
    (.floor (0, 4, 9) false, ((mkRat (4465426211) 15625000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (85174613987) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (224727) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (96258265749) 500000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (256984085861) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (846353) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (256799026003) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233385638761) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953550533519) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (725820838363) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (362867189717) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (104084566877) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (77750879219) 125000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (94641510691) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (355209) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (111693175767) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (158224652169) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (195250217493) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [35, 24, 11], ⟨areaIndex (0, 2, 9), false, ((mkRat (660353) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 27, 11], ⟨areaIndex (0, 3, 9), false, ((mkRat (747543) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 19, 22], ⟨areaIndex (4, 6, 8), false, ((mkRat (262209) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [44, 24, 30], ⟨areaIndex (2, 4, 9), false, ((mkRat (262209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 4, 33, 39, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (69517) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [19, 3, 22, 52, 44], ⟨areaIndex (0, 2, 6), true, ((mkRat (163653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [20, 23, 19, 24, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (69783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [18, 6, 25, 2, 36], ⟨areaIndex (2, 3, 8), true, ((mkRat (71253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [20, 1, 16, 52, 39], ⟨areaIndex (1, 2, 4), true, ((mkRat (8009) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 7, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (199971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 7, 28, 5, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (324831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [29, 58, 7, 31, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (3901) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [20, 11, 24, 8, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (29689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [25, 8, 28, 6, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (181383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [55, 28, 20, 25, 46], ⟨areaIndex (2, 7, 8), true, ((mkRat (164799) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [19, 6, 54, 4, 50, 33, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (135261) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [28, 2, 62, 4, 20, 5, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (50351) 125000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [31, 4, 60, 5, 29, 6, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (476241) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [19, 61, 54, 7, 20, 10, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (193839) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [19, 61, 54, 7, 20, 10, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (379953) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [19, 59, 23, 7, 21, 10, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (226571) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 19, 14, 52, 63, 56, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (180349) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 8), [57, 54, 28, 17, 25, 19, 46], ⟨areaIndex (2, 6, 7), true, ((mkRat (2469) 25000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [13, 54, 15, 55, 14, 20, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (6099) 50000))⟩⟩,
    ⟨.relation (.six 3 7 2 4 6 8), [19, 25, 66, 18, 54, 57, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (10221) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [3, 29, 24, 7, 11, 64, 47], ⟨areaIndex (0, 2, 9), true, ((mkRat (86703) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [5, 60, 25, 9, 6, 29, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (17121) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 31, 8, 26, 6, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (149161) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [20, 52, 35], ⟨areaIndex (0, 4, 8), true, ((mkRat (403783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 4, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (23319) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [72, 63, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (330471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [75, 11, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (242161) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [17, 19, 71], ⟨areaIndex (2, 3, 4), true, ((mkRat (15399) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [19, 23, 68], ⟨areaIndex (2, 4, 9), true, ((mkRat (412571) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [44, 24, 60], ⟨areaIndex (2, 4, 9), false, ((mkRat (249331) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 60, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (76189) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [80, 82], ⟨areaIndex (2, 3, 9), true, ((mkRat (78927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [34, 70, 10, 53, 73, 75], ⟨areaIndex (0, 6, 9), true, ((mkRat (173431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 8, true⟩, [34, 70, 10, 53, 76, 20, 83], ⟨areaIndex (4, 6, 8), true, ((mkRat (49277) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [35, 24, 11, 73, 2, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (718163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [35, 24, 11, 73, 52, 44], ⟨areaIndex (2, 4, 9), false, ((mkRat (246591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 4, false⟩, [35, 24, 11, 73, 4, 80, 46], ⟨areaIndex (3, 4, 9), false, ((mkRat (8891) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [35, 24, 11, 73, 78, 18, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (59547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [35, 24, 11, 73, 76, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (120627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [48, 23, 85, 53, 78, 18, 90], ⟨areaIndex (3, 6, 7), true, ((mkRat (13291) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 2, false⟩, [44, 86, 54, 19, 52, 3], ⟨areaIndex (0, 2, 6), true, ((mkRat (200107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [88, 68, 23, 19, 33, 4, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (148931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [88, 68, 23, 19, 20, 24], ⟨areaIndex (2, 6, 8), true, ((mkRat (29681) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [88, 68, 23, 19, 43, 29], ⟨areaIndex (4, 6, 7), false, ((mkRat (454049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [47, 31, 91, 29, 52, 67, 3], ⟨areaIndex (0, 2, 9), true, ((mkRat (7761) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [47, 31, 91, 29, 4, 78, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (282229) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 94, 69], ⟨areaIndex (0, 1, 3), true, ((mkRat (10557) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [92, 94, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (374841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [27, 98, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (375229) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 19, 95], ⟨areaIndex (4, 6, 8), false, ((mkRat (469013) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [74, 27, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (384837) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 91, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (306627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 9⟩), [97, 10, 93, 75, 34], ⟨areaIndex (0, 6, 9), true, ((mkRat (25753) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [18, 3, 62, 2, 34], ⟨areaIndex (2, 3, 8), true, ((mkRat (31079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [19, 3, 95, 52, 44], ⟨areaIndex (0, 2, 6), true, ((mkRat (103513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [103, 100, 25, 4, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (49821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [108, 76, 104, 4, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (102697) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [106, 104, 20, 25, 46], ⟨areaIndex (2, 7, 8), true, ((mkRat (11079) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [84, 11, 24, 98, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (4069) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 7⟩), [84, 29, 81, 90, 89], ⟨areaIndex (2, 7, 9), true, ((mkRat (179437) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [19, 101, 95, 4, 102, 33, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (169479) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 8), [17, 79, 95, 100, 106, 10, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (111993) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [19, 79, 95, 7, 20, 10, 34], ⟨areaIndex (4, 6, 8), true, ((mkRat (84423) 200000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [19, 79, 95, 7, 20, 10, 102], ⟨areaIndex (0, 2, 7), true, ((mkRat (18503) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [102, 34, 19, 79, 20, 10, 95], ⟨areaIndex (0, 4, 7), false, ((mkRat (885913) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [19, 75, 23, 7, 81, 10, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (51909) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [99, 19, 14, 52, 113, 56, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (189933) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [100, 95, 25, 107, 79, 17, 37], ⟨areaIndex (2, 6, 7), true, ((mkRat (6423) 50000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [56, 114, 20, 14, 16, 17, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (65493) 500000))⟩⟩,
    ⟨.relation (.six 4 6 2 3 7 8), [18, 115, 25, 19, 110, 121, 96], ⟨areaIndex (2, 3, 8), true, ((mkRat (31329) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [100, 91, 25, 77, 101, 29, 40], ⟨areaIndex (3, 4, 9), true, ((mkRat (206283) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [18, 91, 25, 81, 122, 29, 89], ⟨areaIndex (2, 7, 8), true, ((mkRat (90197) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 31, 76, 90, 101, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (40721) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [56, 31, 16, 112, 12, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (135309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [23, 107, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (10121) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (213341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 4, 87], ⟨areaIndex (0, 4, 9), true, ((mkRat (437557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [92, 113, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (395389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [111, 98, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (759183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [125, 11, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (63971) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [17, 19, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (158493) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [19, 23, 118], ⟨areaIndex (2, 4, 9), true, ((mkRat (89109) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [44, 134, 24], ⟨areaIndex (4, 8, 9), false, ((mkRat (171873) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [133, 88], ⟨areaIndex (2, 3, 9), true, ((mkRat (164169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [32, 14, 113, 119, 125, 126, 90], ⟨areaIndex (6, 7, 9), true, ((mkRat (143533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, true⟩, [34, 120, 10, 107, 3, 132], ⟨areaIndex (0, 6, 8), true, ((mkRat (66343) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [35, 95, 138, 107, 130, 18, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (73011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [35, 24, 11, 127, 130, 18, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (126227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [35, 24, 11, 127, 128, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (15393) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 0, 3, false⟩, [44, 115, 95, 19, 33, 4, 131], ⟨areaIndex (0, 3, 6), true, ((mkRat (170621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [47, 31, 141, 29, 52, 116, 3], ⟨areaIndex (0, 2, 9), true, ((mkRat (134993) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [47, 31, 141, 29, 4, 130, 131], ⟨areaIndex (0, 3, 9), true, ((mkRat (306989) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, false⟩, [47, 31, 141, 29, 117, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (636801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [24, 143, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (181493) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [139, 142, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (409643) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [111, 144, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (808703) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 141, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (38643) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [146, 4, 33, 39, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (147163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [37, 117, 147, 128, 4], ⟨areaIndex (0, 7, 8), false, ((mkRat (686987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [18, 146, 124, 2, 34], ⟨areaIndex (2, 3, 8), true, ((mkRat (82001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [19, 146, 95, 150, 44], ⟨areaIndex (0, 2, 6), true, ((mkRat (54501) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [123, 147, 140, 4, 87], ⟨areaIndex (3, 4, 7), true, ((mkRat (284541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [20, 1, 16, 150, 39], ⟨areaIndex (1, 2, 4), true, ((mkRat (164347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [154, 128, 149, 4, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (234177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [136, 11, 24, 144, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (109589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [134, 11, 24, 129, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (12437) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [19, 148, 95, 4, 102, 33, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (177103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 6 8), [17, 132, 95, 147, 152, 10, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (240559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [19, 132, 95, 7, 20, 10, 102], ⟨areaIndex (0, 2, 7), true, ((mkRat (468017) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [102, 34, 19, 132, 20, 10, 95], ⟨areaIndex (0, 4, 7), false, ((mkRat (868713) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [19, 125, 23, 7, 134, 10, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (270477) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [147, 95, 25, 153, 132, 17, 37], ⟨areaIndex (2, 6, 7), true, ((mkRat (137821) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [155, 160, 20, 14, 16, 17, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (67689) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [147, 158, 25, 129, 148, 29, 151], ⟨areaIndex (3, 4, 9), true, ((mkRat (242871) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [4, 137, 166, 10, 129, 139, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (155087) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 31, 128, 140, 148, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (85861) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [133, 31, 20, 140, 152, 29, 46], ⟨areaIndex (2, 7, 9), true, ((mkRat (209091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [156, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (60531) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [166, 4, 87], ⟨areaIndex (0, 4, 9), true, ((mkRat (94829) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [139, 159, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (3329) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [157, 144, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (816567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [135, 145, 11], ⟨areaIndex (0, 4, 8), false, ((mkRat (357837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [168, 11, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (132361) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [17, 19, 165], ⟨areaIndex (2, 3, 4), true, ((mkRat (160689) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [19, 164, 167], ⟨areaIndex (2, 4, 7), true, ((mkRat (108199) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [19, 23, 163], ⟨areaIndex (2, 4, 9), true, ((mkRat (456477) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [44, 24, 158], ⟨areaIndex (2, 4, 9), false, ((mkRat (61631) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [176, 179], ⟨areaIndex (2, 3, 9), true, ((mkRat (33297) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [34, 164, 10, 153, 143, 168], ⟨areaIndex (0, 6, 9), true, ((mkRat (243379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [35, 24, 11, 143, 172, 18, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (64253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [35, 24, 11, 143, 170, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (129469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [48, 23, 181, 153, 172, 18, 182], ⟨areaIndex (3, 6, 7), true, ((mkRat (37557) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 8, false⟩, [44, 183, 24, 178, 35, 170], ⟨areaIndex (0, 8, 9), false, ((mkRat (16043) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 2, 4, false⟩, [44, 183, 24, 178, 44], ⟨areaIndex (2, 4, 9), false, ((mkRat (487949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [186, 163, 23, 19, 33, 4, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (35769) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 8, false⟩, [186, 163, 23, 19, 35, 170, 185], ⟨areaIndex (0, 6, 8), false, ((mkRat (455901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [186, 163, 23, 19, 177, 169], ⟨areaIndex (2, 6, 7), true, ((mkRat (142961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [186, 163, 23, 19, 20, 24], ⟨areaIndex (2, 6, 8), true, ((mkRat (149997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [47, 31, 183, 29, 150, 161, 146], ⟨areaIndex (0, 2, 9), true, ((mkRat (27909) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [47, 31, 183, 29, 4, 172, 173], ⟨areaIndex (0, 3, 9), true, ((mkRat (79813) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [24, 191, 11], ⟨areaIndex (0, 2, 8), true, ((mkRat (37209) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [184, 187, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (422073) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [157, 192, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (841093) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [19, 189, 167], ⟨areaIndex (2, 4, 7), true, ((mkRat (109227) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [44, 19, 190], ⟨areaIndex (4, 6, 8), false, ((mkRat (467421) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 183, 31], ⟨areaIndex (4, 7, 8), true, ((mkRat (315469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [193, 4, 33, 174, 37], ⟨areaIndex (0, 2, 4), true, ((mkRat (609263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [193, 10, 153, 175, 34], ⟨areaIndex (0, 6, 8), true, ((mkRat (359223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 9⟩), [191, 10, 153, 168, 34], ⟨areaIndex (0, 6, 9), true, ((mkRat (123337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 200, 187, 170, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (458109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 175, 194, 170, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (189349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [37, 162, 194, 170, 4], ⟨areaIndex (0, 7, 8), false, ((mkRat (319449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [19, 193, 190, 199, 44], ⟨areaIndex (0, 2, 6), true, ((mkRat (113029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [196, 23, 19, 169, 186], ⟨areaIndex (2, 6, 7), true, ((mkRat (143941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [166, 194, 182, 4, 87], ⟨areaIndex (3, 4, 7), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [207, 170, 198, 4, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (519051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [180, 11, 24, 192, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (113369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [178, 11, 24, 171, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (131063) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [19, 195, 190, 4, 197, 33, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (183903) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [198, 211, 25, 202, 208, 10, 188], ⟨areaIndex (3, 4, 7), true, ((mkRat (326587) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 8), [197, 34, 19, 175, 20, 10, 190], ⟨areaIndex (0, 4, 7), false, ((mkRat (843079) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [19, 168, 23, 203, 178, 10, 34], ⟨areaIndex (4, 6, 9), true, ((mkRat (70447) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [194, 210, 25, 171, 195, 29, 204], ⟨areaIndex (3, 4, 9), true, ((mkRat (278033) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 31, 170, 182, 195, 29, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (361429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [23, 205, 201], ⟨areaIndex (0, 2, 9), true, ((mkRat (141433) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [212, 4, 213], ⟨areaIndex (0, 3, 7), true, ((mkRat (86589) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [208, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (106989) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [215, 4, 87], ⟨areaIndex (0, 4, 9), true, ((mkRat (509307) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [209, 192, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (844873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [216, 11, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (547429) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [19, 23, 214], ⟨areaIndex (2, 4, 9), true, ((mkRat (116947) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [44, 223, 24], ⟨areaIndex (4, 8, 9), false, ((mkRat (14963) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 9, true⟩, [34, 206, 10, 205, 217, 216], ⟨areaIndex (0, 6, 9), true, ((mkRat (261333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [35, 24, 11, 217, 218, 18, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (65177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [35, 24, 11, 217, 219, 20], ⟨areaIndex (4, 8, 9), true, ((mkRat (422) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [48, 23, 225, 205, 218, 18, 226], ⟨areaIndex (3, 6, 7), true, ((mkRat (153663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 3, false⟩, [44, 227, 24, 223, 33, 4, 221], ⟨areaIndex (0, 3, 9), true, ((mkRat (640063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 2, 4, false⟩, [44, 227, 24, 223, 44], ⟨areaIndex (2, 4, 9), false, ((mkRat (241189) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [230, 214, 23, 19, 33, 4, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (188163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 9, false⟩, [230, 214, 23, 19, 230], ⟨areaIndex (4, 6, 9), false, ((mkRat (148189) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [228, 231, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (217413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 222, 233, 219, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (201479) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [29, 11, 220, 31, 224], ⟨areaIndex (0, 7, 9), true, ((mkRat (374353) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 4 6 9), [232, 34, 23, 234, 223, 10, 235], ⟨areaIndex (2, 4, 6), false, ((mkRat (11311) 125000))⟩⟩]⟩, .interval 19 236⟩

def ppmp_node_rpmmmmmmpEndInput : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]

def ppmp_node_rpmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))))

def ppmp_node_rpmmmmmmpEndSignData1 : List SignStep := (ppmp_node_rpmmmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rpmmmmmmpEndFacts1 : List SFact := ppmp_node_rpmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmpEndFacts0
theorem ppmp_node_rpmmmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts0 ppmp_node_rpmmmmmmpEndSignData1 = some ppmp_node_rpmmmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmmmmmpEndSignData2 : List SignStep := (ppmp_node_rpmmmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rpmmmmmmpEndFacts2 : List SFact := ppmp_node_rpmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmpEndFacts1
theorem ppmp_node_rpmmmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts1 ppmp_node_rpmmmmmmpEndSignData2 = some ppmp_node_rpmmmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmmmmmpEndSignData3 : List SignStep := (ppmp_node_rpmmmmmmpEnd.signs.drop 16).take 5
def ppmp_node_rpmmmmmmpEndFacts3 : List SFact := ppmp_node_rpmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmmmpEndFacts2
theorem ppmp_node_rpmmmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts2 ppmp_node_rpmmmmmmpEndSignData3 = some ppmp_node_rpmmmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts0 ppmp_node_rpmmmmmmpEnd.signs = some ppmp_node_rpmmmmmmpEndFacts3 := by
  let chunks := ppmp_node_rpmmmmmmpEndSignData1 ++ (ppmp_node_rpmmmmmmpEndSignData2 ++ (ppmp_node_rpmmmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rpmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts0 steps = some ppmp_node_rpmmmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rpmmmmmmpEndSigns2_checked (ppmp_node_rpmmmmmmpEndSigns3_checked)))

theorem ppmp_node_rpmmmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rpmmmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndSeeds_checked : ppmp_node_rpmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmmpEndSeeds0_checked, ppmp_node_rpmmmmmmpEndSeeds1_checked, ppmp_node_rpmmmmmmpEndSeeds2_checked, ppmp_node_rpmmmmmmpEndSeeds3_checked, ppmp_node_rpmmmmmmpEndSeeds4_checked, ppmp_node_rpmmmmmmpEndSeeds5_checked]

def ppmp_node_rpmmmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (208559) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (29669907431) 31250000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (22609164909) 31250000000))⟩,
    ⟨48, true, ((mkRat (193377) 500000))⟩,
    ⟨49, true, ((mkRat (4465426211) 15625000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (85174613987) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (224727) 250000))⟩,
    ⟨23, false, ((mkRat (96258265749) 500000000000))⟩,
    ⟨27, false, ((mkRat (256984085861) 500000000000))⟩,
    ⟨28, false, ((mkRat (846353) 1000000))⟩,
    ⟨37, false, ((mkRat (256799026003) 500000000000))⟩,
    ⟨38, false, ((mkRat (233385638761) 250000000000))⟩,
    ⟨47, false, ((mkRat (953550533519) 1000000000000))⟩,
    ⟨48, false, ((mkRat (725820838363) 1000000000000))⟩,
    ⟨78, false, ((mkRat (362867189717) 500000000000))⟩,
    ⟨128, false, ((mkRat (104084566877) 125000000000))⟩,
    ⟨234, false, ((mkRat (77750879219) 125000000000))⟩,
    ⟨247, false, ((mkRat (94641510691) 125000000000))⟩,
    ⟨248, false, ((mkRat (355209) 500000))⟩,
    ⟨347, false, ((mkRat (111693175767) 250000000000))⟩,
    ⟨348, false, ((mkRat (158224652169) 250000000000))⟩,
    ⟨478, false, ((mkRat (195250217493) 500000000000))⟩,
    ⟨29, false, ((mkRat (660353) 1000000))⟩,
    ⟨39, false, ((mkRat (747543) 1000000))⟩,
    ⟨468, false, ((mkRat (262209) 500000))⟩,
    ⟨249, false, ((mkRat (262209) 500000))⟩,
    ⟨24, true, ((mkRat (69517) 125000))⟩,
    ⟨26, true, ((mkRat (163653) 1000000))⟩,
    ⟨268, true, ((mkRat (69783) 500000))⟩,
    ⟨238, true, ((mkRat (71253) 500000))⟩,
    ⟨124, true, ((mkRat (8009) 50000))⟩,
    ⟨347, true, ((mkRat (199971) 1000000))⟩,
    ⟨78, true, ((mkRat (324831) 1000000))⟩,
    ⟨79, true, ((mkRat (3901) 15625))⟩,
    ⟨489, true, ((mkRat (29689) 250000))⟩,
    ⟨78, true, ((mkRat (181383) 500000))⟩,
    ⟨278, true, ((mkRat (164799) 1000000))⟩,
    ⟨36, true, ((mkRat (135261) 1000000))⟩,
    ⟨247, true, ((mkRat (50351) 125000))⟩,
    ⟨39, true, ((mkRat (476241) 1000000))⟩,
    ⟨468, true, ((mkRat (193839) 500000))⟩,
    ⟨27, true, ((mkRat (379953) 1000000))⟩,
    ⟨469, true, ((mkRat (226571) 1000000))⟩,
    ⟨16, true, ((mkRat (180349) 1000000))⟩,
    ⟨267, true, ((mkRat (2469) 25000))⟩,
    ⟨346, true, ((mkRat (6099) 50000))⟩,
    ⟨367, true, ((mkRat (10221) 100000))⟩,
    ⟨29, true, ((mkRat (86703) 200000))⟩,
    ⟨349, true, ((mkRat (17121) 100000))⟩,
    ⟨79, true, ((mkRat (149161) 500000))⟩,
    ⟨48, true, ((mkRat (403783) 1000000))⟩,
    ⟨49, true, ((mkRat (23319) 62500))⟩,
    ⟨37, true, ((mkRat (330471) 1000000))⟩,
    ⟨78, true, ((mkRat (242161) 500000))⟩,
    ⟨234, true, ((mkRat (15399) 50000))⟩,
    ⟨249, true, ((mkRat (412571) 1000000))⟩,
    ⟨249, false, ((mkRat (249331) 500000))⟩,
    ⟨478, true, ((mkRat (76189) 250000))⟩,
    ⟨239, true, ((mkRat (78927) 500000))⟩,
    ⟨69, true, ((mkRat (173431) 1000000))⟩,
    ⟨468, true, ((mkRat (49277) 125000))⟩,
    ⟨39, false, ((mkRat (718163) 1000000))⟩,
    ⟨249, false, ((mkRat (246591) 500000))⟩,
    ⟨349, false, ((mkRat (8891) 25000))⟩,
    ⟨379, true, ((mkRat (59547) 500000))⟩,
    ⟨489, true, ((mkRat (120627) 1000000))⟩,
    ⟨367, true, ((mkRat (13291) 100000))⟩,
    ⟨26, true, ((mkRat (200107) 1000000))⟩,
    ⟨36, true, ((mkRat (148931) 1000000))⟩,
    ⟨268, true, ((mkRat (29681) 200000))⟩,
    ⟨467, false, ((mkRat (454049) 1000000))⟩,
    ⟨29, true, ((mkRat (7761) 15625))⟩,
    ⟨39, true, ((mkRat (282229) 500000))⟩,
    ⟨13, true, ((mkRat (10557) 25000))⟩,
    ⟨37, true, ((mkRat (374841) 1000000))⟩,
    ⟨38, true, ((mkRat (375229) 500000))⟩,
    ⟨468, false, ((mkRat (469013) 1000000))⟩,
    ⟨348, true, ((mkRat (384837) 1000000))⟩,
    ⟨478, true, ((mkRat (306627) 1000000))⟩,
    ⟨69, true, ((mkRat (25753) 125000))⟩,
    ⟨238, true, ((mkRat (31079) 200000))⟩,
    ⟨26, true, ((mkRat (103513) 500000))⟩,
    ⟨347, true, ((mkRat (49821) 200000))⟩,
    ⟨348, true, ((mkRat (102697) 250000))⟩,
    ⟨278, true, ((mkRat (11079) 62500))⟩,
    ⟨389, true, ((mkRat (4069) 40000))⟩,
    ⟨279, true, ((mkRat (179437) 1000000))⟩,
    ⟨36, true, ((mkRat (169479) 1000000))⟩,
    ⟨368, true, ((mkRat (111993) 500000))⟩,
    ⟨468, true, ((mkRat (84423) 200000))⟩,
    ⟨27, true, ((mkRat (18503) 40000))⟩,
    ⟨47, false, ((mkRat (885913) 1000000))⟩,
    ⟨469, true, ((mkRat (51909) 200000))⟩,
    ⟨16, true, ((mkRat (189933) 1000000))⟩,
    ⟨267, true, ((mkRat (6423) 50000))⟩,
    ⟨346, true, ((mkRat (65493) 500000))⟩,
    ⟨238, true, ((mkRat (31329) 200000))⟩,
    ⟨349, true, ((mkRat (206283) 1000000))⟩,
    ⟨278, true, ((mkRat (90197) 500000))⟩,
    ⟨79, true, ((mkRat (40721) 125000))⟩,
    ⟨179, true, ((mkRat (135309) 1000000))⟩,
    ⟨29, true, ((mkRat (10121) 20000))⟩,
    ⟨48, true, ((mkRat (213341) 500000))⟩,
    ⟨49, true, ((mkRat (437557) 1000000))⟩,
    ⟨37, true, ((mkRat (395389) 1000000))⟩,
    ⟨38, true, ((mkRat (759183) 1000000))⟩,
    ⟨78, true, ((mkRat (63971) 125000))⟩,
    ⟨234, true, ((mkRat (158493) 500000))⟩,
    ⟨249, true, ((mkRat (89109) 200000))⟩,
    ⟨489, false, ((mkRat (171873) 1000000))⟩,
    ⟨239, true, ((mkRat (164169) 1000000))⟩,
    ⟨679, true, ((mkRat (143533) 1000000))⟩,
    ⟨68, true, ((mkRat (66343) 200000))⟩,
    ⟨367, true, ((mkRat (73011) 500000))⟩,
    ⟨379, true, ((mkRat (126227) 1000000))⟩,
    ⟨489, true, ((mkRat (15393) 125000))⟩,
    ⟨36, true, ((mkRat (170621) 1000000))⟩,
    ⟨29, true, ((mkRat (134993) 250000))⟩,
    ⟨39, true, ((mkRat (306989) 500000))⟩,
    ⟨49, false, ((mkRat (636801) 1000000))⟩,
    ⟨28, true, ((mkRat (181493) 250000))⟩,
    ⟨37, true, ((mkRat (409643) 1000000))⟩,
    ⟨38, true, ((mkRat (808703) 1000000))⟩,
    ⟨478, true, ((mkRat (38643) 125000))⟩,
    ⟨24, true, ((mkRat (147163) 250000))⟩,
    ⟨78, false, ((mkRat (686987) 1000000))⟩,
    ⟨238, true, ((mkRat (82001) 500000))⟩,
    ⟨26, true, ((mkRat (54501) 250000))⟩,
    ⟨347, true, ((mkRat (284541) 1000000))⟩,
    ⟨124, true, ((mkRat (164347) 1000000))⟩,
    ⟨348, true, ((mkRat (234177) 500000))⟩,
    ⟨389, true, ((mkRat (109589) 1000000))⟩,
    ⟨489, true, ((mkRat (12437) 100000))⟩,
    ⟨36, true, ((mkRat (177103) 1000000))⟩,
    ⟨368, true, ((mkRat (240559) 1000000))⟩,
    ⟨27, true, ((mkRat (468017) 1000000))⟩,
    ⟨47, false, ((mkRat (868713) 1000000))⟩,
    ⟨469, true, ((mkRat (270477) 1000000))⟩,
    ⟨267, true, ((mkRat (137821) 1000000))⟩,
    ⟨346, true, ((mkRat (67689) 500000))⟩,
    ⟨349, true, ((mkRat (242871) 1000000))⟩,
    ⟨467, true, ((mkRat (155087) 500000))⟩,
    ⟨79, true, ((mkRat (85861) 250000))⟩,
    ⟨279, true, ((mkRat (209091) 1000000))⟩,
    ⟨48, true, ((mkRat (60531) 125000))⟩,
    ⟨49, true, ((mkRat (94829) 200000))⟩,
    ⟨37, true, ((mkRat (3329) 8000))⟩,
    ⟨38, true, ((mkRat (816567) 1000000))⟩,
    ⟨48, false, ((mkRat (357837) 500000))⟩,
    ⟨78, true, ((mkRat (132361) 250000))⟩,
    ⟨234, true, ((mkRat (160689) 500000))⟩,
    ⟨247, true, ((mkRat (108199) 200000))⟩,
    ⟨249, true, ((mkRat (456477) 1000000))⟩,
    ⟨249, false, ((mkRat (61631) 125000))⟩,
    ⟨239, true, ((mkRat (33297) 200000))⟩,
    ⟨69, true, ((mkRat (243379) 1000000))⟩,
    ⟨379, true, ((mkRat (64253) 500000))⟩,
    ⟨489, true, ((mkRat (129469) 1000000))⟩,
    ⟨367, true, ((mkRat (37557) 250000))⟩,
    ⟨89, false, ((mkRat (16043) 125000))⟩,
    ⟨249, false, ((mkRat (487949) 1000000))⟩,
    ⟨36, true, ((mkRat (35769) 200000))⟩,
    ⟨68, false, ((mkRat (455901) 1000000))⟩,
    ⟨267, true, ((mkRat (142961) 1000000))⟩,
    ⟨268, true, ((mkRat (149997) 1000000))⟩,
    ⟨29, true, ((mkRat (27909) 50000))⟩,
    ⟨39, true, ((mkRat (79813) 125000))⟩,
    ⟨28, true, ((mkRat (37209) 50000))⟩,
    ⟨37, true, ((mkRat (422073) 1000000))⟩,
    ⟨38, true, ((mkRat (841093) 1000000))⟩,
    ⟨247, true, ((mkRat (109227) 200000))⟩,
    ⟨468, false, ((mkRat (467421) 1000000))⟩,
    ⟨478, true, ((mkRat (315469) 1000000))⟩,
    ⟨24, true, ((mkRat (609263) 1000000))⟩,
    ⟨68, true, ((mkRat (359223) 1000000))⟩,
    ⟨69, true, ((mkRat (123337) 500000))⟩,
    ⟨46, true, ((mkRat (458109) 1000000))⟩,
    ⟨47, true, ((mkRat (189349) 250000))⟩,
    ⟨78, false, ((mkRat (319449) 500000))⟩,
    ⟨26, true, ((mkRat (113029) 500000))⟩,
    ⟨267, true, ((mkRat (143941) 1000000))⟩,
    ⟨347, true, ((mkRat (312627) 1000000))⟩,
    ⟨348, true, ((mkRat (519051) 1000000))⟩,
    ⟨389, true, ((mkRat (113369) 1000000))⟩,
    ⟨489, true, ((mkRat (131063) 1000000))⟩,
    ⟨36, true, ((mkRat (183903) 1000000))⟩,
    ⟨347, true, ((mkRat (326587) 1000000))⟩,
    ⟨47, false, ((mkRat (843079) 1000000))⟩,
    ⟨469, true, ((mkRat (70447) 250000))⟩,
    ⟨349, true, ((mkRat (278033) 1000000))⟩,
    ⟨79, true, ((mkRat (361429) 1000000))⟩,
    ⟨29, true, ((mkRat (141433) 250000))⟩,
    ⟨37, true, ((mkRat (86589) 200000))⟩,
    ⟨48, true, ((mkRat (106989) 200000))⟩,
    ⟨49, true, ((mkRat (509307) 1000000))⟩,
    ⟨38, true, ((mkRat (844873) 1000000))⟩,
    ⟨78, true, ((mkRat (547429) 1000000))⟩,
    ⟨249, true, ((mkRat (116947) 250000))⟩,
    ⟨489, false, ((mkRat (14963) 100000))⟩,
    ⟨69, true, ((mkRat (261333) 1000000))⟩,
    ⟨379, true, ((mkRat (65177) 500000))⟩,
    ⟨489, true, ((mkRat (422) 3125))⟩,
    ⟨367, true, ((mkRat (153663) 1000000))⟩,
    ⟨39, true, ((mkRat (640063) 1000000))⟩,
    ⟨249, false, ((mkRat (241189) 500000))⟩,
    ⟨36, true, ((mkRat (188163) 1000000))⟩,
    ⟨469, false, ((mkRat (148189) 500000))⟩,
    ⟨37, true, ((mkRat (217413) 500000))⟩,
    ⟨47, true, ((mkRat (201479) 250000))⟩,
    ⟨79, true, ((mkRat (374353) 1000000))⟩,
    ⟨246, false, ((mkRat (11311) 125000))⟩]
theorem ppmp_node_rpmmmmmmpEndRecords_eq : ppmp_node_rpmmmmmmpEndRecords = ppmp_node_rpmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmmmmpEndArea0_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea1_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea2_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea3_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea4_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea5_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea6_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea7_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea8_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea9_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea10_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea11_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea12_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea13_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea14_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea15_checked :
    ppmp_node_rpmmmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 ppmp_node_rpmmmmmmpEndRecords (180,9) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmmmpEndArea_checked :
    ppmp_node_rpmmmmmmpEnd.area.check .ppmp ppmp_node_rpmmmmmmpEndInput ppmp_node_rpmmmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 9)] ppmp_node_rpmmmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rpmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmmmpEndArea0_checked, ppmp_node_rpmmmmmmpEndArea1_checked, ppmp_node_rpmmmmmmpEndArea2_checked, ppmp_node_rpmmmmmmpEndArea3_checked, ppmp_node_rpmmmmmmpEndArea4_checked, ppmp_node_rpmmmmmmpEndArea5_checked, ppmp_node_rpmmmmmmpEndArea6_checked, ppmp_node_rpmmmmmmpEndArea7_checked, ppmp_node_rpmmmmmmpEndArea8_checked, ppmp_node_rpmmmmmmpEndArea9_checked, ppmp_node_rpmmmmmmpEndArea10_checked, ppmp_node_rpmmmmmmpEndArea11_checked, ppmp_node_rpmmmmmmpEndArea12_checked, ppmp_node_rpmmmmmmpEndArea13_checked, ppmp_node_rpmmmmmmpEndArea14_checked, ppmp_node_rpmmmmmmpEndArea15_checked]

theorem ppmp_node_rpmmmmmmpEnd_checked : ppmp_node_rpmmmmmmpEnd.check .ppmp ppmp_node_rpmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmmmmmpEndSigns_checked ppmp_node_rpmmmmmmpEndArea_checked
  rw [← ppmp_node_rpmmmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmmmmmp : Branch :=
  .area ppmp_node_rpmmmmmmpEnd

theorem ppmp_node_rpmmmmmmp_checked : ppmp_node_rpmmmmmmp.check .ppmp [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rpmmmmmmpEnd.check .ppmp ppmp_node_rpmmmmmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rpmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
