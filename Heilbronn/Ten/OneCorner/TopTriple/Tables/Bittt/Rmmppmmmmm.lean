module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-45263480831) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-61647614213) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-39977823193) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-10561402623) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-433930739377) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (1544127007) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-3993400439) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-1965965173) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-16142765407) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1054597961) 20000000000)),
    .box (1, 5, 8) true ((mkRat (10338331097) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-13765078929) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-2823006821) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-408147373) 50000000000)),
    .box (2, 5, 6) false ((mkRat (16480549609) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-187044654889) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-213229919047) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-68655830779) 500000000000)),
    .box (2, 6, 7) false ((mkRat (3016294067) 50000000000)),
    .box (2, 6, 9) false ((mkRat (1261930843) 31250000000)),
    .box (3, 4, 5) true ((mkRat (-66150386009) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-21391325547) 62500000000)),
    .box (3, 5, 9) false ((mkRat (93347679) 100000000000)),
    .box (3, 6, 8) false ((mkRat (577319279) 10000000000)),
    .box (4, 5, 7) true ((mkRat (-16336505949) 100000000000)),
    .box (4, 5, 9) true ((mkRat (-90336622997) 500000000000)),
    .box (5, 8, 9) false ((mkRat (-3048163) 1000000000)),
    .box (6, 8, 9) false ((mkRat (1434646529) 25000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((0, 6, 7), false)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 8, 5, .triangle (0, 1, 2), 1, true⟩,
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (86540095121) 125000000000)),
    .plucker ⟨7, 1, 3, 5, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (228988089349) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (30091) 100000))),
    (.floor (0, 3, 8) true, ((mkRat (179702788071) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392892403073) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989152569199) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (951324925999) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (473248919801) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392892993601) 500000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (211154672401) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (347592099547) 500000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (77696506891) 100000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (94343317453) 250000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (583149823863) 1000000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [34, 13, 5], ⟨areaIndex (0, 3, 6), false, ((mkRat (617153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [37, 4, 8], ⟨areaIndex (4, 5, 8), false, ((mkRat (206893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [1, 8, 3, 4, 37], ⟨areaIndex (0, 3, 5), true, ((mkRat (41029) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [16, 18, 12, 23, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (26033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [44, 34, 15, 4, 6], ⟨areaIndex (3, 4, 5), false, ((mkRat (552379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [14, 6, 25, 1, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (294569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [17, 27, 18, 26, 42], ⟨areaIndex (3, 5, 6), true, ((mkRat (38793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 6⟩), [18, 9, 3, 27, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (155563) 500000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 7 8), [26, 48, 29, 13, 27, 14, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (7177) 50000))⟩⟩,
    ⟨.relation (.six 3 4 5 6 8 9), [27, 16, 31, 13, 28, 48, 47], ⟨areaIndex (6, 8, 9), true, ((mkRat (4489) 40000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [4, 50, 8, 13, 6, 49, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (263421) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [44, 43, 4, 50, 8, 13, 6], ⟨areaIndex (3, 5, 6), false, ((mkRat (288887) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 27, 10, 7, 6, 11, 33], ⟨areaIndex (4, 5, 6), true, ((mkRat (2083) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [2, 27, 21, 7, 3, 26, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (89553) 250000))⟩⟩,
    ⟨.relation (.six 5 8 3 4 6 7), [13, 29, 19, 53, 14, 27, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (80691) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 4 5 8), [4, 51, 8, 57, 6, 26, 44], ⟨areaIndex (0, 6, 7), true, ((mkRat (148527) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 5 8), [4, 52, 8, 24, 6, 28, 44], ⟨areaIndex (0, 6, 9), true, ((mkRat (60977) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [25, 59, 56, 24, 6, 32, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (15919) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [34, 45, 4], ⟨areaIndex (3, 4, 5), false, ((mkRat (485863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [55, 4, 7], ⟨areaIndex (0, 4, 6), true, ((mkRat (5803) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [57, 62, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (374293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [41, 36, 6], ⟨areaIndex (0, 7, 8), false, ((mkRat (39367) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [36, 6, 56], ⟨areaIndex (4, 7, 8), true, ((mkRat (52857) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [13, 49, 55], ⟨areaIndex (3, 4, 5), true, ((mkRat (176161) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [61, 18, 53], ⟨areaIndex (3, 4, 8), true, ((mkRat (235779) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [22, 46, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (63233) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 7)), [55, 57, 26], ⟨areaIndex (4, 5, 7), true, ((mkRat (89633) 250000))⟩⟩,
    ⟨.relation (.affine (5, 6, 7, 8)), [26, 27, 51], ⟨areaIndex (5, 7, 8), true, ((mkRat (16477) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [34, 66, 4, 45, 34], ⟨areaIndex (0, 3, 5), false, ((mkRat (543831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [34, 66, 4, 45, 3, 37], ⟨areaIndex (0, 5, 8), false, ((mkRat (364439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [34, 66, 4, 45, 6, 67], ⟨areaIndex (4, 5, 8), true, ((mkRat (36441) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [37, 73, 8, 4, 63, 56], ⟨areaIndex (0, 5, 7), true, ((mkRat (308187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [37, 73, 8, 4, 34, 67], ⟨areaIndex (3, 4, 5), false, ((mkRat (465067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 8, true⟩, [37, 73, 8, 4, 35, 39], ⟨areaIndex (3, 5, 8), false, ((mkRat (186947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 7, false⟩, [37, 73, 8, 4, 36, 65], ⟨areaIndex (4, 5, 7), false, ((mkRat (30369) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 8, true⟩, [37, 73, 8, 4, 64, 41], ⟨areaIndex (5, 7, 8), false, ((mkRat (232837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 6, 3, 8, false⟩, [72, 27, 9, 7, 3, 18], ⟨areaIndex (3, 6, 8), true, ((mkRat (36053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 6, 4, 8, true⟩, [72, 27, 9, 7, 6, 73], ⟨areaIndex (4, 6, 8), true, ((mkRat (251493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 6, 7, 8, false⟩, [72, 27, 9, 7, 56, 70], ⟨areaIndex (6, 7, 8), true, ((mkRat (35101) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 8, true⟩, [76, 27, 79, 49, 76], ⟨areaIndex (3, 6, 8), false, ((mkRat (15613) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 5, true⟩, [82, 60, 23, 20, 49, 18], ⟨areaIndex (3, 5, 9), true, ((mkRat (158067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 0, 4, true⟩, [78, 81, 27, 26, 4, 63, 6], ⟨areaIndex (0, 4, 6), true, ((mkRat (343953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 0, 5, true⟩, [78, 81, 27, 26, 74, 8], ⟨areaIndex (0, 5, 6), true, ((mkRat (117267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 5, true⟩, [78, 81, 27, 26, 68, 18], ⟨areaIndex (3, 5, 6), true, ((mkRat (10087) 50000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 3, 8, true⟩, [78, 81, 27, 26, 76, 21], ⟨areaIndex (3, 6, 8), false, ((mkRat (430533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 4, 5, false⟩, [78, 81, 27, 26, 69, 73], ⟨areaIndex (4, 5, 6), true, ((mkRat (129823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 6, 7, 8, true⟩, [78, 81, 27, 26, 78], ⟨areaIndex (6, 7, 8), false, ((mkRat (139837) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 6, 3, 7, 8), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 6, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (4, 6, 7) true .box), ((mkRat (84339079) 160000000))⟩, ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (6, 7, 8) true .box), ((mkRat (16036588143) 40000000000))⟩⟩) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (20164) 15625)⟩, [80, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (3559) 20000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [34, 13, 84], ⟨areaIndex (0, 3, 6), false, ((mkRat (2761) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [90, 84, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (818957) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [36, 90, 84], ⟨areaIndex (0, 6, 7), false, ((mkRat (84919) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 8) 6), [85, 9, 27], ⟨areaIndex (0, 5, 8), true, ((mkRat (303267) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [13, 86, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (424563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [75, 13, 86], ⟨areaIndex (4, 5, 6), false, ((mkRat (170327) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [22, 83, 30], ⟨areaIndex (3, 5, 7), true, ((mkRat (344067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [96, 71, 86, 4, 95], ⟨areaIndex (0, 5, 6), false, ((mkRat (34797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [95, 94, 18, 4, 71], ⟨areaIndex (4, 5, 8), true, ((mkRat (355437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [95, 94, 18, 4, 44], ⟨areaIndex (0, 3, 5), true, ((mkRat (58393) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [86, 94, 100, 27, 76], ⟨areaIndex (0, 5, 6), true, ((mkRat (139913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [97, 27, 18, 26, 78], ⟨areaIndex (3, 5, 6), true, ((mkRat (12957) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [13, 101, 102, 84, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (495033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [96, 91, 13, 101, 102], ⟨areaIndex (0, 4, 6), false, ((mkRat (195461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [13, 58, 19, 84, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (223811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [102, 9, 103, 27, 87], ⟨areaIndex (0, 5, 6), true, ((mkRat (75857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [105, 106, 84, 26, 93], ⟨areaIndex (4, 5, 6), true, ((mkRat (155307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [105, 106, 84, 26, 96], ⟨areaIndex (0, 6, 7), true, ((mkRat (193577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 8⟩), [107, 9, 84, 27, 98], ⟨areaIndex (4, 6, 8), true, ((mkRat (66717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 5, 7, 8⟩), [108, 27, 9, 26, 89], ⟨areaIndex (0, 5, 6), true, ((mkRat (31933) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 5, 7, 8⟩), [108, 27, 9, 26, 98], ⟨areaIndex (6, 7, 8), true, ((mkRat (16041) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [13, 27, 102, 109, 96], ⟨areaIndex (3, 6, 8), true, ((mkRat (187797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 7, 8⟩), [13, 111, 19, 109, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (11419) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 5, 7, 8⟩), [19, 27, 112, 26, 89], ⟨areaIndex (3, 5, 6), true, ((mkRat (27209) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [113, 27, 109, 26, 96], ⟨areaIndex (6, 7, 8), true, ((mkRat (270409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [96, 89, 109, 26, 27], ⟨areaIndex (4, 6, 7), false, ((mkRat (61337) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 4, 5, 7, 8⟩), [96, 89, 113, 27, 26], ⟨areaIndex (4, 6, 8), false, ((mkRat (70959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 6⟩), [99, 9, 6, 27, 72], ⟨areaIndex (4, 6, 8), true, ((mkRat (133901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 6⟩), [99, 9, 6, 27, 117], ⟨areaIndex (0, 5, 8), true, ((mkRat (85963) 250000))⟩⟩,
    ⟨.relation (.six 0 3 4 6 7 8), [115, 1, 118, 2, 116, 35, 91], ⟨areaIndex (4, 7, 8), true, ((mkRat (85893) 500000))⟩⟩,
    ⟨.relation (.six 0 4 5 6 7 8), [26, 6, 115, 4, 27, 92, 104], ⟨areaIndex (5, 7, 8), true, ((mkRat (424261) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 6 8), [117, 71, 13, 119, 112, 4, 110], ⟨areaIndex (3, 4, 8), false, ((mkRat (8558) 15625))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [4, 112, 119, 13, 6, 114, 91], ⟨areaIndex (4, 5, 8), true, ((mkRat (78947) 200000))⟩⟩,
    ⟨.relation (.six 3 6 4 5 7 8), [121, 13, 120, 114, 123, 19, 77], ⟨areaIndex (3, 6, 8), true, ((mkRat (384809) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [1, 115, 6, 19, 122, 93, 116], ⟨areaIndex (0, 3, 8), true, ((mkRat (21271) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 5 8), [76, 93, 119, 19, 125, 26, 115], ⟨areaIndex (0, 3, 5), false, ((mkRat (263387) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [126, 117, 95, 9, 4, 124, 27], ⟨areaIndex (0, 3, 4), false, ((mkRat (798343) 1000000))⟩⟩]⟩, .interval 1 127⟩

def bittt_node_rmmppmmmmmEndInput : Box := [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446389) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))]

def bittt_node_rmmppmmmmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmmppmmmmmEndSignData1 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 0).take 8
def bittt_node_rmmppmmmmmEndFacts1 : List SFact := bittt_node_rmmppmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts0
theorem bittt_node_rmmppmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts0 bittt_node_rmmppmmmmmEndSignData1 = some bittt_node_rmmppmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmmppmmmmmEndSignData2 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 8).take 8
def bittt_node_rmmppmmmmmEndFacts2 : List SFact := bittt_node_rmmppmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts1
theorem bittt_node_rmmppmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts1 bittt_node_rmmppmmmmmEndSignData2 = some bittt_node_rmmppmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmmppmmmmmEndSignData3 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 16).take 8
def bittt_node_rmmppmmmmmEndFacts3 : List SFact := bittt_node_rmmppmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts2
theorem bittt_node_rmmppmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts2 bittt_node_rmmppmmmmmEndSignData3 = some bittt_node_rmmppmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmmppmmmmmEndSignData4 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 24).take 8
def bittt_node_rmmppmmmmmEndFacts4 : List SFact := bittt_node_rmmppmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts3
theorem bittt_node_rmmppmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts3 bittt_node_rmmppmmmmmEndSignData4 = some bittt_node_rmmppmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmmppmmmmmEndSignData5 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 32).take 8
def bittt_node_rmmppmmmmmEndFacts5 : List SFact := bittt_node_rmmppmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts4
theorem bittt_node_rmmppmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts4 bittt_node_rmmppmmmmmEndSignData5 = some bittt_node_rmmppmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rmmppmmmmmEndSignData6 : List SignStep := (bittt_node_rmmppmmmmmEnd.signs.drop 40).take 2
def bittt_node_rmmppmmmmmEndFacts6 : List SFact := bittt_node_rmmppmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmppmmmmmEndFacts5
theorem bittt_node_rmmppmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts5 bittt_node_rmmppmmmmmEndSignData6 = some bittt_node_rmmppmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts0 bittt_node_rmmppmmmmmEnd.signs = some bittt_node_rmmppmmmmmEndFacts6 := by
  let chunks := bittt_node_rmmppmmmmmEndSignData1 ++ (bittt_node_rmmppmmmmmEndSignData2 ++ (bittt_node_rmmppmmmmmEndSignData3 ++ (bittt_node_rmmppmmmmmEndSignData4 ++ (bittt_node_rmmppmmmmmEndSignData5 ++ (bittt_node_rmmppmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmmppmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts0 steps = some bittt_node_rmmppmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmmppmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rmmppmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rmmppmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rmmppmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rmmppmmmmmEndSigns5_checked (bittt_node_rmmppmmmmmEndSigns6_checked))))))

theorem bittt_node_rmmppmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds4_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds5_checked :
    (listSlice bittt_node_rmmppmmmmmEnd.area.seeds (40,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndSeeds_checked : bittt_node_rmmppmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmmEndSeeds0_checked, bittt_node_rmmppmmmmmEndSeeds1_checked, bittt_node_rmmppmmmmmEndSeeds2_checked, bittt_node_rmmppmmmmmEndSeeds3_checked, bittt_node_rmmppmmmmmEndSeeds4_checked, bittt_node_rmmppmmmmmEndSeeds5_checked]

def bittt_node_rmmppmmmmmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (228988089349) 250000000000))⟩,
    ⟨37, true, ((mkRat (30091) 100000))⟩,
    ⟨38, true, ((mkRat (179702788071) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨18, false, ((mkRat (392892403073) 500000000000))⟩,
    ⟨34, false, ((mkRat (989152569199) 1000000000000))⟩,
    ⟨38, false, ((mkRat (951324925999) 1000000000000))⟩,
    ⟨47, false, ((mkRat (473248919801) 500000000000))⟩,
    ⟨48, false, ((mkRat (392892993601) 500000000000))⟩,
    ⟨58, false, ((mkRat (211154672401) 500000000000))⟩,
    ⟨348, false, ((mkRat (347592099547) 500000000000))⟩,
    ⟨358, false, ((mkRat (77696506891) 100000000000))⟩,
    ⟨478, false, ((mkRat (94343317453) 250000000000))⟩,
    ⟨578, false, ((mkRat (583149823863) 1000000000000))⟩,
    ⟨36, false, ((mkRat (617153) 1000000))⟩,
    ⟨458, false, ((mkRat (206893) 500000))⟩,
    ⟨35, true, ((mkRat (41029) 100000))⟩,
    ⟨359, true, ((mkRat (26033) 200000))⟩,
    ⟨345, false, ((mkRat (552379) 1000000))⟩,
    ⟨348, true, ((mkRat (294569) 1000000))⟩,
    ⟨356, true, ((mkRat (38793) 250000))⟩,
    ⟨368, true, ((mkRat (155563) 500000))⟩,
    ⟨678, true, ((mkRat (7177) 50000))⟩,
    ⟨689, true, ((mkRat (4489) 40000))⟩,
    ⟨458, true, ((mkRat (263421) 1000000))⟩,
    ⟨356, false, ((mkRat (288887) 1000000))⟩,
    ⟨456, true, ((mkRat (2083) 20000))⟩,
    ⟨78, true, ((mkRat (89553) 250000))⟩,
    ⟨467, true, ((mkRat (80691) 500000))⟩,
    ⟨67, true, ((mkRat (148527) 500000))⟩,
    ⟨69, true, ((mkRat (60977) 250000))⟩,
    ⟨689, true, ((mkRat (15919) 125000))⟩,
    ⟨345, false, ((mkRat (485863) 1000000))⟩,
    ⟨46, true, ((mkRat (5803) 20000))⟩,
    ⟨47, true, ((mkRat (374293) 500000))⟩,
    ⟨78, false, ((mkRat (39367) 62500))⟩,
    ⟨478, true, ((mkRat (52857) 500000))⟩,
    ⟨345, true, ((mkRat (176161) 500000))⟩,
    ⟨348, true, ((mkRat (235779) 500000))⟩,
    ⟨357, true, ((mkRat (63233) 200000))⟩,
    ⟨457, true, ((mkRat (89633) 250000))⟩,
    ⟨578, true, ((mkRat (16477) 50000))⟩,
    ⟨35, false, ((mkRat (543831) 1000000))⟩,
    ⟨58, false, ((mkRat (364439) 1000000))⟩,
    ⟨458, true, ((mkRat (36441) 125000))⟩,
    ⟨57, true, ((mkRat (308187) 1000000))⟩,
    ⟨345, false, ((mkRat (465067) 1000000))⟩,
    ⟨358, false, ((mkRat (186947) 250000))⟩,
    ⟨457, false, ((mkRat (30369) 62500))⟩,
    ⟨578, false, ((mkRat (232837) 500000))⟩,
    ⟨368, true, ((mkRat (36053) 100000))⟩,
    ⟨468, true, ((mkRat (251493) 1000000))⟩,
    ⟨678, true, ((mkRat (35101) 200000))⟩,
    ⟨368, false, ((mkRat (15613) 31250))⟩,
    ⟨359, true, ((mkRat (158067) 1000000))⟩,
    ⟨46, true, ((mkRat (343953) 1000000))⟩,
    ⟨56, true, ((mkRat (117267) 1000000))⟩,
    ⟨356, true, ((mkRat (10087) 50000))⟩,
    ⟨368, false, ((mkRat (430533) 1000000))⟩,
    ⟨456, true, ((mkRat (129823) 1000000))⟩,
    ⟨678, false, ((mkRat (139837) 500000))⟩,
    ⟨467, true, ((mkRat (3559) 20000))⟩,
    ⟨36, false, ((mkRat (2761) 5000))⟩,
    ⟨47, true, ((mkRat (818957) 1000000))⟩,
    ⟨67, false, ((mkRat (84919) 200000))⟩,
    ⟨58, true, ((mkRat (303267) 1000000))⟩,
    ⟨345, true, ((mkRat (424563) 1000000))⟩,
    ⟨456, false, ((mkRat (170327) 1000000))⟩,
    ⟨357, true, ((mkRat (344067) 1000000))⟩,
    ⟨56, false, ((mkRat (34797) 200000))⟩,
    ⟨458, true, ((mkRat (355437) 1000000))⟩,
    ⟨35, true, ((mkRat (58393) 125000))⟩,
    ⟨56, true, ((mkRat (139913) 1000000))⟩,
    ⟨356, true, ((mkRat (12957) 62500))⟩,
    ⟨36, true, ((mkRat (495033) 1000000))⟩,
    ⟨46, false, ((mkRat (195461) 500000))⟩,
    ⟨467, true, ((mkRat (223811) 1000000))⟩,
    ⟨56, true, ((mkRat (75857) 500000))⟩,
    ⟨456, true, ((mkRat (155307) 1000000))⟩,
    ⟨67, true, ((mkRat (193577) 500000))⟩,
    ⟨468, true, ((mkRat (66717) 250000))⟩,
    ⟨56, true, ((mkRat (31933) 200000))⟩,
    ⟨678, true, ((mkRat (16041) 62500))⟩,
    ⟨368, true, ((mkRat (187797) 500000))⟩,
    ⟨467, true, ((mkRat (11419) 50000))⟩,
    ⟨356, true, ((mkRat (27209) 125000))⟩,
    ⟨678, true, ((mkRat (270409) 1000000))⟩,
    ⟨467, false, ((mkRat (61337) 250000))⟩,
    ⟨468, false, ((mkRat (70959) 250000))⟩,
    ⟨468, true, ((mkRat (133901) 500000))⟩,
    ⟨58, true, ((mkRat (85963) 250000))⟩,
    ⟨478, true, ((mkRat (85893) 500000))⟩,
    ⟨578, true, ((mkRat (424261) 1000000))⟩,
    ⟨348, false, ((mkRat (8558) 15625))⟩,
    ⟨458, true, ((mkRat (78947) 200000))⟩,
    ⟨368, true, ((mkRat (384809) 1000000))⟩,
    ⟨38, true, ((mkRat (21271) 25000))⟩,
    ⟨35, false, ((mkRat (263387) 500000))⟩,
    ⟨34, false, ((mkRat (798343) 1000000))⟩]
theorem bittt_node_rmmppmmmmmEndRecords_eq : bittt_node_rmmppmmmmmEndRecords = bittt_node_rmmppmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppmmmmmEndArea0_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea1_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea2_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea3_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea4_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea5_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea6_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea7_checked :
    bittt_node_rmmppmmmmmEnd.area.checkSlice .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 bittt_node_rmmppmmmmmEndRecords (84,1) = true := by
  decide +kernel

theorem bittt_node_rmmppmmmmmEndArea_checked :
    bittt_node_rmmppmmmmmEnd.area.check .bittt bittt_node_rmmppmmmmmEndInput bittt_node_rmmppmmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 1)] bittt_node_rmmppmmmmmEndRecords_eq (by decide +kernel) bittt_node_rmmppmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppmmmmmEndArea0_checked, bittt_node_rmmppmmmmmEndArea1_checked, bittt_node_rmmppmmmmmEndArea2_checked, bittt_node_rmmppmmmmmEndArea3_checked, bittt_node_rmmppmmmmmEndArea4_checked, bittt_node_rmmppmmmmmEndArea5_checked, bittt_node_rmmppmmmmmEndArea6_checked, bittt_node_rmmppmmmmmEndArea7_checked]

theorem bittt_node_rmmppmmmmmEnd_checked : bittt_node_rmmppmmmmmEnd.check .bittt bittt_node_rmmppmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppmmmmmEndSigns_checked bittt_node_rmmppmmmmmEndArea_checked
  rw [← bittt_node_rmmppmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rmmppmmmmm : Branch :=
  .area bittt_node_rmmppmmmmmEnd

theorem bittt_node_rmmppmmmmm_checked : bittt_node_rmmppmmmmm.check .bittt [((mkRat (222343) 500000), (mkRat (446389) 500000)), ((mkRat (273) 625), (mkRat (446389) 500000)), ((mkRat (104151) 1000000), (mkRat (53197) 250000)), ((mkRat (104151) 1000000), (mkRat (394983) 1000000)), ((mkRat (58233) 500000), (mkRat (209077) 1000000)), ((mkRat (225543) 1000000), (mkRat (59971) 100000)), ((mkRat (79719) 250000), (mkRat (640471) 1000000)), ((mkRat (3063) 8000), (mkRat (376919) 500000)), ((mkRat (149489) 200000), 1), ((mkRat (256849) 500000), (mkRat (176033) 200000)), ((mkRat (467351) 1000000), (mkRat (880157) 1000000)), ((mkRat (453049) 500000), 1), ((mkRat (145961) 200000), (mkRat (864131) 1000000)), ((mkRat (85947) 250000), (mkRat (749081) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmmppmmmmmEnd.check .bittt bittt_node_rmmppmmmmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (7, 5, 6) false :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmppmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
