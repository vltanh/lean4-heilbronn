module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppppmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102288927451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-64421060427) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207632957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-200772183313) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-34254815201) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-78675459143) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-36936937) 5000000000)),
    .box (1, 5, 8) true ((mkRat (11754194111) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-24356581061) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-18444208001) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265151104383) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-28266794083) 125000000000)),
    .box (2, 5, 9) false ((mkRat (-1253575407) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-222054106253) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-188158176963) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-12270868463) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-124737619857) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-65902988697) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (1083229993) 20000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(7, 8, 9), [], 5, ((5, 8, 9), false)⟩ true ((mkRat (134856493311) 500000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (17627487801) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (426209) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37753187) 50000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (19013286449) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46935643689) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532080703761) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (820517147337) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (671150069) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [15, 4, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (181137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [37, 28, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (143633) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 10, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (24099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (75983) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [27, 12, 30, 8, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (25329) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [23, 14, 29, 12, 24, 49, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (58089) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [6, 16, 25, 45, 7, 15, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (14141) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 23, 14, 48, 47, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (148203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 51], ⟨areaIndex (0, 1, 6), true, ((mkRat (37391) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (420353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (8924) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [24, 29, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (151089) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 6, 7, 4, 1) true)) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (1023) 1000)⟩, [53, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (11473) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 53, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (113587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 47, 14, 10, 48, 56, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (72657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [55, 26, 13, 7, 5, 54], ⟨areaIndex (0, 4, 6), true, ((mkRat (26913) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 52, 47, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (283927) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 58], ⟨areaIndex (0, 1, 6), true, ((mkRat (299587) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (165657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 62, 60, 2, 32], ⟨areaIndex (0, 5, 6), true, ((mkRat (30291) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 61, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (19377) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [63, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (331363) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 63, 14, 66, 65, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (1251) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (76791) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 5, 55], ⟨areaIndex (0, 4, 9), true, ((mkRat (423749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [65, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (570647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 68, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (122947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 65, 14, 61, 66, 63, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (152507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [70, 26, 13, 7, 5, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (108021) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 67, 65, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (142377) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (308947) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (338507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 75, 73, 2, 32], ⟨areaIndex (0, 5, 6), true, ((mkRat (6177) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 74, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (48483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [76, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (167567) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 76, 14, 79, 78, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (78753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (15477) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 5, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (212119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [78, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (285283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 81, 73], ⟨areaIndex (0, 5, 6), true, ((mkRat (123679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 78, 14, 74, 79, 76, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (38473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [83, 26, 13, 7, 5, 82], ⟨areaIndex (0, 4, 6), true, ((mkRat (27019) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 80, 78, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (284891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 84], ⟨areaIndex (0, 1, 6), true, ((mkRat (309679) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (84973) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 88, 86, 2, 32], ⟨areaIndex (0, 5, 6), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 87, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (4849) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [89, 1, 18, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (26913) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [89, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (335861) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 89, 14, 93, 91, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (157723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 5, 83], ⟨areaIndex (0, 4, 9), true, ((mkRat (424319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [91, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (71319) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 91, 94], ⟨areaIndex (3, 4, 7), true, ((mkRat (347703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 95, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (15469) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, false⟩, [32, 17, 11, 2, 5, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (275563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 91, 14, 87, 93, 89, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (154159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [97, 26, 13, 7, 5, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (216171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 94, 91, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (56983) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 99], ⟨areaIndex (0, 1, 6), true, ((mkRat (38719) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (340159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 104, 102, 2, 32], ⟨areaIndex (0, 5, 6), true, ((mkRat (1547) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 103, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (48491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [22, 100, 20, 98, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (7309) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [105, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (336001) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 17, 108, 2, 5, 15, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (6113) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 105, 14, 109, 107, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (31553) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 106], ⟨areaIndex (0, 1, 6), true, ((mkRat (968) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 5, 97], ⟨areaIndex (0, 4, 9), true, ((mkRat (424333) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [107, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (11411) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 107, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (347747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 112, 102], ⟨areaIndex (0, 5, 6), true, ((mkRat (123761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [36, 25, 116, 7, 0, 110], ⟨areaIndex (1, 3, 6), true, ((mkRat (25499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 107, 14, 103, 109, 105, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (15421) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [114, 26, 13, 7, 5, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (108087) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 111, 107, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (142459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (309761) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [21, 16, 117], ⟨areaIndex (1, 2, 3), true, ((mkRat (71999) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (34021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [11, 121, 119, 2, 32], ⟨areaIndex (0, 5, 6), true, ((mkRat (61881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [27, 120, 29, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (96983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [123, 1, 18, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (269263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [123, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (336027) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 123, 14, 127, 125, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (157773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [19, 2, 124], ⟨areaIndex (0, 1, 6), true, ((mkRat (154881) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [115, 5, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (489101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [125, 37, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (570549) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 125, 128], ⟨areaIndex (3, 4, 7), true, ((mkRat (86939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [32, 17, 11, 2, 129, 119], ⟨areaIndex (0, 5, 6), true, ((mkRat (123763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, false⟩, [32, 17, 11, 2, 5, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (137797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [36, 25, 133, 7, 5, 134], ⟨areaIndex (3, 4, 6), true, ((mkRat (36257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 125, 14, 120, 127, 123, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (7711) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, false⟩, [43, 128, 125, 24, 5, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (7123) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [19, 2, 133], ⟨areaIndex (0, 1, 6), true, ((mkRat (309763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (17011) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [139, 1, 18, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (67317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [139, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (336033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [27, 130, 30, 8, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (25779) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [142, 24, 31, 5, 14, 139, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (252467) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 128, 140, 14, 1, 125, 35], ⟨areaIndex (1, 7, 9), true, ((mkRat (168339) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 139, 14, 141, 125, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (78887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [132, 5, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (48911) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 125, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (347757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [32, 17, 11, 2, 14, 144, 145], ⟨areaIndex (5, 7, 9), true, ((mkRat (125971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 125, 14, 137, 141, 139, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (77111) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [38, 29, 143, 137, 0, 42], ⟨areaIndex (1, 3, 9), false, ((mkRat (22431) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [38, 29, 143, 137, 1, 140, 18], ⟨areaIndex (1, 4, 9), true, ((mkRat (79417) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 29, 149], ⟨areaIndex (3, 4, 8), true, ((mkRat (170111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [147, 0, 140, 8, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (44523) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [152, 1, 18, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (269269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [152, 1, 18, 5, 41], ⟨areaIndex (0, 4, 8), true, ((mkRat (168017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [30, 1, 18, 146, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (5379) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 145, 154, 14, 1, 125, 35], ⟨areaIndex (1, 7, 9), true, ((mkRat (8417) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 31, 152, 14, 155, 125, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (6311) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [24, 125, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (173879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [32, 17, 11, 2, 8, 153, 159], ⟨areaIndex (3, 5, 7), true, ((mkRat (113043) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [36, 25, 133, 7, 8, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (35293) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 8 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 9 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 122 (1, 2, 3) true, [((mkRat (-71999) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 152 (3, 4, 8) false, [((mkRat (-670111) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 30 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 156 (1, 4, 7) false, [((mkRat (-5379) 50000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 20 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 135 (3, 4, 6) true, [((mkRat (213743) 250000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 161 (3, 6, 7) false, [((mkRat (-35293) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 138 (0, 1, 6) false, [((mkRat (-309763) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 149 (4, 8, 9) false, [((mkRat (-77111) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 158 (4, 7, 9) false, [((mkRat (-6311) 40000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 25 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 157 (1, 7, 9) false, [((mkRat (-8417) 50000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 148 (5, 7, 9) false, [((mkRat (-125971) 1000000), []), (-1, [4, 9]), (1, [4, 13]), (1, [5, 8]), (-1, [5, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 19 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (797) 2000), (mkRat (2641) 5000)), ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 151, (mkRat (79417) 500000)⟩, ⟨.record 1, (mkRat (279) 1000)⟩, ⟨.record 137, (mkRat (7123) 25000)⟩, ⟨.record 150, (mkRat (22431) 50000)⟩, ⟨.record 0, (mkRat (705843) 1000000)⟩, ⟨.record 33, (mkRat (426209) 500000)⟩⟩, true, ⟨.record 131, (mkRat (570549) 1000000)⟩⟩, [((mkRat (-23657239) 25000000), [0]), ((mkRat (9480241) 6250000), [0, 12])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 31 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 21 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩],
    [⟨0, 2, false, ((mkRat (37357) 200000))⟩,
    ⟨0, 9, true, ((mkRat (155451) 200000))⟩,
    ⟨1, 11, true, ((mkRat (755287) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (705959) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (875543) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (131727) 200000))⟩,
    ⟨5, 10, true, ((mkRat (696517) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (924263) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (241919) 250000))⟩,
    ⟨7, 0, false, ((mkRat (219819) 250000))⟩,
    ⟨8, 4, true, ((mkRat (13221) 125000))⟩,
    ⟨9, 1, true, ((mkRat (113771) 250000))⟩,
    ⟨9, 5, false, ((mkRat (333419) 500000))⟩,
    ⟨10, 1, false, ((mkRat (383377) 500000))⟩,
    ⟨11, 6, false, ((mkRat (219359) 250000))⟩,
    ⟨12, 6, false, ((mkRat (809219) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (352293) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (740943) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (591191) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (416247) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (713533) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (462397) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (5183) 40000))⟩,
    ⟨19, 3, true, ((mkRat (11923) 40000))⟩,
    ⟨19, 4, false, ((mkRat (8527) 50000))⟩,
    ⟨19, 5, true, ((mkRat (251473) 500000))⟩,
    ⟨20, 13, false, ((mkRat (172489) 250000))⟩,
    ⟨21, 13, false, ((mkRat (343779) 500000))⟩,
    ⟨22, 6, true, ((mkRat (364287) 1000000))⟩,
    ⟨23, 8, true, ((mkRat (820997) 1000000))⟩,
    ⟨24, 12, true, ((mkRat (38991) 62500))⟩,
    ⟨25, 1, true, ((mkRat (248949) 500000))⟩,
    ⟨25, 2, true, ((mkRat (12129) 100000))⟩,
    ⟨0, 2, false, ((mkRat (91223) 500000))⟩,
    ⟨0, 9, true, ((mkRat (396789) 500000))⟩,
    ⟨2, 3, true, ((mkRat (158653) 500000))⟩,
    ⟨26, 8, true, ((mkRat (13168) 15625))⟩,
    ⟨26, 10, false, ((mkRat (10891) 12500))⟩,
    ⟨4, 10, true, ((mkRat (704489) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (832123) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (767839) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (959363) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (855399) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (108721) 1000000))⟩,
    ⟨9, 0, true, ((mkRat (727373) 1000000))⟩,
    ⟨9, 1, true, ((mkRat (527729) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (612819) 1000000))⟩,
    ⟨10, 1, false, ((mkRat (729561) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (4007) 5000))⟩,
    ⟨27, 8, true, ((mkRat (438119) 500000))⟩,
    ⟨15, 12, true, ((mkRat (665887) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (44747) 100000))⟩,
    ⟨16, 13, false, ((mkRat (683177) 1000000))⟩,
    ⟨28, 12, false, ((mkRat (423191) 500000))⟩,
    ⟨17, 7, false, ((mkRat (400171) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (4287) 31250))⟩,
    ⟨19, 3, true, ((mkRat (20573) 62500))⟩,
    ⟨19, 4, false, ((mkRat (149191) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (255209) 500000))⟩,
    ⟨20, 13, false, ((mkRat (16789) 25000))⟩,
    ⟨21, 13, false, ((mkRat (131893) 200000))⟩,
    ⟨22, 6, true, ((mkRat (82609) 200000))⟩,
    ⟨29, 3, false, ((mkRat (383183) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (127473) 1000000))⟩,
    ⟨0, 2, false, ((mkRat (2463) 15625))⟩,
    ⟨0, 9, true, ((mkRat (12589) 15625))⟩,
    ⟨2, 0, true, ((mkRat (728111) 1000000))⟩,
    ⟨26, 8, true, ((mkRat (457571) 500000))⟩,
    ⟨26, 10, false, ((mkRat (43401) 50000))⟩,
    ⟨5, 9, false, ((mkRat (827411) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (807799) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (980031) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (83961) 100000))⟩,
    ⟨8, 4, true, ((mkRat (22153) 200000))⟩,
    ⟨9, 0, true, ((mkRat (30083) 40000))⟩,
    ⟨9, 1, true, ((mkRat (565017) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (584663) 1000000))⟩,
    ⟨10, 1, false, ((mkRat (6749) 10000))⟩,
    ⟨30, 7, true, ((mkRat (19841) 125000))⟩,
    ⟨12, 6, false, ((mkRat (199577) 250000))⟩,
    ⟨27, 8, true, ((mkRat (92621) 100000))⟩,
    ⟨15, 12, true, ((mkRat (697571) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (58239) 125000))⟩,
    ⟨28, 12, false, ((mkRat (842221) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (390017) 500000))⟩,
    ⟨17, 7, false, ((mkRat (85731) 250000))⟩,
    ⟨19, 3, true, ((mkRat (348517) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (131033) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (531769) 1000000))⟩,
    ⟨31, 13, false, ((mkRat (162993) 250000))⟩,
    ⟨21, 13, false, ((mkRat (80991) 125000))⟩,
    ⟨22, 6, true, ((mkRat (480817) 1000000))⟩,
    ⟨29, 3, false, ((mkRat (94703) 250000))⟩],
    [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (348517) 1000000), (mkRat (94703) 250000)), ((mkRat (22153) 200000), (mkRat (131033) 1000000)), ((mkRat (531769) 1000000), (mkRat (584663) 1000000)), ((mkRat (480817) 1000000), (mkRat (390017) 500000)), ((mkRat (19841) 125000), (mkRat (85731) 250000)), ((mkRat (92621) 100000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (697571) 1000000), (mkRat (842221) 1000000)), ((mkRat (58239) 125000), (mkRat (80991) 125000))]⟩⟩

def bittt_node_rmppppppmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-5205484677) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-21932079607) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-14129003077) 31250000000)),
    .box (0, 5, 7) false ((mkRat (-384111619927) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-298529466431) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-11441867339) 40000000000)),
    .box (0, 6, 8) true ((mkRat (-173550674847) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-121226742141) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-2651954409) 8000000000)),
    .box (1, 3, 5) false ((mkRat (-42784263067) 500000000000)),
    .box (1, 3, 6) false ((mkRat (19514949117) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-51015037719) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-2746498153) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-32199599717) 200000000000)),
    .box (1, 5, 8) true ((mkRat (-10030299533) 62500000000)),
    .box (1, 5, 9) true ((mkRat (-79284959873) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-404741636067) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-440116888701) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-27488301987) 500000000000)),
    .box (1, 7, 9) false ((mkRat (-133866447461) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-243145337329) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-614808921) 2000000000)),
    .box (2, 4, 9) false ((mkRat (-627429501) 3906250000)),
    .box (2, 5, 6) false ((mkRat (27146227853) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-541730413281) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-277210857431) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-265449896703) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (15269371457) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-453786556883) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-316280903301) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-138738588461) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-72643255371) 500000000000)),
    .box (3, 6, 9) false ((mkRat (-1857288519) 200000000000)),
    .box (4, 5, 6) true ((mkRat (-49463150471) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-270118572957) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-219628454871) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-7043076219) 25000000000)),
    .box (4, 6, 9) true ((mkRat (1209741713) 250000000000)),
    .box (5, 6, 7) true ((mkRat (-245980482333) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (-142299375339) 500000000000)),
    .box (5, 6, 9) true ((mkRat (-59884811831) 1000000000000)),
    .box (5, 7, 9) false ((mkRat (-54251716973) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-168349784023) 1000000000000)),
    .capacity ⟨(0, 2, 7), [9], 6, ((2, 6, 7), true)⟩ true ((mkRat (5584196839) 10000000000)),
    .capacity ⟨(2, 3, 9), [], 6, ((2, 6, 9), false)⟩ true ((mkRat (132470304591) 500000000000)),
    .capacity ⟨(2, 7, 8), [], 9, ((2, 8, 9), true)⟩ true ((mkRat (3740226777) 15625000000)),
    .capacity ⟨(6, 7, 8), [], 2, ((2, 6, 8), true)⟩ true ((mkRat (1126136151) 5000000000)),
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 4, 6), false)],
   .plucker ⟨2, 0, 6, 7, 9⟩⟩

def bittt_node_rmppppppmStage0Input : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmppppppmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppppmStage0SignData1 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 0).take 8
def bittt_node_rmppppppmStage0Facts1 : List SFact := bittt_node_rmppppppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts0
theorem bittt_node_rmppppppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts0 bittt_node_rmppppppmStage0SignData1 = some bittt_node_rmppppppmStage0Facts1 := by
  decide +kernel

def bittt_node_rmppppppmStage0SignData2 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 8).take 8
def bittt_node_rmppppppmStage0Facts2 : List SFact := bittt_node_rmppppppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts1
theorem bittt_node_rmppppppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts1 bittt_node_rmppppppmStage0SignData2 = some bittt_node_rmppppppmStage0Facts2 := by
  decide +kernel

def bittt_node_rmppppppmStage0SignData3 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 16).take 8
def bittt_node_rmppppppmStage0Facts3 : List SFact := bittt_node_rmppppppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts2
theorem bittt_node_rmppppppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts2 bittt_node_rmppppppmStage0SignData3 = some bittt_node_rmppppppmStage0Facts3 := by
  decide +kernel

def bittt_node_rmppppppmStage0SignData4 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 24).take 8
def bittt_node_rmppppppmStage0Facts4 : List SFact := bittt_node_rmppppppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts3
theorem bittt_node_rmppppppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts3 bittt_node_rmppppppmStage0SignData4 = some bittt_node_rmppppppmStage0Facts4 := by
  decide +kernel

def bittt_node_rmppppppmStage0SignData5 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 32).take 8
def bittt_node_rmppppppmStage0Facts5 : List SFact := bittt_node_rmppppppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts4
theorem bittt_node_rmppppppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts4 bittt_node_rmppppppmStage0SignData5 = some bittt_node_rmppppppmStage0Facts5 := by
  decide +kernel

def bittt_node_rmppppppmStage0SignData6 : List SignStep := (bittt_node_rmppppppmStage0.signs.drop 40).take 2
def bittt_node_rmppppppmStage0Facts6 : List SFact := bittt_node_rmppppppmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmStage0Facts5
theorem bittt_node_rmppppppmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts5 bittt_node_rmppppppmStage0SignData6 = some bittt_node_rmppppppmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts0 bittt_node_rmppppppmStage0.signs = some bittt_node_rmppppppmStage0Facts6 := by
  let chunks := bittt_node_rmppppppmStage0SignData1 ++ (bittt_node_rmppppppmStage0SignData2 ++ (bittt_node_rmppppppmStage0SignData3 ++ (bittt_node_rmppppppmStage0SignData4 ++ (bittt_node_rmppppppmStage0SignData5 ++ (bittt_node_rmppppppmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmppppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts0 steps = some bittt_node_rmppppppmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppppmStage0Signs1_checked (replaySigns_compose bittt_node_rmppppppmStage0Signs2_checked (replaySigns_compose bittt_node_rmppppppmStage0Signs3_checked (replaySigns_compose bittt_node_rmppppppmStage0Signs4_checked (replaySigns_compose bittt_node_rmppppppmStage0Signs5_checked (bittt_node_rmppppppmStage0Signs6_checked))))))

theorem bittt_node_rmppppppmStage0Seeds0_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds1_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds2_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds3_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds4_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds5_checked :
    (listSlice bittt_node_rmppppppmStage0.area.seeds (40,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Seeds_checked : bittt_node_rmppppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppmStage0Seeds0_checked, bittt_node_rmppppppmStage0Seeds1_checked, bittt_node_rmppppppmStage0Seeds2_checked, bittt_node_rmppppppmStage0Seeds3_checked, bittt_node_rmppppppmStage0Seeds4_checked, bittt_node_rmppppppmStage0Seeds5_checked]

def bittt_node_rmppppppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (17627487801) 100000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨19, false, ((mkRat (426209) 500000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37753187) 50000000))⟩,
    ⟨37, false, ((mkRat (19013286449) 25000000000))⟩,
    ⟨38, false, ((mkRat (46935643689) 50000000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨134, false, ((mkRat (532080703761) 1000000000000))⟩,
    ⟨138, false, ((mkRat (820517147337) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨357, false, ((mkRat (671150069) 1000000000))⟩,
    ⟨12, true, ((mkRat (181137) 500000))⟩,
    ⟨39, false, ((mkRat (143633) 250000))⟩,
    ⟨379, true, ((mkRat (24099) 250000))⟩,
    ⟨48, true, ((mkRat (75983) 250000))⟩,
    ⟨78, true, ((mkRat (25329) 125000))⟩,
    ⟨489, true, ((mkRat (58089) 500000))⟩,
    ⟨56, true, ((mkRat (14141) 125000))⟩,
    ⟨479, true, ((mkRat (148203) 1000000))⟩,
    ⟨16, true, ((mkRat (37391) 125000))⟩,
    ⟨49, true, ((mkRat (420353) 1000000))⟩,
    ⟨39, false, ((mkRat (8924) 15625))⟩,
    ⟨348, true, ((mkRat (151089) 500000))⟩,
    ⟨46, true, ((mkRat (11473) 62500))⟩,
    ⟨56, true, ((mkRat (113587) 1000000))⟩,
    ⟨489, true, ((mkRat (72657) 500000))⟩,
    ⟨46, true, ((mkRat (26913) 125000))⟩,
    ⟨39, true, ((mkRat (283927) 1000000))⟩,
    ⟨16, true, ((mkRat (299587) 1000000))⟩,
    ⟨348, true, ((mkRat (165657) 500000))⟩,
    ⟨56, true, ((mkRat (30291) 250000))⟩,
    ⟨379, true, ((mkRat (19377) 200000))⟩,
    ⟨48, true, ((mkRat (331363) 1000000))⟩,
    ⟨479, true, ((mkRat (1251) 8000))⟩,
    ⟨16, true, ((mkRat (76791) 250000))⟩,
    ⟨49, true, ((mkRat (423749) 1000000))⟩,
    ⟨39, false, ((mkRat (570647) 1000000))⟩,
    ⟨56, true, ((mkRat (122947) 1000000))⟩,
    ⟨489, true, ((mkRat (152507) 1000000))⟩,
    ⟨46, true, ((mkRat (108021) 500000))⟩,
    ⟨39, true, ((mkRat (142377) 500000))⟩,
    ⟨16, true, ((mkRat (308947) 1000000))⟩,
    ⟨348, true, ((mkRat (338507) 1000000))⟩,
    ⟨56, true, ((mkRat (6177) 50000))⟩,
    ⟨379, true, ((mkRat (48483) 500000))⟩,
    ⟨48, true, ((mkRat (167567) 500000))⟩,
    ⟨479, true, ((mkRat (78753) 500000))⟩,
    ⟨16, true, ((mkRat (15477) 50000))⟩,
    ⟨49, true, ((mkRat (212119) 500000))⟩,
    ⟨39, false, ((mkRat (285283) 500000))⟩,
    ⟨56, true, ((mkRat (123679) 1000000))⟩,
    ⟨489, true, ((mkRat (38473) 250000))⟩,
    ⟨46, true, ((mkRat (27019) 125000))⟩,
    ⟨39, true, ((mkRat (284891) 1000000))⟩,
    ⟨16, true, ((mkRat (309679) 1000000))⟩,
    ⟨348, true, ((mkRat (84973) 250000))⟩,
    ⟨56, true, ((mkRat (61869) 500000))⟩,
    ⟨379, true, ((mkRat (4849) 50000))⟩,
    ⟨134, true, ((mkRat (26913) 100000))⟩,
    ⟨48, true, ((mkRat (335861) 1000000))⟩,
    ⟨479, true, ((mkRat (157723) 1000000))⟩,
    ⟨16, true, ((mkRat (154869) 500000))⟩,
    ⟨49, true, ((mkRat (424319) 1000000))⟩,
    ⟨39, false, ((mkRat (71319) 125000))⟩,
    ⟨347, true, ((mkRat (347703) 1000000))⟩,
    ⟨56, true, ((mkRat (15469) 125000))⟩,
    ⟨345, true, ((mkRat (275563) 1000000))⟩,
    ⟨489, true, ((mkRat (154159) 1000000))⟩,
    ⟨46, true, ((mkRat (216171) 1000000))⟩,
    ⟨39, true, ((mkRat (56983) 200000))⟩,
    ⟨16, true, ((mkRat (38719) 125000))⟩,
    ⟨348, true, ((mkRat (340159) 1000000))⟩,
    ⟨56, true, ((mkRat (1547) 12500))⟩,
    ⟨379, true, ((mkRat (48491) 500000))⟩,
    ⟨234, true, ((mkRat (7309) 40000))⟩,
    ⟨48, true, ((mkRat (336001) 1000000))⟩,
    ⟨135, true, ((mkRat (6113) 50000))⟩,
    ⟨479, true, ((mkRat (31553) 200000))⟩,
    ⟨16, true, ((mkRat (968) 3125))⟩,
    ⟨49, true, ((mkRat (424333) 1000000))⟩,
    ⟨39, false, ((mkRat (11411) 20000))⟩,
    ⟨347, true, ((mkRat (347747) 1000000))⟩,
    ⟨56, true, ((mkRat (123761) 1000000))⟩,
    ⟨136, true, ((mkRat (25499) 250000))⟩,
    ⟨489, true, ((mkRat (15421) 100000))⟩,
    ⟨46, true, ((mkRat (108087) 500000))⟩,
    ⟨39, true, ((mkRat (142459) 500000))⟩,
    ⟨16, true, ((mkRat (309761) 1000000))⟩,
    ⟨123, true, ((mkRat (71999) 250000))⟩,
    ⟨348, true, ((mkRat (34021) 100000))⟩,
    ⟨56, true, ((mkRat (61881) 500000))⟩,
    ⟨379, true, ((mkRat (96983) 1000000))⟩,
    ⟨134, true, ((mkRat (269263) 1000000))⟩,
    ⟨48, true, ((mkRat (336027) 1000000))⟩,
    ⟨479, true, ((mkRat (157773) 1000000))⟩,
    ⟨16, true, ((mkRat (154881) 500000))⟩,
    ⟨47, true, ((mkRat (489101) 1000000))⟩,
    ⟨39, false, ((mkRat (570549) 1000000))⟩,
    ⟨347, true, ((mkRat (86939) 250000))⟩,
    ⟨56, true, ((mkRat (123763) 1000000))⟩,
    ⟨345, true, ((mkRat (137797) 500000))⟩,
    ⟨346, true, ((mkRat (36257) 250000))⟩,
    ⟨489, true, ((mkRat (7711) 50000))⟩,
    ⟨39, true, ((mkRat (7123) 25000))⟩,
    ⟨16, true, ((mkRat (309763) 1000000))⟩,
    ⟨348, true, ((mkRat (17011) 50000))⟩,
    ⟨134, true, ((mkRat (67317) 250000))⟩,
    ⟨48, true, ((mkRat (336033) 1000000))⟩,
    ⟨78, true, ((mkRat (25779) 125000))⟩,
    ⟨89, true, ((mkRat (252467) 1000000))⟩,
    ⟨179, true, ((mkRat (168339) 1000000))⟩,
    ⟨479, true, ((mkRat (78887) 500000))⟩,
    ⟨47, true, ((mkRat (48911) 100000))⟩,
    ⟨347, true, ((mkRat (347757) 1000000))⟩,
    ⟨579, true, ((mkRat (125971) 1000000))⟩,
    ⟨489, true, ((mkRat (77111) 500000))⟩,
    ⟨139, false, ((mkRat (22431) 50000))⟩,
    ⟨149, true, ((mkRat (79417) 500000))⟩,
    ⟨348, true, ((mkRat (170111) 500000))⟩,
    ⟨137, true, ((mkRat (44523) 100000))⟩,
    ⟨134, true, ((mkRat (269269) 1000000))⟩,
    ⟨48, true, ((mkRat (168017) 500000))⟩,
    ⟨147, true, ((mkRat (5379) 50000))⟩,
    ⟨179, true, ((mkRat (8417) 50000))⟩,
    ⟨479, true, ((mkRat (6311) 40000))⟩,
    ⟨347, true, ((mkRat (173879) 500000))⟩,
    ⟨357, true, ((mkRat (113043) 250000))⟩,
    ⟨367, true, ((mkRat (35293) 250000))⟩]
theorem bittt_node_rmppppppmStage0Records_eq : bittt_node_rmppppppmStage0Records = bittt_node_rmppppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppppmStage0Area0_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area1_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area2_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area3_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area4_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area5_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area6_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area7_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area8_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area9_checked :
    bittt_node_rmppppppmStage0.area.checkSlice .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records (108,9) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Area_checked :
    bittt_node_rmppppppmStage0.area.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 9)] bittt_node_rmppppppmStage0Records_eq (by decide +kernel) bittt_node_rmppppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppmStage0Area0_checked, bittt_node_rmppppppmStage0Area1_checked, bittt_node_rmppppppmStage0Area2_checked, bittt_node_rmppppppmStage0Area3_checked, bittt_node_rmppppppmStage0Area4_checked, bittt_node_rmppppppmStage0Area5_checked, bittt_node_rmppppppmStage0Area6_checked, bittt_node_rmppppppmStage0Area7_checked, bittt_node_rmppppppmStage0Area8_checked, bittt_node_rmppppppmStage0Area9_checked]

theorem bittt_node_rmppppppmStage0Factors0_checked :
    (listSlice bittt_node_rmppppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Factors1_checked :
    (listSlice bittt_node_rmppppppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Factors2_checked :
    (listSlice bittt_node_rmppppppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Factors3_checked :
    (listSlice bittt_node_rmppppppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Factors_checked : bittt_node_rmppppppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppmStage0Factors0_checked, bittt_node_rmppppppmStage0Factors1_checked, bittt_node_rmppppppmStage0Factors2_checked, bittt_node_rmppppppmStage0Factors3_checked]

def bittt_node_rmppppppmStage0CutData1 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppppppmStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (875543) 1000000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (755287) 1000000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppmStage0Cut1_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0CutData1 = some bittt_node_rmppppppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData2 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppppppmStage0CutBox2 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (74921) 200000), (mkRat (875543) 1000000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppmStage0Cut2_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox1 bittt_node_rmppppppmStage0CutData2 = some bittt_node_rmppppppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData3 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppppppmStage0CutBox3 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (113771) 250000), (mkRat (383377) 500000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (333419) 500000)), ((mkRat (297411) 1000000), (mkRat (219359) 250000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppmStage0Cut3_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox2 bittt_node_rmppppppmStage0CutData3 = some bittt_node_rmppppppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData4 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppppppmStage0CutBox4 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (113771) 250000), (mkRat (383377) 500000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (333419) 500000)), ((mkRat (352293) 1000000), (mkRat (809219) 1000000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (591191) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (740943) 1000000))]
theorem bittt_node_rmppppppmStage0Cut4_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox3 bittt_node_rmppppppmStage0CutData4 = some bittt_node_rmppppppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData5 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppppppmStage0CutBox5 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (113771) 250000), (mkRat (383377) 500000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (11923) 40000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (8527) 50000)), ((mkRat (235281) 500000), (mkRat (333419) 500000)), ((mkRat (352293) 1000000), (mkRat (809219) 1000000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (591191) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (713533) 1000000))]
theorem bittt_node_rmppppppmStage0Cut5_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox4 bittt_node_rmppppppmStage0CutData5 = some bittt_node_rmppppppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData6 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppppppmStage0CutBox6 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (113771) 250000), (mkRat (383377) 500000)), ((mkRat (5191) 50000), (mkRat (37357) 200000)), ((mkRat (11923) 40000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (333419) 500000)), ((mkRat (364287) 1000000), (mkRat (809219) 1000000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (820997) 1000000), 1), ((mkRat (155451) 200000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (591191) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (343779) 500000))]
theorem bittt_node_rmppppppmStage0Cut6_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox5 bittt_node_rmppppppmStage0CutData6 = some bittt_node_rmppppppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData7 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppppppmStage0CutBox7 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (248949) 500000), (mkRat (383377) 500000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (11923) 40000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (333419) 500000)), ((mkRat (364287) 1000000), (mkRat (809219) 1000000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (820997) 1000000), 1), ((mkRat (396789) 500000), (mkRat (843787) 1000000)), ((mkRat (696517) 1000000), (mkRat (874319) 1000000)), ((mkRat (924263) 1000000), 1), ((mkRat (38991) 62500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (343779) 500000))]
theorem bittt_node_rmppppppmStage0Cut7_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox6 bittt_node_rmppppppmStage0CutData7 = some bittt_node_rmppppppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData8 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppppppmStage0CutBox8 : Box := [((mkRat (705959) 1000000), (mkRat (219819) 250000)), ((mkRat (248949) 500000), (mkRat (383377) 500000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (158653) 500000), (mkRat (395207) 1000000)), ((mkRat (13221) 125000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (333419) 500000)), ((mkRat (364287) 1000000), (mkRat (809219) 1000000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (13168) 15625), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (704489) 1000000), (mkRat (10891) 12500)), ((mkRat (924263) 1000000), 1), ((mkRat (38991) 62500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (343779) 500000))]
theorem bittt_node_rmppppppmStage0Cut8_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox7 bittt_node_rmppppppmStage0CutData8 = some bittt_node_rmppppppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData9 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppppppmStage0CutBox9 : Box := [((mkRat (727373) 1000000), (mkRat (855399) 1000000)), ((mkRat (248949) 500000), (mkRat (383377) 500000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (158653) 500000), (mkRat (395207) 1000000)), ((mkRat (108721) 1000000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (333419) 500000)), ((mkRat (364287) 1000000), (mkRat (809219) 1000000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (13168) 15625), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (767839) 1000000), (mkRat (10891) 12500)), ((mkRat (959363) 1000000), 1), ((mkRat (38991) 62500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (343779) 500000))]
theorem bittt_node_rmppppppmStage0Cut9_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox8 bittt_node_rmppppppmStage0CutData9 = some bittt_node_rmppppppmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData10 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppppppmStage0CutBox10 : Box := [((mkRat (727373) 1000000), (mkRat (855399) 1000000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (158653) 500000), (mkRat (395207) 1000000)), ((mkRat (108721) 1000000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (612819) 1000000)), ((mkRat (364287) 1000000), (mkRat (4007) 5000)), ((mkRat (5183) 40000), (mkRat (462397) 1000000)), ((mkRat (438119) 500000), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (767839) 1000000), (mkRat (10891) 12500)), ((mkRat (959363) 1000000), 1), ((mkRat (38991) 62500), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (343779) 500000))]
theorem bittt_node_rmppppppmStage0Cut10_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox9 bittt_node_rmppppppmStage0CutData10 = some bittt_node_rmppppppmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData11 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmppppppmStage0CutBox11 : Box := [((mkRat (727373) 1000000), (mkRat (855399) 1000000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (158653) 500000), (mkRat (395207) 1000000)), ((mkRat (108721) 1000000), (mkRat (8527) 50000)), ((mkRat (251473) 500000), (mkRat (612819) 1000000)), ((mkRat (364287) 1000000), (mkRat (4007) 5000)), ((mkRat (5183) 40000), (mkRat (400171) 1000000)), ((mkRat (438119) 500000), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (767839) 1000000), (mkRat (10891) 12500)), ((mkRat (959363) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (683177) 1000000))]
theorem bittt_node_rmppppppmStage0Cut11_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox10 bittt_node_rmppppppmStage0CutData11 = some bittt_node_rmppppppmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData12 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmppppppmStage0CutBox12 : Box := [((mkRat (727373) 1000000), (mkRat (855399) 1000000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (12129) 100000), (mkRat (91223) 500000)), ((mkRat (20573) 62500), (mkRat (395207) 1000000)), ((mkRat (108721) 1000000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (612819) 1000000)), ((mkRat (364287) 1000000), (mkRat (4007) 5000)), ((mkRat (4287) 31250), (mkRat (400171) 1000000)), ((mkRat (438119) 500000), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (767839) 1000000), (mkRat (10891) 12500)), ((mkRat (959363) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (16789) 25000))]
theorem bittt_node_rmppppppmStage0Cut12_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox11 bittt_node_rmppppppmStage0CutData12 = some bittt_node_rmppppppmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData13 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmppppppmStage0CutBox13 : Box := [((mkRat (727373) 1000000), (mkRat (855399) 1000000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (20573) 62500), (mkRat (383183) 1000000)), ((mkRat (108721) 1000000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (612819) 1000000)), ((mkRat (82609) 200000), (mkRat (4007) 5000)), ((mkRat (4287) 31250), (mkRat (400171) 1000000)), ((mkRat (438119) 500000), 1), ((mkRat (396789) 500000), (mkRat (832123) 1000000)), ((mkRat (767839) 1000000), (mkRat (10891) 12500)), ((mkRat (959363) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (131893) 200000))]
theorem bittt_node_rmppppppmStage0Cut13_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox12 bittt_node_rmppppppmStage0CutData13 = some bittt_node_rmppppppmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData14 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmppppppmStage0CutBox14 : Box := [((mkRat (728111) 1000000), (mkRat (855399) 1000000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (20573) 62500), (mkRat (383183) 1000000)), ((mkRat (108721) 1000000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (612819) 1000000)), ((mkRat (82609) 200000), (mkRat (4007) 5000)), ((mkRat (4287) 31250), (mkRat (400171) 1000000)), ((mkRat (457571) 500000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (767839) 1000000), (mkRat (43401) 50000)), ((mkRat (959363) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (131893) 200000))]
theorem bittt_node_rmppppppmStage0Cut14_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox13 bittt_node_rmppppppmStage0CutData14 = some bittt_node_rmppppppmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData15 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmppppppmStage0CutBox15 : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (527729) 1000000), (mkRat (729561) 1000000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (20573) 62500), (mkRat (383183) 1000000)), ((mkRat (22153) 200000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (612819) 1000000)), ((mkRat (82609) 200000), (mkRat (4007) 5000)), ((mkRat (4287) 31250), (mkRat (400171) 1000000)), ((mkRat (457571) 500000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (131893) 200000))]
theorem bittt_node_rmppppppmStage0Cut15_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox14 bittt_node_rmppppppmStage0CutData15 = some bittt_node_rmppppppmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData16 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmppppppmStage0CutBox16 : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (20573) 62500), (mkRat (383183) 1000000)), ((mkRat (22153) 200000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (584663) 1000000)), ((mkRat (82609) 200000), (mkRat (199577) 250000)), ((mkRat (19841) 125000), (mkRat (400171) 1000000)), ((mkRat (457571) 500000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (665887) 1000000), (mkRat (423191) 500000)), ((mkRat (44747) 100000), (mkRat (131893) 200000))]
theorem bittt_node_rmppppppmStage0Cut16_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox15 bittt_node_rmppppppmStage0CutData16 = some bittt_node_rmppppppmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData17 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmppppppmStage0CutBox17 : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (20573) 62500), (mkRat (383183) 1000000)), ((mkRat (22153) 200000), (mkRat (149191) 1000000)), ((mkRat (255209) 500000), (mkRat (584663) 1000000)), ((mkRat (82609) 200000), (mkRat (390017) 500000)), ((mkRat (19841) 125000), (mkRat (400171) 1000000)), ((mkRat (92621) 100000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (697571) 1000000), (mkRat (842221) 1000000)), ((mkRat (58239) 125000), (mkRat (131893) 200000))]
theorem bittt_node_rmppppppmStage0Cut17_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox16 bittt_node_rmppppppmStage0CutData17 = some bittt_node_rmppppppmStage0CutBox17 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData18 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmppppppmStage0CutBox18 : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (348517) 1000000), (mkRat (383183) 1000000)), ((mkRat (22153) 200000), (mkRat (131033) 1000000)), ((mkRat (531769) 1000000), (mkRat (584663) 1000000)), ((mkRat (82609) 200000), (mkRat (390017) 500000)), ((mkRat (19841) 125000), (mkRat (85731) 250000)), ((mkRat (92621) 100000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (697571) 1000000), (mkRat (842221) 1000000)), ((mkRat (58239) 125000), (mkRat (162993) 250000))]
theorem bittt_node_rmppppppmStage0Cut18_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox17 bittt_node_rmppppppmStage0CutData18 = some bittt_node_rmppppppmStage0CutBox18 := by
  decide +kernel

def bittt_node_rmppppppmStage0CutData19 : List Cut := (bittt_node_rmppppppmStage0.coordinate.updates.drop 90).take 3
def bittt_node_rmppppppmStage0CutBox19 : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (348517) 1000000), (mkRat (94703) 250000)), ((mkRat (22153) 200000), (mkRat (131033) 1000000)), ((mkRat (531769) 1000000), (mkRat (584663) 1000000)), ((mkRat (480817) 1000000), (mkRat (390017) 500000)), ((mkRat (19841) 125000), (mkRat (85731) 250000)), ((mkRat (92621) 100000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (697571) 1000000), (mkRat (842221) 1000000)), ((mkRat (58239) 125000), (mkRat (80991) 125000))]
theorem bittt_node_rmppppppmStage0Cut19_checked : fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0CutBox18 bittt_node_rmppppppmStage0CutData19 = some bittt_node_rmppppppmStage0CutBox19 := by
  decide +kernel

theorem bittt_node_rmppppppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0.coordinate.updates = some bittt_node_rmppppppmStage0.coordinate.final := by
  let chunks := bittt_node_rmppppppmStage0CutData1 ++ (bittt_node_rmppppppmStage0CutData2 ++ (bittt_node_rmppppppmStage0CutData3 ++ (bittt_node_rmppppppmStage0CutData4 ++ (bittt_node_rmppppppmStage0CutData5 ++ (bittt_node_rmppppppmStage0CutData6 ++ (bittt_node_rmppppppmStage0CutData7 ++ (bittt_node_rmppppppmStage0CutData8 ++ (bittt_node_rmppppppmStage0CutData9 ++ (bittt_node_rmppppppmStage0CutData10 ++ (bittt_node_rmppppppmStage0CutData11 ++ (bittt_node_rmppppppmStage0CutData12 ++ (bittt_node_rmppppppmStage0CutData13 ++ (bittt_node_rmppppppmStage0CutData14 ++ (bittt_node_rmppppppmStage0CutData15 ++ (bittt_node_rmppppppmStage0CutData16 ++ (bittt_node_rmppppppmStage0CutData17 ++ (bittt_node_rmppppppmStage0CutData18 ++ (bittt_node_rmppppppmStage0CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmppppppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppppmStage0CutBox19 = bittt_node_rmppppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0Input updates = some bittt_node_rmppppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut16_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut17_checked (fastRefineBox_compose bittt_node_rmppppppmStage0Cut18_checked (bittt_node_rmppppppmStage0Cut19_checked))))))))))))))))))))

theorem bittt_node_rmppppppmStage0Coordinate_checked :
    bittt_node_rmppppppmStage0.coordinate.check .bittt bittt_node_rmppppppmStage0Input bittt_node_rmppppppmStage0Facts6 bittt_node_rmppppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppppmStage0Factors_checked bittt_node_rmppppppmStage0Cuts_checked

theorem bittt_node_rmppppppmStage0_checked : bittt_node_rmppppppmStage0.check .bittt bittt_node_rmppppppmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppppmStage0Signs_checked bittt_node_rmppppppmStage0Area_checked (bittt_node_rmppppppmStage0Records_eq ▸ bittt_node_rmppppppmStage0Coordinate_checked)

def bittt_node_rmppppppmEndInput : Box := [((mkRat (30083) 40000), (mkRat (83961) 100000)), ((mkRat (565017) 1000000), (mkRat (6749) 10000)), ((mkRat (127473) 1000000), (mkRat (2463) 15625)), ((mkRat (348517) 1000000), (mkRat (94703) 250000)), ((mkRat (22153) 200000), (mkRat (131033) 1000000)), ((mkRat (531769) 1000000), (mkRat (584663) 1000000)), ((mkRat (480817) 1000000), (mkRat (390017) 500000)), ((mkRat (19841) 125000), (mkRat (85731) 250000)), ((mkRat (92621) 100000), 1), ((mkRat (12589) 15625), (mkRat (827411) 1000000)), ((mkRat (807799) 1000000), (mkRat (43401) 50000)), ((mkRat (980031) 1000000), 1), ((mkRat (697571) 1000000), (mkRat (842221) 1000000)), ((mkRat (58239) 125000), (mkRat (80991) 125000))]

def bittt_node_rmppppppmEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmppppppmEndSignData1 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 0).take 8
def bittt_node_rmppppppmEndFacts1 : List SFact := bittt_node_rmppppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts0
theorem bittt_node_rmppppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts0 bittt_node_rmppppppmEndSignData1 = some bittt_node_rmppppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmppppppmEndSignData2 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 8).take 8
def bittt_node_rmppppppmEndFacts2 : List SFact := bittt_node_rmppppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts1
theorem bittt_node_rmppppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts1 bittt_node_rmppppppmEndSignData2 = some bittt_node_rmppppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmppppppmEndSignData3 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 16).take 8
def bittt_node_rmppppppmEndFacts3 : List SFact := bittt_node_rmppppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts2
theorem bittt_node_rmppppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts2 bittt_node_rmppppppmEndSignData3 = some bittt_node_rmppppppmEndFacts3 := by
  decide +kernel

def bittt_node_rmppppppmEndSignData4 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 24).take 8
def bittt_node_rmppppppmEndFacts4 : List SFact := bittt_node_rmppppppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts3
theorem bittt_node_rmppppppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts3 bittt_node_rmppppppmEndSignData4 = some bittt_node_rmppppppmEndFacts4 := by
  decide +kernel

def bittt_node_rmppppppmEndSignData5 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 32).take 8
def bittt_node_rmppppppmEndFacts5 : List SFact := bittt_node_rmppppppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts4
theorem bittt_node_rmppppppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts4 bittt_node_rmppppppmEndSignData5 = some bittt_node_rmppppppmEndFacts5 := by
  decide +kernel

def bittt_node_rmppppppmEndSignData6 : List SignStep := (bittt_node_rmppppppmEnd.signs.drop 40).take 8
def bittt_node_rmppppppmEndFacts6 : List SFact := bittt_node_rmppppppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppmEndFacts5
theorem bittt_node_rmppppppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts5 bittt_node_rmppppppmEndSignData6 = some bittt_node_rmppppppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmppppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts0 bittt_node_rmppppppmEnd.signs = some bittt_node_rmppppppmEndFacts6 := by
  let chunks := bittt_node_rmppppppmEndSignData1 ++ (bittt_node_rmppppppmEndSignData2 ++ (bittt_node_rmppppppmEndSignData3 ++ (bittt_node_rmppppppmEndSignData4 ++ (bittt_node_rmppppppmEndSignData5 ++ (bittt_node_rmppppppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmppppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppppmEndInput bittt_node_rmppppppmEndFacts0 steps = some bittt_node_rmppppppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmppppppmEndSigns1_checked (replaySigns_compose bittt_node_rmppppppmEndSigns2_checked (replaySigns_compose bittt_node_rmppppppmEndSigns3_checked (replaySigns_compose bittt_node_rmppppppmEndSigns4_checked (replaySigns_compose bittt_node_rmppppppmEndSigns5_checked (bittt_node_rmppppppmEndSigns6_checked))))))

theorem bittt_node_rmppppppmEnd_checked : bittt_node_rmppppppmEnd.check .bittt bittt_node_rmppppppmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rmppppppmEndSigns_checked
  decide +kernel

def bittt_node_rmppppppm : Branch :=
  .refine bittt_node_rmppppppmStage0 (.geometry bittt_node_rmppppppmEnd)

theorem bittt_node_rmppppppm_checked : bittt_node_rmppppppm.check .bittt [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmppppppmStage0.check .bittt bittt_node_rmppppppmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmppppppmEnd.check .bittt bittt_node_rmppppppmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmppppppmStage0_checked, bittt_node_rmppppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
