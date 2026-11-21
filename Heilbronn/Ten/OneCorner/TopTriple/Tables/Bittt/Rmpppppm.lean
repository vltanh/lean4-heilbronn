module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppmEnd : AreaLeaf :=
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
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243808167083) 1000000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (283015515123) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (416673945603) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (102288927451) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (874319) 1000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (426209) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (19013286449) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46935643689) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (3681491) 5000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (306576820271) 500000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (192749645283) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532080703761) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (26675649071) 50000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (671150069) 1000000000))),
    (.cap (5, 8, 9) false .box, ((mkRat (450981143019) 1000000000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [35, 21, 15], ⟨areaIndex (0, 1, 6), false, ((mkRat (333209) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [37, 24, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (97133) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [37, 27, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (97133) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 22, 28], ⟨areaIndex (4, 8, 9), false, ((mkRat (347513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [6, 5, 51, 33, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (472357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [3, 15, 5, 14, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (37997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [8, 11, 7, 12, 36], ⟨areaIndex (0, 5, 7), true, ((mkRat (134207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [8, 15, 10, 14, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (216777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 5, 6, 7, 9⟩), [55, 15, 13, 14, 42], ⟨areaIndex (0, 5, 6), true, ((mkRat (132061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [17, 2, 20, 0, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (2787) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [22, 8, 27, 6, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (76399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 9, 28, 6, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (76399) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 9, 28, 6, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (69547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 61, 28, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (24079) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [60, 1, 19, 6, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (14341) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [60, 1, 19, 6, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (178969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [30, 1, 19, 53, 39], ⟨areaIndex (1, 4, 9), true, ((mkRat (105233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [59, 19, 29, 63, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (23317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 12, 29, 8, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (25329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [22, 5, 65, 61, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (15927) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [60, 16, 28, 12, 22, 67, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (55549) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [63, 16, 59, 5, 66, 61, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (512781) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [63, 16, 59, 5, 66, 61, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (255119) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [58, 15, 23, 5, 20, 61, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (32873) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [14, 68, 16, 72, 15, 70, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (26349) 250000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 6 7), [56, 66, 24, 1, 14, 63, 37], ⟨areaIndex (1, 4, 6), true, ((mkRat (85327) 500000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 7 9), [62, 1, 16, 63, 61, 66, 37], ⟨areaIndex (1, 4, 9), true, ((mkRat (183197) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [22, 54, 71, 72, 61, 74, 36], ⟨areaIndex (1, 6, 9), true, ((mkRat (16437) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [67, 22, 31, 6, 16, 60, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (49037) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 28, 19, 61, 4, 22, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (136397) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [78, 57, 61, 20, 5, 23, 32], ⟨areaIndex (5, 6, 9), true, ((mkRat (54213) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 31, 60, 16, 64, 62, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (59903) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [20, 2, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (318061) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [76, 35, 15], ⟨areaIndex (0, 1, 6), false, ((mkRat (74381) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [59, 6, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (523349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 6, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (606353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 61, 77], ⟨areaIndex (0, 3, 8), true, ((mkRat (190871) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [57, 15, 79], ⟨areaIndex (0, 5, 9), true, ((mkRat (333487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 73], ⟨areaIndex (0, 7, 9), true, ((mkRat (72849) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [22, 62, 80], ⟨areaIndex (3, 4, 7), true, ((mkRat (6702) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 28, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (102049) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [62, 25, 73], ⟨areaIndex (3, 6, 7), true, ((mkRat (36839) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [32, 72, 56, 81, 6, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (105207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 72, 56, 81, 83, 66, 88], ⟨areaIndex (4, 6, 7), true, ((mkRat (141393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [32, 72, 56, 81, 64, 19, 89], ⟨areaIndex (4, 6, 8), true, ((mkRat (118399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 72, 56, 81, 84, 75, 22], ⟨areaIndex (4, 6, 9), true, ((mkRat (196929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [82, 20, 57, 2, 32, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (46759) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [82, 20, 57, 2, 5, 76], ⟨areaIndex (1, 5, 9), true, ((mkRat (67077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [82, 20, 57, 2, 6, 63, 91], ⟨areaIndex (3, 4, 5), true, ((mkRat (335441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [82, 20, 57, 2, 83, 66, 92], ⟨areaIndex (4, 5, 7), true, ((mkRat (206133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [82, 20, 57, 2, 64, 19, 93], ⟨areaIndex (4, 5, 8), true, ((mkRat (156881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [82, 20, 57, 2, 84, 75, 94], ⟨areaIndex (4, 5, 9), true, ((mkRat (125739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [95, 23, 57, 56, 5, 78, 96], ⟨areaIndex (1, 6, 9), true, ((mkRat (204143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [95, 23, 57, 56, 84, 22, 100], ⟨areaIndex (4, 6, 9), true, ((mkRat (202733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [37, 90, 14, 56, 6, 83], ⟨areaIndex (0, 4, 6), true, ((mkRat (259457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [37, 62, 87, 61, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (18641) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [37, 62, 87, 61, 1, 63, 66], ⟨areaIndex (1, 4, 9), true, ((mkRat (101189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 62, 87, 61, 64, 89, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (247319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [40, 102, 15, 103, 8, 88, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (151447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [40, 102, 15, 103, 67, 29, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (61593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 9, true⟩, [40, 102, 15, 103, 87, 80], ⟨areaIndex (6, 7, 9), true, ((mkRat (55249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 8, 9, true⟩, [40, 102, 15, 103, 77, 106], ⟨areaIndex (6, 8, 9), true, ((mkRat (139253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 0, 3, false⟩, [42, 109, 15, 14, 8, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (29317) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 0, 5, true⟩, [42, 109, 15, 14, 55, 86], ⟨areaIndex (0, 5, 6), true, ((mkRat (29041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 3, 4, true⟩, [42, 109, 15, 14, 36, 88, 22], ⟨areaIndex (3, 4, 6), false, ((mkRat (188303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 4, 5, false⟩, [42, 109, 15, 14, 11, 98, 100], ⟨areaIndex (4, 5, 6), true, ((mkRat (39631) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 106, 28, 22, 6, 85], ⟨areaIndex (0, 3, 9), true, ((mkRat (290301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [46, 106, 28, 22, 37, 83, 67], ⟨areaIndex (0, 7, 9), false, ((mkRat (92209) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [46, 106, 28, 22, 38, 64], ⟨areaIndex (0, 8, 9), false, ((mkRat (549053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, false⟩, [46, 106, 28, 22, 45, 29], ⟨areaIndex (4, 7, 9), false, ((mkRat (41413) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [72, 111, 81], ⟨areaIndex (0, 1, 3), true, ((mkRat (358481) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [20, 2, 112], ⟨areaIndex (0, 1, 6), true, ((mkRat (66241) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [35, 101, 15], ⟨areaIndex (0, 1, 6), false, ((mkRat (22211) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [37, 107, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (182319) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 115, 77], ⟨areaIndex (0, 3, 8), true, ((mkRat (775597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [14, 15, 109], ⟨areaIndex (0, 7, 9), true, ((mkRat (148249) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 28, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (433319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 110], ⟨areaIndex (3, 6, 8), true, ((mkRat (325253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 9⟩), [83, 5, 1, 124, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (605633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [8, 15, 115, 14, 116], ⟨areaIndex (0, 3, 6), true, ((mkRat (124093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [83, 15, 84, 14, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (17803) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [72, 2, 20, 119, 121], ⟨areaIndex (1, 3, 5), true, ((mkRat (18451) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [88, 119, 63, 8, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (521689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [97, 128, 23, 6, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (55847) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 123, 28, 6, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (73103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 133, 28, 8, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (3909) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 8, 9⟩), [22, 126, 132, 28, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (95637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [125, 1, 19, 6, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (61677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [125, 1, 19, 6, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (7697) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [88, 19, 29, 136, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (5141) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [23, 129, 114, 128, 113], ⟨areaIndex (0, 5, 6), true, ((mkRat (174809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [134, 127, 131, 124, 37], ⟨areaIndex (1, 7, 9), true, ((mkRat (70301) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [29, 124, 83, 31, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (115069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 8, 9⟩), [29, 140, 138, 31, 118], ⟨areaIndex (1, 7, 8), true, ((mkRat (57507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [22, 5, 105, 133, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (168029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [22, 77, 28, 84, 104], ⟨areaIndex (4, 8, 9), true, ((mkRat (249113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [28, 124, 133, 31, 117], ⟨areaIndex (3, 7, 9), true, ((mkRat (99751) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [29, 15, 31, 129, 144, 14, 118], ⟨areaIndex (0, 6, 8), true, ((mkRat (175993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [125, 124, 28, 83, 22, 141, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (26107) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [136, 124, 88, 5, 138, 133, 40], ⟨areaIndex (1, 3, 7), true, ((mkRat (72439) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [130, 15, 23, 5, 20, 133, 41], ⟨areaIndex (1, 3, 6), true, ((mkRat (86001) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [14, 143, 124, 149, 15, 148, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (120519) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 7 9), [145, 1, 124, 136, 133, 138, 37], ⟨areaIndex (1, 4, 9), true, ((mkRat (41247) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [125, 2, 137, 130, 123, 18, 36], ⟨areaIndex (1, 5, 8), true, ((mkRat (43571) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [141, 22, 31, 6, 124, 125, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (438143) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 7), [11, 107, 98, 128, 83, 23, 113], ⟨areaIndex (0, 5, 7), true, ((mkRat (339877) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 5 8), [11, 126, 99, 128, 137, 23, 113], ⟨areaIndex (0, 5, 8), true, ((mkRat (13937) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [136, 139, 6, 20, 1, 23, 32], ⟨areaIndex (4, 5, 6), true, ((mkRat (16373) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [22, 139, 84, 23, 133, 156, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (124119) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 31, 125, 124, 137, 145, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (267113) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [119, 147, 136, 153, 1, 28, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (89657) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [149, 128, 120], ⟨areaIndex (0, 1, 3), true, ((mkRat (751393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [20, 2, 139], ⟨areaIndex (0, 1, 6), true, ((mkRat (360809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [88, 6, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (285141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [125, 6, 38], ⟨areaIndex (0, 4, 8), true, ((mkRat (396491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 6, 104], ⟨areaIndex (0, 4, 9), true, ((mkRat (124413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [23, 128, 139], ⟨areaIndex (0, 3, 5), true, ((mkRat (103199) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [145, 37, 133], ⟨areaIndex (0, 7, 9), false, ((mkRat (368369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 133, 153], ⟨areaIndex (0, 3, 8), true, ((mkRat (164711) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [52, 40, 153], ⟨areaIndex (0, 4, 8), false, ((mkRat (645669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [139, 15, 157], ⟨areaIndex (0, 5, 9), true, ((mkRat (48991) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 150], ⟨areaIndex (0, 7, 9), true, ((mkRat (306519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [166, 14, 150], ⟨areaIndex (0, 6, 9), false, ((mkRat (3097) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [28, 143, 159], ⟨areaIndex (1, 3, 8), true, ((mkRat (619657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [22, 145, 158], ⟨areaIndex (3, 4, 7), true, ((mkRat (57483) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 28, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (44707) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [145, 135, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (315907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [32, 149, 128, 161, 6, 136], ⟨areaIndex (3, 4, 6), true, ((mkRat (115831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [32, 149, 128, 161, 162, 138, 173], ⟨areaIndex (4, 6, 7), true, ((mkRat (162029) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [32, 149, 128, 161, 163, 19, 174], ⟨areaIndex (4, 6, 8), true, ((mkRat (34119) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 149, 128, 161, 164, 151, 22], ⟨areaIndex (4, 6, 9), true, ((mkRat (212103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [33, 18, 11, 2, 167, 172, 174], ⟨areaIndex (3, 5, 8), true, ((mkRat (576277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [121, 20, 139, 2, 32, 122], ⟨areaIndex (0, 3, 5), false, ((mkRat (726103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [121, 20, 139, 2, 34, 146], ⟨areaIndex (0, 5, 8), false, ((mkRat (551973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 9, true⟩, [121, 20, 139, 2, 35, 171], ⟨areaIndex (0, 5, 9), false, ((mkRat (29641) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [121, 20, 139, 2, 6, 136, 176], ⟨areaIndex (3, 4, 5), true, ((mkRat (368067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [121, 20, 139, 2, 162, 138, 177], ⟨areaIndex (4, 5, 7), true, ((mkRat (235261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 8, true⟩, [121, 20, 139, 2, 163, 19, 178], ⟨areaIndex (4, 5, 8), true, ((mkRat (173969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [121, 20, 139, 2, 164, 151, 179], ⟨areaIndex (4, 5, 9), true, ((mkRat (138431) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 8, false⟩, [121, 20, 139, 2, 141, 142, 108], ⟨areaIndex (5, 7, 8), true, ((mkRat (8479) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 5, true⟩, [36, 176, 129, 128, 165, 11], ⟨areaIndex (0, 5, 6), true, ((mkRat (87567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [181, 23, 189, 128, 6, 184], ⟨areaIndex (3, 4, 6), true, ((mkRat (241321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [181, 23, 189, 128, 164, 22, 187], ⟨areaIndex (4, 6, 9), true, ((mkRat (27951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [37, 175, 14, 128, 6, 162], ⟨areaIndex (0, 4, 6), true, ((mkRat (148193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 4, true⟩, [37, 175, 14, 128, 1, 136, 138], ⟨areaIndex (1, 4, 6), true, ((mkRat (106511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [37, 145, 170, 133, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (177131) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 3, true⟩, [37, 145, 170, 133, 160, 44], ⟨areaIndex (1, 3, 9), false, ((mkRat (24613) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 145, 170, 133, 163, 174, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (275507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [37, 145, 170, 133, 155, 180, 188], ⟨areaIndex (5, 8, 9), true, ((mkRat (332011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [40, 191, 15, 192, 40], ⟨areaIndex (0, 4, 6), false, ((mkRat (419691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [40, 191, 15, 192, 167, 174, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (71917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 5, 8, false⟩, [40, 191, 15, 192, 182, 186, 48], ⟨areaIndex (5, 6, 8), false, ((mkRat (419629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 9, true⟩, [40, 191, 15, 192, 170, 158], ⟨areaIndex (6, 7, 9), true, ((mkRat (5073) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 8, 9, true⟩, [40, 191, 15, 192, 153, 196], ⟨areaIndex (6, 8, 9), true, ((mkRat (167859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 0, 3, false⟩, [166, 201, 15, 14, 8, 133], ⟨areaIndex (0, 3, 6), true, ((mkRat (249033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 0, 5, true⟩, [166, 201, 15, 14, 154, 169], ⟨areaIndex (0, 5, 6), true, ((mkRat (92377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 3, 4, true⟩, [166, 201, 15, 14, 36, 173, 22], ⟨areaIndex (3, 4, 6), false, ((mkRat (341153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 4, 5, false⟩, [166, 201, 15, 14, 11, 185, 187], ⟨areaIndex (4, 5, 6), true, ((mkRat (87667) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 196, 28, 22, 6, 167], ⟨areaIndex (0, 3, 9), true, ((mkRat (75193) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [46, 196, 28, 22, 37, 162, 141], ⟨areaIndex (0, 7, 9), false, ((mkRat (17793) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [46, 196, 28, 22, 38, 163], ⟨areaIndex (0, 8, 9), false, ((mkRat (542333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 7, false⟩, [46, 196, 28, 22, 44, 138, 142], ⟨areaIndex (1, 7, 9), false, ((mkRat (219769) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 5, true⟩, [46, 196, 28, 22, 184, 180], ⟨areaIndex (3, 5, 9), true, ((mkRat (82307) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [46, 196, 28, 22, 190, 199], ⟨areaIndex (3, 6, 9), true, ((mkRat (104747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [149, 203, 161], ⟨areaIndex (0, 1, 3), true, ((mkRat (195461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [20, 2, 204], ⟨areaIndex (0, 1, 6), true, ((mkRat (185377) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [145, 207, 170], ⟨areaIndex (0, 3, 7), true, ((mkRat (353521) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 207, 153], ⟨areaIndex (0, 3, 8), true, ((mkRat (166383) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [14, 15, 201], ⟨areaIndex (0, 7, 9), true, ((mkRat (12513) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [22, 28, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (461507) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [28, 211, 197], ⟨areaIndex (3, 5, 8), true, ((mkRat (4717) 8000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [145, 212, 201], ⟨areaIndex (3, 6, 7), true, ((mkRat (331323) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 212, 202], ⟨areaIndex (3, 6, 8), true, ((mkRat (182803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [215, 15, 207, 14, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (13169) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [162, 15, 164, 14, 208], ⟨areaIndex (0, 4, 6), true, ((mkRat (155803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [44, 36, 173, 213, 215], ⟨areaIndex (1, 3, 4), false, ((mkRat (507737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [184, 222, 23, 6, 181], ⟨areaIndex (3, 4, 6), true, ((mkRat (249023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 216, 28, 6, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (302229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [218, 1, 19, 6, 168], ⟨areaIndex (1, 3, 4), true, ((mkRat (164663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [218, 1, 19, 6, 224], ⟨areaIndex (0, 4, 8), true, ((mkRat (418791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [173, 19, 29, 227, 46], ⟨areaIndex (1, 4, 7), true, ((mkRat (4299) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 8⟩), [219, 20, 23, 152, 200], ⟨areaIndex (1, 3, 5), true, ((mkRat (1693) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [23, 223, 206, 222, 205], ⟨areaIndex (0, 5, 6), true, ((mkRat (55077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [29, 217, 162, 31, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (30987) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [28, 217, 226, 31, 209], ⟨areaIndex (3, 7, 9), true, ((mkRat (10547) 100000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 7), [44, 198, 227, 14, 229, 222, 173], ⟨areaIndex (0, 1, 6), false, ((mkRat (264967) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 4 7), [227, 14, 173, 214, 229, 222, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (160383) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [218, 217, 28, 162, 22, 232, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (144939) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [230, 15, 23, 5, 20, 226, 183], ⟨areaIndex (1, 3, 6), true, ((mkRat (36569) 200000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 7 9), [233, 1, 217, 227, 226, 229, 37], ⟨areaIndex (1, 4, 9), true, ((mkRat (228819) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [14, 22, 217, 225, 15, 173, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (66587) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [232, 22, 31, 6, 217, 218, 45], ⟨areaIndex (0, 8, 9), true, ((mkRat (471027) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [232, 22, 31, 6, 217, 218, 209], ⟨areaIndex (3, 4, 7), true, ((mkRat (463369) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [1, 221, 19, 222, 228, 237, 205], ⟨areaIndex (0, 1, 8), true, ((mkRat (148813) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 28, 19, 226, 242, 22, 195], ⟨areaIndex (0, 4, 8), true, ((mkRat (111133) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 31, 218, 217, 243, 233, 38], ⟨areaIndex (4, 7, 9), true, ((mkRat (293093) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 6), [227, 239, 193, 233, 237, 244, 210], ⟨areaIndex (3, 4, 6), true, ((mkRat (136411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [20, 2, 231], ⟨areaIndex (0, 1, 6), true, ((mkRat (101577) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [241, 6, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (604723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 6, 194], ⟨areaIndex (0, 4, 9), true, ((mkRat (640623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [220, 37, 14], ⟨areaIndex (0, 3, 6), false, ((mkRat (336209) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [233, 226, 217], ⟨areaIndex (0, 3, 7), true, ((mkRat (180131) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [233, 37, 226], ⟨areaIndex (0, 7, 9), false, ((mkRat (352833) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [28, 226, 240], ⟨areaIndex (0, 3, 8), true, ((mkRat (54141) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [118, 40, 217], ⟨areaIndex (0, 4, 7), false, ((mkRat (377389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [52, 40, 240], ⟨areaIndex (0, 4, 8), false, ((mkRat (122557) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 15, 239], ⟨areaIndex (0, 7, 9), true, ((mkRat (159587) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [22, 233, 244], ⟨areaIndex (3, 4, 7), true, ((mkRat (491563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 28, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (237939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [32, 237, 222, 246, 248, 238, 22], ⟨areaIndex (4, 6, 9), true, ((mkRat (114451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [234, 20, 231, 2, 32, 249], ⟨areaIndex (0, 3, 5), false, ((mkRat (44251) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [234, 20, 231, 2, 6, 227, 245], ⟨areaIndex (3, 4, 5), true, ((mkRat (101677) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [234, 20, 231, 2, 248, 238, 258], ⟨areaIndex (4, 5, 9), true, ((mkRat (150551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [259, 23, 231, 222, 248, 22, 261], ⟨areaIndex (4, 6, 9), true, ((mkRat (48469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [37, 233, 255, 226, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (20993) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [37, 233, 255, 226, 243, 257, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (302433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 1, false⟩, [40, 262, 15, 235, 33, 35], ⟨areaIndex (0, 1, 6), false, ((mkRat (102821) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 8, false⟩, [40, 262, 15, 235, 252, 257, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (395869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 9, true⟩, [40, 262, 15, 235, 255, 244], ⟨areaIndex (6, 7, 9), true, ((mkRat (17759) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 0, 3, false⟩, [251, 267, 15, 14, 250, 226], ⟨areaIndex (0, 3, 6), true, ((mkRat (134789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 7), 6, 3, 4, true⟩, [251, 267, 15, 14, 36, 256, 22], ⟨areaIndex (3, 4, 6), false, ((mkRat (305063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [46, 264, 28, 22, 6, 252], ⟨areaIndex (0, 3, 9), true, ((mkRat (61643) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, false⟩, [46, 264, 28, 22, 37, 247, 232], ⟨areaIndex (0, 7, 9), false, ((mkRat (346761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 6, true⟩, [46, 264, 28, 22, 245, 266], ⟨areaIndex (3, 6, 9), true, ((mkRat (116563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [237, 268, 246], ⟨areaIndex (0, 1, 3), true, ((mkRat (858731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [233, 270, 255], ⟨areaIndex (0, 3, 7), true, ((mkRat (732859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [28, 270, 240], ⟨areaIndex (0, 3, 8), true, ((mkRat (436121) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [233, 272, 267], ⟨areaIndex (3, 6, 7), true, ((mkRat (72821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [274, 15, 270, 14, 271], ⟨areaIndex (0, 3, 6), true, ((mkRat (69803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [237, 2, 20, 273, 265], ⟨areaIndex (1, 3, 5), true, ((mkRat (188417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [23, 273, 278, 277, 259], ⟨areaIndex (1, 3, 6), true, ((mkRat (1871) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [260, 277, 23, 6, 269], ⟨areaIndex (0, 3, 5), true, ((mkRat (647187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 7⟩), [256, 280, 260, 274, 47], ⟨areaIndex (0, 3, 4), true, ((mkRat (459057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [22, 275, 28, 281, 263], ⟨areaIndex (3, 4, 8), true, ((mkRat (49571) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [269, 44, 256, 279, 276], ⟨areaIndex (1, 3, 4), false, ((mkRat (367381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [283, 253, 256, 1, 281], ⟨areaIndex (1, 4, 7), false, ((mkRat (30529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [282, 1, 19, 281, 283], ⟨areaIndex (0, 4, 8), true, ((mkRat (608871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [283, 254, 19, 281, 1], ⟨areaIndex (3, 4, 8), false, ((mkRat (7826) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [284, 254, 29, 1, 19], ⟨areaIndex (0, 4, 7), false, ((mkRat (90849) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [256, 285, 29, 281, 287], ⟨areaIndex (3, 4, 8), true, ((mkRat (529289) 1000000))⟩⟩]⟩, .interval 288 286⟩

def bittt_node_rmpppppmEndInput : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmpppppmEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))

def bittt_node_rmpppppmEndSignData1 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 0).take 8
def bittt_node_rmpppppmEndFacts1 : List SFact := bittt_node_rmpppppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts0
theorem bittt_node_rmpppppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts0 bittt_node_rmpppppmEndSignData1 = some bittt_node_rmpppppmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppppmEndSignData2 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 8).take 8
def bittt_node_rmpppppmEndFacts2 : List SFact := bittt_node_rmpppppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts1
theorem bittt_node_rmpppppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts1 bittt_node_rmpppppmEndSignData2 = some bittt_node_rmpppppmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppppmEndSignData3 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 16).take 8
def bittt_node_rmpppppmEndFacts3 : List SFact := bittt_node_rmpppppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts2
theorem bittt_node_rmpppppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts2 bittt_node_rmpppppmEndSignData3 = some bittt_node_rmpppppmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppppmEndSignData4 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 24).take 8
def bittt_node_rmpppppmEndFacts4 : List SFact := bittt_node_rmpppppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts3
theorem bittt_node_rmpppppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts3 bittt_node_rmpppppmEndSignData4 = some bittt_node_rmpppppmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppppmEndSignData5 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 32).take 8
def bittt_node_rmpppppmEndFacts5 : List SFact := bittt_node_rmpppppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts4
theorem bittt_node_rmpppppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts4 bittt_node_rmpppppmEndSignData5 = some bittt_node_rmpppppmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppppmEndSignData6 : List SignStep := (bittt_node_rmpppppmEnd.signs.drop 40).take 6
def bittt_node_rmpppppmEndFacts6 : List SFact := bittt_node_rmpppppmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppmEndFacts5
theorem bittt_node_rmpppppmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts5 bittt_node_rmpppppmEndSignData6 = some bittt_node_rmpppppmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppppmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts0 bittt_node_rmpppppmEnd.signs = some bittt_node_rmpppppmEndFacts6 := by
  let chunks := bittt_node_rmpppppmEndSignData1 ++ (bittt_node_rmpppppmEndSignData2 ++ (bittt_node_rmpppppmEndSignData3 ++ (bittt_node_rmpppppmEndSignData4 ++ (bittt_node_rmpppppmEndSignData5 ++ (bittt_node_rmpppppmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts0 steps = some bittt_node_rmpppppmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppppmEndSigns1_checked (replaySigns_compose bittt_node_rmpppppmEndSigns2_checked (replaySigns_compose bittt_node_rmpppppmEndSigns3_checked (replaySigns_compose bittt_node_rmpppppmEndSigns4_checked (replaySigns_compose bittt_node_rmpppppmEndSigns5_checked (bittt_node_rmpppppmEndSigns6_checked))))))

theorem bittt_node_rmpppppmEndSeeds0_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds1_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds2_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds3_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds4_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds5_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds6_checked :
    (listSlice bittt_node_rmpppppmEnd.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndSeeds_checked : bittt_node_rmpppppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppmEndSeeds0_checked, bittt_node_rmpppppmEndSeeds1_checked, bittt_node_rmpppppmEndSeeds2_checked, bittt_node_rmpppppmEndSeeds3_checked, bittt_node_rmpppppmEndSeeds4_checked, bittt_node_rmpppppmEndSeeds5_checked, bittt_node_rmpppppmEndSeeds6_checked]

def bittt_node_rmpppppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (283015515123) 500000000000))⟩,
    ⟨18, true, ((mkRat (416673945603) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (102288927451) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨18, false, ((mkRat (874319) 1000000))⟩,
    ⟨19, false, ((mkRat (426209) 500000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨37, false, ((mkRat (19013286449) 25000000000))⟩,
    ⟨38, false, ((mkRat (46935643689) 50000000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨49, false, ((mkRat (3681491) 5000000))⟩,
    ⟨59, false, ((mkRat (306576820271) 500000000000))⟩,
    ⟨79, false, ((mkRat (192749645283) 500000000000))⟩,
    ⟨134, false, ((mkRat (532080703761) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨348, false, ((mkRat (26675649071) 50000000000))⟩,
    ⟨357, false, ((mkRat (671150069) 1000000000))⟩,
    ⟨589, false, ((mkRat (450981143019) 1000000000000))⟩,
    ⟨16, false, ((mkRat (333209) 500000))⟩,
    ⟨36, false, ((mkRat (97133) 250000))⟩,
    ⟨39, false, ((mkRat (97133) 250000))⟩,
    ⟨489, false, ((mkRat (347513) 1000000))⟩,
    ⟨49, true, ((mkRat (472357) 1000000))⟩,
    ⟨16, true, ((mkRat (37997) 125000))⟩,
    ⟨57, true, ((mkRat (134207) 500000))⟩,
    ⟨36, true, ((mkRat (216777) 1000000))⟩,
    ⟨56, true, ((mkRat (132061) 1000000))⟩,
    ⟨135, true, ((mkRat (2787) 25000))⟩,
    ⟨347, true, ((mkRat (76399) 200000))⟩,
    ⟨348, true, ((mkRat (76399) 200000))⟩,
    ⟨39, true, ((mkRat (69547) 250000))⟩,
    ⟨379, true, ((mkRat (24079) 250000))⟩,
    ⟨134, true, ((mkRat (14341) 50000))⟩,
    ⟨48, true, ((mkRat (178969) 500000))⟩,
    ⟨149, true, ((mkRat (105233) 1000000))⟩,
    ⟨147, true, ((mkRat (23317) 200000))⟩,
    ⟨78, true, ((mkRat (25329) 125000))⟩,
    ⟨139, true, ((mkRat (15927) 125000))⟩,
    ⟨489, true, ((mkRat (55549) 250000))⟩,
    ⟨137, true, ((mkRat (512781) 1000000))⟩,
    ⟨49, true, ((mkRat (255119) 500000))⟩,
    ⟨136, true, ((mkRat (32873) 200000))⟩,
    ⟨679, true, ((mkRat (26349) 250000))⟩,
    ⟨146, true, ((mkRat (85327) 500000))⟩,
    ⟨149, true, ((mkRat (183197) 1000000))⟩,
    ⟨169, true, ((mkRat (16437) 100000))⟩,
    ⟨89, true, ((mkRat (49037) 125000))⟩,
    ⟨139, true, ((mkRat (136397) 1000000))⟩,
    ⟨569, true, ((mkRat (54213) 500000))⟩,
    ⟨479, true, ((mkRat (59903) 250000))⟩,
    ⟨16, true, ((mkRat (318061) 1000000))⟩,
    ⟨16, false, ((mkRat (74381) 125000))⟩,
    ⟨47, true, ((mkRat (523349) 1000000))⟩,
    ⟨49, true, ((mkRat (606353) 1000000))⟩,
    ⟨38, true, ((mkRat (190871) 250000))⟩,
    ⟨59, true, ((mkRat (333487) 1000000))⟩,
    ⟨79, true, ((mkRat (72849) 250000))⟩,
    ⟨347, true, ((mkRat (6702) 15625))⟩,
    ⟨348, true, ((mkRat (102049) 250000))⟩,
    ⟨367, true, ((mkRat (36839) 125000))⟩,
    ⟨346, true, ((mkRat (105207) 500000))⟩,
    ⟨467, true, ((mkRat (141393) 500000))⟩,
    ⟨468, true, ((mkRat (118399) 500000))⟩,
    ⟨469, true, ((mkRat (196929) 1000000))⟩,
    ⟨35, false, ((mkRat (46759) 62500))⟩,
    ⟨159, true, ((mkRat (67077) 500000))⟩,
    ⟨345, true, ((mkRat (335441) 1000000))⟩,
    ⟨457, true, ((mkRat (206133) 1000000))⟩,
    ⟨458, true, ((mkRat (156881) 1000000))⟩,
    ⟨459, true, ((mkRat (125739) 500000))⟩,
    ⟨169, true, ((mkRat (204143) 1000000))⟩,
    ⟨469, true, ((mkRat (202733) 1000000))⟩,
    ⟨46, true, ((mkRat (259457) 1000000))⟩,
    ⟨39, false, ((mkRat (18641) 50000))⟩,
    ⟨149, true, ((mkRat (101189) 500000))⟩,
    ⟨489, true, ((mkRat (247319) 1000000))⟩,
    ⟨367, true, ((mkRat (151447) 500000))⟩,
    ⟨678, true, ((mkRat (61593) 500000))⟩,
    ⟨679, true, ((mkRat (55249) 500000))⟩,
    ⟨689, true, ((mkRat (139253) 1000000))⟩,
    ⟨36, true, ((mkRat (29317) 125000))⟩,
    ⟨56, true, ((mkRat (29041) 200000))⟩,
    ⟨346, false, ((mkRat (188303) 500000))⟩,
    ⟨456, true, ((mkRat (39631) 250000))⟩,
    ⟨39, true, ((mkRat (290301) 1000000))⟩,
    ⟨79, false, ((mkRat (92209) 250000))⟩,
    ⟨89, false, ((mkRat (549053) 1000000))⟩,
    ⟨479, false, ((mkRat (41413) 125000))⟩,
    ⟨13, true, ((mkRat (358481) 500000))⟩,
    ⟨16, true, ((mkRat (66241) 200000))⟩,
    ⟨16, false, ((mkRat (22211) 40000))⟩,
    ⟨36, false, ((mkRat (182319) 500000))⟩,
    ⟨38, true, ((mkRat (775597) 1000000))⟩,
    ⟨79, true, ((mkRat (148249) 500000))⟩,
    ⟨348, true, ((mkRat (433319) 1000000))⟩,
    ⟨368, true, ((mkRat (325253) 1000000))⟩,
    ⟨17, true, ((mkRat (605633) 1000000))⟩,
    ⟨36, true, ((mkRat (124093) 500000))⟩,
    ⟨46, true, ((mkRat (17803) 62500))⟩,
    ⟨135, true, ((mkRat (18451) 125000))⟩,
    ⟨137, true, ((mkRat (521689) 1000000))⟩,
    ⟨346, true, ((mkRat (55847) 250000))⟩,
    ⟨39, true, ((mkRat (73103) 250000))⟩,
    ⟨379, true, ((mkRat (3909) 40000))⟩,
    ⟨369, true, ((mkRat (95637) 1000000))⟩,
    ⟨134, true, ((mkRat (61677) 200000))⟩,
    ⟨48, true, ((mkRat (7697) 20000))⟩,
    ⟨147, true, ((mkRat (5141) 40000))⟩,
    ⟨56, true, ((mkRat (174809) 1000000))⟩,
    ⟨179, true, ((mkRat (70301) 250000))⟩,
    ⟨78, true, ((mkRat (115069) 500000))⟩,
    ⟨178, true, ((mkRat (57507) 500000))⟩,
    ⟨139, true, ((mkRat (168029) 1000000))⟩,
    ⟨489, true, ((mkRat (249113) 1000000))⟩,
    ⟨379, true, ((mkRat (99751) 1000000))⟩,
    ⟨68, true, ((mkRat (175993) 1000000))⟩,
    ⟨489, true, ((mkRat (26107) 100000))⟩,
    ⟨137, true, ((mkRat (72439) 125000))⟩,
    ⟨136, true, ((mkRat (86001) 500000))⟩,
    ⟨679, true, ((mkRat (120519) 1000000))⟩,
    ⟨149, true, ((mkRat (41247) 200000))⟩,
    ⟨158, true, ((mkRat (43571) 250000))⟩,
    ⟨89, true, ((mkRat (438143) 1000000))⟩,
    ⟨57, true, ((mkRat (339877) 1000000))⟩,
    ⟨58, true, ((mkRat (13937) 50000))⟩,
    ⟨456, true, ((mkRat (16373) 100000))⟩,
    ⟨569, true, ((mkRat (124119) 1000000))⟩,
    ⟨479, true, ((mkRat (267113) 1000000))⟩,
    ⟨189, true, ((mkRat (89657) 250000))⟩,
    ⟨13, true, ((mkRat (751393) 1000000))⟩,
    ⟨16, true, ((mkRat (360809) 1000000))⟩,
    ⟨47, true, ((mkRat (285141) 500000))⟩,
    ⟨48, true, ((mkRat (396491) 1000000))⟩,
    ⟨49, true, ((mkRat (124413) 200000))⟩,
    ⟨35, true, ((mkRat (103199) 200000))⟩,
    ⟨79, false, ((mkRat (368369) 1000000))⟩,
    ⟨38, true, ((mkRat (164711) 200000))⟩,
    ⟨48, false, ((mkRat (645669) 1000000))⟩,
    ⟨59, true, ((mkRat (48991) 125000))⟩,
    ⟨79, true, ((mkRat (306519) 1000000))⟩,
    ⟨69, false, ((mkRat (3097) 20000))⟩,
    ⟨138, true, ((mkRat (619657) 1000000))⟩,
    ⟨347, true, ((mkRat (57483) 125000))⟩,
    ⟨348, true, ((mkRat (44707) 100000))⟩,
    ⟨367, true, ((mkRat (315907) 1000000))⟩,
    ⟨346, true, ((mkRat (115831) 500000))⟩,
    ⟨467, true, ((mkRat (162029) 500000))⟩,
    ⟨468, true, ((mkRat (34119) 125000))⟩,
    ⟨469, true, ((mkRat (212103) 1000000))⟩,
    ⟨358, true, ((mkRat (576277) 1000000))⟩,
    ⟨35, false, ((mkRat (726103) 1000000))⟩,
    ⟨58, false, ((mkRat (551973) 1000000))⟩,
    ⟨59, false, ((mkRat (29641) 50000))⟩,
    ⟨345, true, ((mkRat (368067) 1000000))⟩,
    ⟨457, true, ((mkRat (235261) 1000000))⟩,
    ⟨458, true, ((mkRat (173969) 1000000))⟩,
    ⟨459, true, ((mkRat (138431) 500000))⟩,
    ⟨578, true, ((mkRat (8479) 62500))⟩,
    ⟨56, true, ((mkRat (87567) 500000))⟩,
    ⟨346, true, ((mkRat (241321) 1000000))⟩,
    ⟨469, true, ((mkRat (27951) 125000))⟩,
    ⟨46, true, ((mkRat (148193) 500000))⟩,
    ⟨146, true, ((mkRat (106511) 500000))⟩,
    ⟨39, false, ((mkRat (177131) 500000))⟩,
    ⟨139, false, ((mkRat (24613) 100000))⟩,
    ⟨489, true, ((mkRat (275507) 1000000))⟩,
    ⟨589, true, ((mkRat (332011) 1000000))⟩,
    ⟨46, false, ((mkRat (419691) 1000000))⟩,
    ⟨368, true, ((mkRat (71917) 200000))⟩,
    ⟨568, false, ((mkRat (419629) 1000000))⟩,
    ⟨679, true, ((mkRat (5073) 40000))⟩,
    ⟨689, true, ((mkRat (167859) 1000000))⟩,
    ⟨36, true, ((mkRat (249033) 1000000))⟩,
    ⟨56, true, ((mkRat (92377) 500000))⟩,
    ⟨346, false, ((mkRat (341153) 1000000))⟩,
    ⟨456, true, ((mkRat (87667) 500000))⟩,
    ⟨39, true, ((mkRat (75193) 250000))⟩,
    ⟨79, false, ((mkRat (17793) 50000))⟩,
    ⟨89, false, ((mkRat (542333) 1000000))⟩,
    ⟨179, false, ((mkRat (219769) 500000))⟩,
    ⟨359, true, ((mkRat (82307) 500000))⟩,
    ⟨369, true, ((mkRat (104747) 1000000))⟩,
    ⟨13, true, ((mkRat (195461) 250000))⟩,
    ⟨16, true, ((mkRat (185377) 500000))⟩,
    ⟨37, true, ((mkRat (353521) 500000))⟩,
    ⟨38, true, ((mkRat (166383) 200000))⟩,
    ⟨79, true, ((mkRat (12513) 40000))⟩,
    ⟨348, true, ((mkRat (461507) 1000000))⟩,
    ⟨358, true, ((mkRat (4717) 8000))⟩,
    ⟨367, true, ((mkRat (331323) 1000000))⟩,
    ⟨368, true, ((mkRat (182803) 500000))⟩,
    ⟨36, true, ((mkRat (13169) 50000))⟩,
    ⟨46, true, ((mkRat (155803) 500000))⟩,
    ⟨134, false, ((mkRat (507737) 1000000))⟩,
    ⟨346, true, ((mkRat (249023) 1000000))⟩,
    ⟨39, true, ((mkRat (302229) 1000000))⟩,
    ⟨134, true, ((mkRat (164663) 500000))⟩,
    ⟨48, true, ((mkRat (418791) 1000000))⟩,
    ⟨147, true, ((mkRat (4299) 31250))⟩,
    ⟨135, true, ((mkRat (1693) 10000))⟩,
    ⟨56, true, ((mkRat (55077) 250000))⟩,
    ⟨78, true, ((mkRat (30987) 125000))⟩,
    ⟨379, true, ((mkRat (10547) 100000))⟩,
    ⟨16, false, ((mkRat (264967) 500000))⟩,
    ⟨46, true, ((mkRat (160383) 500000))⟩,
    ⟨489, true, ((mkRat (144939) 500000))⟩,
    ⟨136, true, ((mkRat (36569) 200000))⟩,
    ⟨149, true, ((mkRat (228819) 1000000))⟩,
    ⟨679, true, ((mkRat (66587) 500000))⟩,
    ⟨89, true, ((mkRat (471027) 1000000))⟩,
    ⟨347, true, ((mkRat (463369) 1000000))⟩,
    ⟨18, true, ((mkRat (148813) 250000))⟩,
    ⟨48, true, ((mkRat (111133) 250000))⟩,
    ⟨479, true, ((mkRat (293093) 1000000))⟩,
    ⟨346, true, ((mkRat (136411) 500000))⟩,
    ⟨16, true, ((mkRat (101577) 250000))⟩,
    ⟨47, true, ((mkRat (604723) 1000000))⟩,
    ⟨49, true, ((mkRat (640623) 1000000))⟩,
    ⟨36, false, ((mkRat (336209) 1000000))⟩,
    ⟨37, true, ((mkRat (180131) 250000))⟩,
    ⟨79, false, ((mkRat (352833) 1000000))⟩,
    ⟨38, true, ((mkRat (54141) 62500))⟩,
    ⟨47, false, ((mkRat (377389) 500000))⟩,
    ⟨48, false, ((mkRat (122557) 200000))⟩,
    ⟨79, true, ((mkRat (159587) 500000))⟩,
    ⟨347, true, ((mkRat (491563) 1000000))⟩,
    ⟨348, true, ((mkRat (237939) 500000))⟩,
    ⟨469, true, ((mkRat (114451) 500000))⟩,
    ⟨35, false, ((mkRat (44251) 62500))⟩,
    ⟨345, true, ((mkRat (101677) 250000))⟩,
    ⟨459, true, ((mkRat (150551) 500000))⟩,
    ⟨469, true, ((mkRat (48469) 200000))⟩,
    ⟨39, false, ((mkRat (20993) 62500))⟩,
    ⟨489, true, ((mkRat (302433) 1000000))⟩,
    ⟨16, false, ((mkRat (102821) 200000))⟩,
    ⟨368, true, ((mkRat (395869) 1000000))⟩,
    ⟨679, true, ((mkRat (17759) 125000))⟩,
    ⟨36, true, ((mkRat (134789) 500000))⟩,
    ⟨346, false, ((mkRat (305063) 1000000))⟩,
    ⟨39, true, ((mkRat (61643) 200000))⟩,
    ⟨79, false, ((mkRat (346761) 1000000))⟩,
    ⟨369, true, ((mkRat (116563) 1000000))⟩,
    ⟨13, true, ((mkRat (858731) 1000000))⟩,
    ⟨37, true, ((mkRat (732859) 1000000))⟩,
    ⟨38, true, ((mkRat (436121) 500000))⟩,
    ⟨367, true, ((mkRat (72821) 200000))⟩,
    ⟨36, true, ((mkRat (69803) 250000))⟩,
    ⟨135, true, ((mkRat (188417) 1000000))⟩,
    ⟨136, true, ((mkRat (1871) 10000))⟩,
    ⟨35, true, ((mkRat (647187) 1000000))⟩,
    ⟨34, true, ((mkRat (459057) 500000))⟩,
    ⟨348, true, ((mkRat (49571) 100000))⟩,
    ⟨134, false, ((mkRat (367381) 1000000))⟩,
    ⟨147, false, ((mkRat (30529) 200000))⟩,
    ⟨48, true, ((mkRat (608871) 1000000))⟩,
    ⟨348, false, ((mkRat (7826) 15625))⟩,
    ⟨47, false, ((mkRat (90849) 125000))⟩,
    ⟨348, true, ((mkRat (529289) 1000000))⟩]
theorem bittt_node_rmpppppmEndRecords_eq : bittt_node_rmpppppmEndRecords = bittt_node_rmpppppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppmEndArea0_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea1_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea2_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea3_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea4_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea5_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea6_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea7_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea8_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea9_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea10_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea11_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea12_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea13_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea14_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea15_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea16_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea17_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea18_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea19_checked :
    bittt_node_rmpppppmEnd.area.checkSlice .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 bittt_node_rmpppppmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppmEndArea_checked :
    bittt_node_rmpppppmEnd.area.check .bittt bittt_node_rmpppppmEndInput bittt_node_rmpppppmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12)] bittt_node_rmpppppmEndRecords_eq (by decide +kernel) bittt_node_rmpppppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppmEndArea0_checked, bittt_node_rmpppppmEndArea1_checked, bittt_node_rmpppppmEndArea2_checked, bittt_node_rmpppppmEndArea3_checked, bittt_node_rmpppppmEndArea4_checked, bittt_node_rmpppppmEndArea5_checked, bittt_node_rmpppppmEndArea6_checked, bittt_node_rmpppppmEndArea7_checked, bittt_node_rmpppppmEndArea8_checked, bittt_node_rmpppppmEndArea9_checked, bittt_node_rmpppppmEndArea10_checked, bittt_node_rmpppppmEndArea11_checked, bittt_node_rmpppppmEndArea12_checked, bittt_node_rmpppppmEndArea13_checked, bittt_node_rmpppppmEndArea14_checked, bittt_node_rmpppppmEndArea15_checked, bittt_node_rmpppppmEndArea16_checked, bittt_node_rmpppppmEndArea17_checked, bittt_node_rmpppppmEndArea18_checked, bittt_node_rmpppppmEndArea19_checked]

theorem bittt_node_rmpppppmEnd_checked : bittt_node_rmpppppmEnd.check .bittt bittt_node_rmpppppmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppppmEndSigns_checked bittt_node_rmpppppmEndArea_checked
  rw [← bittt_node_rmpppppmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppppm : Branch :=
  .area bittt_node_rmpppppmEnd

theorem bittt_node_rmpppppm_checked : bittt_node_rmpppppm.check .bittt [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  change bittt_node_rmpppppmEnd.check .bittt bittt_node_rmpppppmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true
  rw [bittt_node_rmpppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
