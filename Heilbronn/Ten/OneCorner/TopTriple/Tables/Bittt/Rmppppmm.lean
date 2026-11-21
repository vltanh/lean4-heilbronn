module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppppmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppmmEnd : AreaLeaf :=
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
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 4, 8), [6], 9, ((0, 8, 9), false)⟩ false ((mkRat (166002479) 250000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243808167083) 1000000000000)),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 6, 9), false),
    .plucker ⟨1, 0, 3, 6, 7⟩ ((1, 6, 7), true),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 7⟩ ((5, 6, 7), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (705843) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 5) true, ((mkRat (17627487801) 100000000000))),
    (.floor (0, 2, 8) true, ((mkRat (14118787529) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (418607675747) 1000000000000))),
    (.floor (0, 3, 7) true, ((mkRat (242521) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (536736690741) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (874319) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (3681491) 5000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (598505323361) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (820517147337) 1000000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (2552137161) 5000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (54816297791) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (26675649071) 50000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (181137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 8) 6), [43, 14, 33], ⟨areaIndex (0, 5, 6), false, ((mkRat (206253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [12, 3, 0, 14, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (49271) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [27, 12, 30, 9, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (10031) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 20, 9, 41], ⟨areaIndex (1, 3, 4), true, ((mkRat (48709) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [31, 1, 20, 13, 41], ⟨areaIndex (1, 4, 7), true, ((mkRat (52343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [28, 2, 21, 10, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (57671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [29, 5, 22, 12, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (27899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [31, 5, 20, 56, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 7, 9⟩), [57, 15, 5, 35, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (36929) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [55, 14, 28, 5, 21, 12, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (209163) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 5 6), [23, 14, 28, 8, 24, 12, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (21329) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [10, 18, 28, 49, 51, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (132981) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 57, 25, 5, 11, 20, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (23279) 62500))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 30, 20, 52, 5, 27, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (171399) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 32, 15, 54, 6, 31, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (160843) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [62, 61, 12, 21, 5, 28, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (163989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [59, 51, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (367259) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [59, 51, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (272241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 8)), [20, 37, 5], ⟨areaIndex (0, 4, 8), true, ((mkRat (391793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (318981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 9, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 9, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (258587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [61, 14, 65], ⟨areaIndex (0, 5, 8), true, ((mkRat (38997) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [30, 63, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (212621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [36, 59, 51, 69, 36], ⟨areaIndex (0, 3, 6), false, ((mkRat (29491) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, true⟩, [36, 59, 51, 69, 37, 9], ⟨areaIndex (0, 4, 6), true, ((mkRat (101203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [36, 59, 51, 69, 5, 73], ⟨areaIndex (1, 6, 8), true, ((mkRat (280803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [36, 59, 51, 69, 6, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (24979) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [36, 59, 51, 69, 71, 63], ⟨areaIndex (3, 6, 9), true, ((mkRat (96311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [36, 59, 51, 69, 13, 54, 25], ⟨areaIndex (4, 6, 7), true, ((mkRat (1891) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [36, 59, 51, 69, 68, 20, 26], ⟨areaIndex (4, 6, 8), true, ((mkRat (107413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [67, 21, 61, 2, 36, 74], ⟨areaIndex (0, 3, 5), false, ((mkRat (738987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 8, true⟩, [67, 21, 61, 2, 5, 76], ⟨areaIndex (1, 5, 8), true, ((mkRat (333) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [67, 21, 61, 2, 6, 77], ⟨areaIndex (1, 5, 9), true, ((mkRat (15267) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [67, 21, 61, 2, 13, 54, 79], ⟨areaIndex (4, 5, 7), true, ((mkRat (189311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [38, 82, 72, 2, 49, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (191619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 1, false⟩, [38, 76, 14, 69, 38], ⟨areaIndex (0, 1, 6), false, ((mkRat (125129) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 3, false⟩, [38, 76, 14, 69, 66, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (273949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 7, false⟩, [38, 76, 14, 69, 4, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (127711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [81, 28, 61, 87, 6, 63, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (44833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [81, 28, 61, 87, 13, 25, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (240579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [47, 28, 24, 60, 16, 53, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (150097) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 85, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (377619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [59, 87, 69], ⟨areaIndex (0, 1, 3), true, ((mkRat (802093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [28, 87, 61], ⟨areaIndex (0, 3, 5), true, ((mkRat (49993) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [90, 75, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (469493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [80, 75, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (409029) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 78, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (282311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [12, 69, 93, 14, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (281137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [59, 2, 21, 93, 86], ⟨areaIndex (1, 3, 5), true, ((mkRat (187899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [20, 4, 57, 1, 38], ⟨areaIndex (1, 4, 7), true, ((mkRat (111071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [25, 93, 53, 70, 39], ⟨areaIndex (1, 3, 7), true, ((mkRat (31017) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [29, 5, 57, 12, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (155023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [31, 5, 20, 102, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (1858) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [29, 96, 31, 12, 48], ⟨areaIndex (0, 7, 8), true, ((mkRat (82431) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [99, 14, 28, 5, 21, 12, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (220437) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [94, 18, 28, 92, 98, 17, 44], ⟨areaIndex (0, 5, 6), true, ((mkRat (74999) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 8), [97, 2, 14, 99, 12, 21, 74], ⟨areaIndex (1, 5, 8), true, ((mkRat (198463) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [25, 69, 95, 105, 70, 91, 39], ⟨areaIndex (1, 6, 7), true, ((mkRat (61839) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 30, 20, 71, 5, 27, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (172493) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 32, 15, 100, 6, 31, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (161531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [105, 98, 69], ⟨areaIndex (0, 1, 3), true, ((mkRat (164111) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [105, 98, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (249213) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 106], ⟨areaIndex (0, 1, 6), true, ((mkRat (167999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [108, 113, 88], ⟨areaIndex (0, 1, 7), true, ((mkRat (142213) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [76, 113, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (709801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [38, 113, 14], ⟨areaIndex (1, 6, 8), false, ((mkRat (445321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 98, 106], ⟨areaIndex (0, 3, 5), true, ((mkRat (104827) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [30, 109, 110], ⟨areaIndex (1, 3, 8), true, ((mkRat (26689) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 8, true⟩, [36, 99, 117, 2, 38, 12], ⟨areaIndex (0, 5, 8), false, ((mkRat (72351) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [36, 105, 98, 113, 36], ⟨areaIndex (0, 3, 6), false, ((mkRat (88713) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 7, true⟩, [36, 105, 98, 113, 114, 101], ⟨areaIndex (1, 6, 7), true, ((mkRat (260961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [36, 105, 98, 113, 115, 118], ⟨areaIndex (1, 6, 8), true, ((mkRat (59989) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [112, 21, 106, 2, 36, 120], ⟨areaIndex (0, 3, 5), false, ((mkRat (709589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 7, true⟩, [112, 21, 106, 2, 114, 121], ⟨areaIndex (1, 5, 7), true, ((mkRat (181367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [112, 21, 106, 2, 6, 89], ⟨areaIndex (1, 5, 9), true, ((mkRat (171317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 3, false⟩, [38, 122, 14, 113, 111, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (293547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 7, false⟩, [38, 122, 14, 113, 114, 104], ⟨areaIndex (0, 6, 7), true, ((mkRat (13899) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 1, 3, false⟩, [38, 122, 14, 113, 36, 118], ⟨areaIndex (1, 3, 6), false, ((mkRat (345231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [123, 28, 106, 126, 114, 101, 124], ⟨areaIndex (1, 6, 7), true, ((mkRat (278017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [123, 28, 106, 126, 115, 118, 107], ⟨areaIndex (1, 6, 8), true, ((mkRat (156897) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [123, 28, 106, 126, 6, 109, 125], ⟨areaIndex (1, 6, 9), true, ((mkRat (240069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [105, 126, 113], ⟨areaIndex (0, 1, 3), true, ((mkRat (424991) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [129, 113, 127], ⟨areaIndex (0, 1, 7), true, ((mkRat (150601) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [130, 113, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (92849) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [38, 130, 14], ⟨areaIndex (0, 1, 6), false, ((mkRat (18701) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [12, 113, 132, 14, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (296677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [105, 2, 21, 132, 135], ⟨areaIndex (1, 3, 5), true, ((mkRat (212927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [20, 133, 103, 1, 38], ⟨areaIndex (1, 4, 7), true, ((mkRat (118041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 9⟩), [109, 136, 105, 71, 36], ⟨areaIndex (3, 6, 9), true, ((mkRat (6761) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [28, 113, 21, 136, 128], ⟨areaIndex (0, 5, 6), true, ((mkRat (170433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [116, 120, 105, 14, 113], ⟨areaIndex (3, 6, 8), false, ((mkRat (526873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [131, 14, 113, 34, 116], ⟨areaIndex (0, 6, 9), true, ((mkRat (7519) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [31, 134, 20, 104, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (31781) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [137, 14, 28, 134, 21, 12, 119], ⟨areaIndex (1, 3, 6), true, ((mkRat (1199) 5000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 30, 20, 71, 134, 27, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (179327) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [134, 32, 15, 138, 6, 31, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (8377) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [144, 136, 113], ⟨areaIndex (0, 1, 3), true, ((mkRat (34899) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [144, 136, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (463523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 140], ⟨areaIndex (0, 1, 6), true, ((mkRat (356433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [130, 149, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (763227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [38, 149, 14], ⟨areaIndex (1, 6, 8), false, ((mkRat (212443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [131, 149, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (358403) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [141, 144, 151], ⟨areaIndex (1, 3, 8), false, ((mkRat (711959) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [30, 145, 146], ⟨areaIndex (1, 3, 8), true, ((mkRat (439867) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [30, 139, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (9193) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [36, 144, 136, 149, 36], ⟨areaIndex (0, 3, 6), false, ((mkRat (403767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 8, true⟩, [36, 144, 136, 149, 38, 12], ⟨areaIndex (0, 6, 8), false, ((mkRat (161711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 8, true⟩, [36, 144, 136, 149, 150, 154], ⟨areaIndex (1, 6, 8), true, ((mkRat (84951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [148, 21, 140, 2, 36, 156], ⟨areaIndex (0, 3, 5), false, ((mkRat (679737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [148, 21, 140, 2, 38, 157], ⟨areaIndex (0, 5, 8), false, ((mkRat (555923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 8, true⟩, [148, 21, 140, 2, 150, 158], ⟨areaIndex (1, 5, 8), true, ((mkRat (221309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [148, 21, 140, 2, 152, 131], ⟨areaIndex (1, 5, 9), true, ((mkRat (11999) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 8, false⟩, [148, 21, 140, 2, 12, 154, 155], ⟨areaIndex (3, 5, 8), true, ((mkRat (396411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 8, true⟩, [148, 21, 140, 2, 14, 151], ⟨areaIndex (5, 6, 8), false, ((mkRat (235731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 3, false⟩, [38, 158, 14, 149, 147, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (155807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 1, 3, false⟩, [38, 158, 14, 149, 36, 154], ⟨areaIndex (1, 3, 6), false, ((mkRat (153321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 8, true⟩, [159, 28, 140, 165, 150, 154, 161], ⟨areaIndex (1, 6, 8), true, ((mkRat (87563) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [159, 28, 140, 165, 152, 145, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (51733) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [153, 30, 146, 145, 36, 38], ⟨areaIndex (0, 1, 9), false, ((mkRat (837719) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [144, 165, 149], ⟨areaIndex (0, 1, 3), true, ((mkRat (907847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [167, 149, 14], ⟨areaIndex (0, 1, 8), true, ((mkRat (159937) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [38, 167, 14], ⟨areaIndex (0, 1, 6), false, ((mkRat (431067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [12, 149, 170, 14, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (315377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [151, 36, 144, 171, 149], ⟨areaIndex (1, 3, 8), false, ((mkRat (654041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 5, 6, 8⟩), [21, 171, 167, 2, 172], ⟨areaIndex (1, 5, 8), true, ((mkRat (248091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 8, 9⟩), [30, 170, 145, 12, 174], ⟨areaIndex (0, 3, 9), true, ((mkRat (276253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 8⟩), [163, 21, 28, 175, 164], ⟨areaIndex (1, 3, 5), true, ((mkRat (254267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 5⟩), [28, 149, 21, 173, 166], ⟨areaIndex (0, 5, 6), true, ((mkRat (163) 800))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [168, 14, 149, 34, 151], ⟨areaIndex (0, 6, 9), true, ((mkRat (67317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [29, 171, 143, 12, 174], ⟨areaIndex (0, 7, 8), true, ((mkRat (218033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [31, 171, 20, 180, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (142539) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 5 6), [177, 14, 28, 171, 21, 12, 160], ⟨areaIndex (1, 3, 6), true, ((mkRat (53221) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 181, 25, 171, 70, 20, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (55213) 125000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 30, 20, 176, 171, 27, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (18977) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [183, 178, 12, 21, 171, 28, 36], ⟨areaIndex (5, 6, 8), true, ((mkRat (53571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [21, 2, 178], ⟨areaIndex (0, 1, 6), true, ((mkRat (1559) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [38, 186, 14], ⟨areaIndex (1, 6, 8), false, ((mkRat (391569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [169, 186, 179], ⟨areaIndex (1, 6, 9), false, ((mkRat (62667) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [28, 173, 178], ⟨areaIndex (0, 3, 5), true, ((mkRat (612127) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [184, 182, 188], ⟨areaIndex (3, 6, 9), true, ((mkRat (7127) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [30, 190, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (16427) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 8, true⟩, [36, 177, 189, 2, 14, 187, 191], ⟨areaIndex (5, 6, 8), false, ((mkRat (201389) 1000000))⟩⟩]⟩, .interval 185 192⟩

def bittt_node_rmppppmmEndInput : Box := [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))]

def bittt_node_rmppppmmEndFacts0 : List SFact := (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))

def bittt_node_rmppppmmEndSignData1 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 0).take 8
def bittt_node_rmppppmmEndFacts1 : List SFact := bittt_node_rmppppmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts0
theorem bittt_node_rmppppmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts0 bittt_node_rmppppmmEndSignData1 = some bittt_node_rmppppmmEndFacts1 := by
  decide +kernel

def bittt_node_rmppppmmEndSignData2 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 8).take 8
def bittt_node_rmppppmmEndFacts2 : List SFact := bittt_node_rmppppmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts1
theorem bittt_node_rmppppmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts1 bittt_node_rmppppmmEndSignData2 = some bittt_node_rmppppmmEndFacts2 := by
  decide +kernel

def bittt_node_rmppppmmEndSignData3 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 16).take 8
def bittt_node_rmppppmmEndFacts3 : List SFact := bittt_node_rmppppmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts2
theorem bittt_node_rmppppmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts2 bittt_node_rmppppmmEndSignData3 = some bittt_node_rmppppmmEndFacts3 := by
  decide +kernel

def bittt_node_rmppppmmEndSignData4 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 24).take 8
def bittt_node_rmppppmmEndFacts4 : List SFact := bittt_node_rmppppmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts3
theorem bittt_node_rmppppmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts3 bittt_node_rmppppmmEndSignData4 = some bittt_node_rmppppmmEndFacts4 := by
  decide +kernel

def bittt_node_rmppppmmEndSignData5 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 32).take 8
def bittt_node_rmppppmmEndFacts5 : List SFact := bittt_node_rmppppmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts4
theorem bittt_node_rmppppmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts4 bittt_node_rmppppmmEndSignData5 = some bittt_node_rmppppmmEndFacts5 := by
  decide +kernel

def bittt_node_rmppppmmEndSignData6 : List SignStep := (bittt_node_rmppppmmEnd.signs.drop 40).take 4
def bittt_node_rmppppmmEndFacts6 : List SFact := bittt_node_rmppppmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppmmEndFacts5
theorem bittt_node_rmppppmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts5 bittt_node_rmppppmmEndSignData6 = some bittt_node_rmppppmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmppppmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts0 bittt_node_rmppppmmEnd.signs = some bittt_node_rmppppmmEndFacts6 := by
  let chunks := bittt_node_rmppppmmEndSignData1 ++ (bittt_node_rmppppmmEndSignData2 ++ (bittt_node_rmppppmmEndSignData3 ++ (bittt_node_rmppppmmEndSignData4 ++ (bittt_node_rmppppmmEndSignData5 ++ (bittt_node_rmppppmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmppppmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts0 steps = some bittt_node_rmppppmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmppppmmEndSigns1_checked (replaySigns_compose bittt_node_rmppppmmEndSigns2_checked (replaySigns_compose bittt_node_rmppppmmEndSigns3_checked (replaySigns_compose bittt_node_rmppppmmEndSigns4_checked (replaySigns_compose bittt_node_rmppppmmEndSigns5_checked (bittt_node_rmppppmmEndSigns6_checked))))))

theorem bittt_node_rmppppmmEndSeeds0_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds1_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds2_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds3_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds4_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds5_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds6_checked :
    (listSlice bittt_node_rmppppmmEnd.area.seeds (48,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndSeeds_checked : bittt_node_rmppppmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmmEndSeeds0_checked, bittt_node_rmppppmmEndSeeds1_checked, bittt_node_rmppppmmEndSeeds2_checked, bittt_node_rmppppmmEndSeeds3_checked, bittt_node_rmppppmmEndSeeds4_checked, bittt_node_rmppppmmEndSeeds5_checked, bittt_node_rmppppmmEndSeeds6_checked]

def bittt_node_rmppppmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (705843) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (17627487801) 100000000000))⟩,
    ⟨28, true, ((mkRat (14118787529) 50000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (418607675747) 1000000000000))⟩,
    ⟨37, true, ((mkRat (242521) 1000000))⟩,
    ⟨38, true, ((mkRat (536736690741) 1000000000000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨18, false, ((mkRat (874319) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨49, false, ((mkRat (3681491) 5000000))⟩,
    ⟨58, false, ((mkRat (598505323361) 1000000000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨138, false, ((mkRat (820517147337) 1000000000000))⟩,
    ⟨189, false, ((mkRat (2552137161) 5000000000))⟩,
    ⟨235, false, ((mkRat (54816297791) 100000000000))⟩,
    ⟨348, false, ((mkRat (26675649071) 50000000000))⟩,
    ⟨12, true, ((mkRat (181137) 500000))⟩,
    ⟨56, false, ((mkRat (206253) 500000))⟩,
    ⟨36, true, ((mkRat (49271) 200000))⟩,
    ⟨39, true, ((mkRat (10031) 40000))⟩,
    ⟨134, true, ((mkRat (48709) 200000))⟩,
    ⟨147, true, ((mkRat (52343) 500000))⟩,
    ⟨135, true, ((mkRat (57671) 500000))⟩,
    ⟨78, true, ((mkRat (27899) 200000))⟩,
    ⟨178, true, ((mkRat (116737) 1000000))⟩,
    ⟨78, true, ((mkRat (36929) 250000))⟩,
    ⟨136, true, ((mkRat (209163) 1000000))⟩,
    ⟨236, true, ((mkRat (21329) 125000))⟩,
    ⟨56, true, ((mkRat (132981) 1000000))⟩,
    ⟨138, true, ((mkRat (23279) 62500))⟩,
    ⟨139, true, ((mkRat (171399) 1000000))⟩,
    ⟨189, true, ((mkRat (160843) 1000000))⟩,
    ⟨568, true, ((mkRat (163989) 1000000))⟩,
    ⟨13, true, ((mkRat (367259) 500000))⟩,
    ⟨16, false, ((mkRat (272241) 500000))⟩,
    ⟨48, true, ((mkRat (391793) 1000000))⟩,
    ⟨16, true, ((mkRat (318981) 1000000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨39, true, ((mkRat (258587) 1000000))⟩,
    ⟨58, true, ((mkRat (38997) 100000))⟩,
    ⟨138, true, ((mkRat (212621) 500000))⟩,
    ⟨36, false, ((mkRat (29491) 62500))⟩,
    ⟨46, true, ((mkRat (101203) 1000000))⟩,
    ⟨168, true, ((mkRat (280803) 1000000))⟩,
    ⟨169, true, ((mkRat (24979) 125000))⟩,
    ⟨369, true, ((mkRat (96311) 1000000))⟩,
    ⟨467, true, ((mkRat (1891) 8000))⟩,
    ⟨468, true, ((mkRat (107413) 500000))⟩,
    ⟨35, false, ((mkRat (738987) 1000000))⟩,
    ⟨158, true, ((mkRat (333) 2000))⟩,
    ⟨159, true, ((mkRat (15267) 100000))⟩,
    ⟨457, true, ((mkRat (189311) 1000000))⟩,
    ⟨25, true, ((mkRat (191619) 1000000))⟩,
    ⟨16, false, ((mkRat (125129) 250000))⟩,
    ⟨36, true, ((mkRat (273949) 1000000))⟩,
    ⟨67, true, ((mkRat (127711) 1000000))⟩,
    ⟨169, true, ((mkRat (44833) 200000))⟩,
    ⟨467, true, ((mkRat (240579) 1000000))⟩,
    ⟨146, true, ((mkRat (150097) 1000000))⟩,
    ⟨12, true, ((mkRat (377619) 1000000))⟩,
    ⟨13, true, ((mkRat (802093) 1000000))⟩,
    ⟨35, true, ((mkRat (49993) 100000))⟩,
    ⟨47, true, ((mkRat (469493) 1000000))⟩,
    ⟨48, true, ((mkRat (409029) 1000000))⟩,
    ⟨368, true, ((mkRat (282311) 1000000))⟩,
    ⟨36, true, ((mkRat (281137) 1000000))⟩,
    ⟨135, true, ((mkRat (187899) 1000000))⟩,
    ⟨147, true, ((mkRat (111071) 1000000))⟩,
    ⟨137, true, ((mkRat (31017) 100000))⟩,
    ⟨78, true, ((mkRat (155023) 1000000))⟩,
    ⟨178, true, ((mkRat (1858) 15625))⟩,
    ⟨78, true, ((mkRat (82431) 500000))⟩,
    ⟨136, true, ((mkRat (220437) 1000000))⟩,
    ⟨56, true, ((mkRat (74999) 500000))⟩,
    ⟨158, true, ((mkRat (198463) 1000000))⟩,
    ⟨167, true, ((mkRat (61839) 250000))⟩,
    ⟨139, true, ((mkRat (172493) 1000000))⟩,
    ⟨189, true, ((mkRat (161531) 1000000))⟩,
    ⟨13, true, ((mkRat (164111) 200000))⟩,
    ⟨16, false, ((mkRat (249213) 500000))⟩,
    ⟨16, true, ((mkRat (167999) 500000))⟩,
    ⟨17, true, ((mkRat (142213) 200000))⟩,
    ⟨18, true, ((mkRat (709801) 1000000))⟩,
    ⟨168, false, ((mkRat (445321) 1000000))⟩,
    ⟨35, true, ((mkRat (104827) 200000))⟩,
    ⟨138, true, ((mkRat (26689) 62500))⟩,
    ⟨58, false, ((mkRat (72351) 125000))⟩,
    ⟨36, false, ((mkRat (88713) 200000))⟩,
    ⟨167, true, ((mkRat (260961) 1000000))⟩,
    ⟨168, true, ((mkRat (59989) 200000))⟩,
    ⟨35, false, ((mkRat (709589) 1000000))⟩,
    ⟨157, true, ((mkRat (181367) 1000000))⟩,
    ⟨159, true, ((mkRat (171317) 1000000))⟩,
    ⟨36, true, ((mkRat (293547) 1000000))⟩,
    ⟨67, true, ((mkRat (13899) 100000))⟩,
    ⟨136, false, ((mkRat (345231) 1000000))⟩,
    ⟨167, true, ((mkRat (278017) 1000000))⟩,
    ⟨168, true, ((mkRat (156897) 500000))⟩,
    ⟨169, true, ((mkRat (240069) 1000000))⟩,
    ⟨13, true, ((mkRat (424991) 500000))⟩,
    ⟨17, true, ((mkRat (150601) 200000))⟩,
    ⟨18, true, ((mkRat (92849) 125000))⟩,
    ⟨16, false, ((mkRat (18701) 40000))⟩,
    ⟨36, true, ((mkRat (296677) 1000000))⟩,
    ⟨135, true, ((mkRat (212927) 1000000))⟩,
    ⟨147, true, ((mkRat (118041) 1000000))⟩,
    ⟨369, true, ((mkRat (6761) 62500))⟩,
    ⟨56, true, ((mkRat (170433) 1000000))⟩,
    ⟨368, false, ((mkRat (526873) 1000000))⟩,
    ⟨69, true, ((mkRat (7519) 62500))⟩,
    ⟨178, true, ((mkRat (31781) 250000))⟩,
    ⟨136, true, ((mkRat (1199) 5000))⟩,
    ⟨139, true, ((mkRat (179327) 1000000))⟩,
    ⟨189, true, ((mkRat (8377) 50000))⟩,
    ⟨13, true, ((mkRat (34899) 40000))⟩,
    ⟨16, false, ((mkRat (463523) 1000000))⟩,
    ⟨16, true, ((mkRat (356433) 1000000))⟩,
    ⟨18, true, ((mkRat (763227) 1000000))⟩,
    ⟨168, false, ((mkRat (212443) 500000))⟩,
    ⟨19, true, ((mkRat (358403) 500000))⟩,
    ⟨138, false, ((mkRat (711959) 1000000))⟩,
    ⟨138, true, ((mkRat (439867) 1000000))⟩,
    ⟨368, true, ((mkRat (9193) 31250))⟩,
    ⟨36, false, ((mkRat (403767) 1000000))⟩,
    ⟨68, false, ((mkRat (161711) 1000000))⟩,
    ⟨168, true, ((mkRat (84951) 250000))⟩,
    ⟨35, false, ((mkRat (679737) 1000000))⟩,
    ⟨58, false, ((mkRat (555923) 1000000))⟩,
    ⟨158, true, ((mkRat (221309) 1000000))⟩,
    ⟨159, true, ((mkRat (11999) 62500))⟩,
    ⟨358, true, ((mkRat (396411) 1000000))⟩,
    ⟨568, false, ((mkRat (235731) 1000000))⟩,
    ⟨36, true, ((mkRat (155807) 500000))⟩,
    ⟨136, false, ((mkRat (153321) 500000))⟩,
    ⟨168, true, ((mkRat (87563) 250000))⟩,
    ⟨169, true, ((mkRat (51733) 200000))⟩,
    ⟨19, false, ((mkRat (837719) 1000000))⟩,
    ⟨13, true, ((mkRat (907847) 1000000))⟩,
    ⟨18, true, ((mkRat (159937) 200000))⟩,
    ⟨16, false, ((mkRat (431067) 1000000))⟩,
    ⟨36, true, ((mkRat (315377) 1000000))⟩,
    ⟨138, false, ((mkRat (654041) 1000000))⟩,
    ⟨158, true, ((mkRat (248091) 1000000))⟩,
    ⟨39, true, ((mkRat (276253) 1000000))⟩,
    ⟨135, true, ((mkRat (254267) 1000000))⟩,
    ⟨56, true, ((mkRat (163) 800))⟩,
    ⟨69, true, ((mkRat (67317) 500000))⟩,
    ⟨78, true, ((mkRat (218033) 1000000))⟩,
    ⟨178, true, ((mkRat (142539) 1000000))⟩,
    ⟨136, true, ((mkRat (53221) 200000))⟩,
    ⟨138, true, ((mkRat (55213) 125000))⟩,
    ⟨139, true, ((mkRat (18977) 100000))⟩,
    ⟨568, true, ((mkRat (53571) 250000))⟩,
    ⟨16, true, ((mkRat (1559) 4000))⟩,
    ⟨168, false, ((mkRat (391569) 1000000))⟩,
    ⟨169, false, ((mkRat (62667) 200000))⟩,
    ⟨35, true, ((mkRat (612127) 1000000))⟩,
    ⟨369, true, ((mkRat (7127) 50000))⟩,
    ⟨368, true, ((mkRat (16427) 50000))⟩,
    ⟨568, false, ((mkRat (201389) 1000000))⟩]
theorem bittt_node_rmppppmmEndRecords_eq : bittt_node_rmppppmmEndRecords = bittt_node_rmppppmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppmmEndArea0_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea1_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea2_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea3_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea4_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea5_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea6_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea7_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea8_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea9_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea10_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea11_checked :
    bittt_node_rmppppmmEnd.area.checkSlice .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 bittt_node_rmppppmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppmmEndArea_checked :
    bittt_node_rmppppmmEnd.area.check .bittt bittt_node_rmppppmmEndInput bittt_node_rmppppmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12)] bittt_node_rmppppmmEndRecords_eq (by decide +kernel) bittt_node_rmppppmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppmmEndArea0_checked, bittt_node_rmppppmmEndArea1_checked, bittt_node_rmppppmmEndArea2_checked, bittt_node_rmppppmmEndArea3_checked, bittt_node_rmppppmmEndArea4_checked, bittt_node_rmppppmmEndArea5_checked, bittt_node_rmppppmmEndArea6_checked, bittt_node_rmppppmmEndArea7_checked, bittt_node_rmppppmmEndArea8_checked, bittt_node_rmppppmmEndArea9_checked, bittt_node_rmppppmmEndArea10_checked, bittt_node_rmppppmmEndArea11_checked]

theorem bittt_node_rmppppmmEnd_checked : bittt_node_rmppppmmEnd.check .bittt bittt_node_rmppppmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmppppmmEndSigns_checked bittt_node_rmppppmmEndArea_checked
  rw [← bittt_node_rmppppmmEndRecords_eq]
  decide +kernel

def bittt_node_rmppppmm : Branch :=
  .area bittt_node_rmppppmmEnd

theorem bittt_node_rmppppmm_checked : bittt_node_rmppppmm.check .bittt [((mkRat (705843) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209273) 1000000)), ((mkRat (235281) 500000), (mkRat (764719) 1000000)), ((mkRat (297411) 1000000), (mkRat (88523) 100000)), ((mkRat (123877) 1000000), (mkRat (589539) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265171) 500000), (mkRat (426209) 500000)), ((mkRat (2081) 5000), (mkRat (816557) 1000000))] (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true := by
  change bittt_node_rmppppmmEnd.check .bittt bittt_node_rmppppmmEndInput (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))) = true
  rw [bittt_node_rmppppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
