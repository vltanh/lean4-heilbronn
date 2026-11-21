module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-47150107227) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-261024887987) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (3770066789) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-48717934803) 250000000000)),
    .box (1, 2, 9) true ((mkRat (12122511767) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51242633) 100000000000)),
    .box (2, 7, 9) true ((mkRat (7730296537) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 8), false)⟩ true ((mkRat (343697944041) 500000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (21074238653) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3251362101) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 9) true, ((mkRat (912696889) 5000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (65168566861) 100000000000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 2, 3) true .box, ((mkRat (40100498667) 200000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (307676834109) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (450645175413) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581796661469) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (77686441231) 100000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (2224) 3125))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (0, 2, 8) 9), [26, 6, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (368539) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [52, 12, 15], ⟨areaIndex (4, 6, 8), false, ((mkRat (132323) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [56, 21, 37], ⟨areaIndex (2, 6, 8), false, ((mkRat (6571) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [11, 2, 13, 1, 50], ⟨areaIndex (0, 1, 8), true, ((mkRat (214549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 7, 8⟩), [19, 25, 20, 22, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (116479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 28, 4, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [29, 64, 33, 7, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [22, 2, 13, 5, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (120063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [29, 2, 13, 7, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (221201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [30, 2, 14, 7, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (52009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [21, 7, 27, 5, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (191173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [65, 67, 39, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (20939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [65, 68, 40, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (37353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [22, 27, 21, 70, 60], ⟨areaIndex (2, 3, 4), true, ((mkRat (90403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 8⟩), [22, 27, 21, 70, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (144889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 8⟩), [21, 32, 24, 27, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (24511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [63, 39, 22, 33, 57], ⟨areaIndex (2, 7, 8), true, ((mkRat (19053) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [22, 42, 26, 73, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (14841) 100000))⟩⟩,
    ⟨.relation (.six 0 1 2 3 4 6), [27, 0, 21, 1, 74, 2, 53], ⟨areaIndex (0, 1, 6), true, ((mkRat (109387) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [66, 8, 22, 1, 13, 4, 46], ⟨areaIndex (1, 2, 8), true, ((mkRat (87453) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [12, 8, 73, 1, 15, 7, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (431871) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 15, 70, 77, 8, 12, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (230569) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 17, 65, 62, 64, 13, 48], ⟨areaIndex (1, 3, 8), true, ((mkRat (345199) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [72, 15, 27, 78, 21, 81, 52], ⟨areaIndex (2, 3, 6), true, ((mkRat (236103) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 6 9), [21, 18, 38, 78, 23, 15, 52], ⟨areaIndex (2, 6, 9), true, ((mkRat (5219) 31250))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [9, 26, 40, 59, 68, 75, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (222431) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [59, 71, 26, 7, 10, 72, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (138953) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [40, 79, 84, 27, 68, 31, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (51309) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 73, 7, 15, 2, 32, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (132353) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [7, 41, 65, 87, 64, 73, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (331967) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 38, 7, 16, 2, 86, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (10359) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 43, 67, 34, 8, 40, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (138257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [72, 44, 46], ⟨areaIndex (0, 2, 4), false, ((mkRat (828001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 85, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (231953) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 7, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (539757) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 69, 89], ⟨areaIndex (0, 4, 9), true, ((mkRat (491353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [90, 10, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (231257) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [73, 12, 15], ⟨areaIndex (1, 4, 8), true, ((mkRat (330889) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [82, 21, 27], ⟨areaIndex (2, 3, 4), true, ((mkRat (422103) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [21, 83, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (22063) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 98, 76], ⟨areaIndex (2, 8, 9), false, ((mkRat (105131) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 26, 76], ⟨areaIndex (2, 4, 9), false, ((mkRat (47027) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 98, 26], ⟨areaIndex (4, 8, 9), false, ((mkRat (33209) 125000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [26, 83, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (22063) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [71, 35, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (195411) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [97, 100], ⟨areaIndex (2, 3, 9), true, ((mkRat (228063) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 9) true)) ⟨areaIndex (2, 3, 9), areaIndex (2, 8, 9), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [104, 99], ⟨areaIndex (2, 3, 8), true, ((mkRat (45297) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [97], ⟨areaIndex (1, 2, 4), false, ((mkRat (577897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [45, 26, 10, 85, 64, 20, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (4933) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [46, 27, 69, 79, 90, 107, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (27837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 1, 4, true⟩, [49, 73, 87, 69, 2, 96], ⟨areaIndex (1, 4, 6), true, ((mkRat (103133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [49, 73, 87, 69, 64, 65, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (118853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [52, 73, 15, 109, 1, 7, 93], ⟨areaIndex (0, 3, 6), true, ((mkRat (552119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [52, 73, 15, 109, 3, 9, 95], ⟨areaIndex (0, 6, 7), true, ((mkRat (211983) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [53, 27, 21, 82, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (37147) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [53, 27, 21, 82, 4, 46], ⟨areaIndex (0, 3, 6), false, ((mkRat (348739) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 8, true⟩, [53, 27, 21, 82, 54, 57], ⟨areaIndex (3, 6, 8), false, ((mkRat (539279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 4, 8, true⟩, [53, 27, 21, 82, 22, 103], ⟨areaIndex (4, 6, 8), true, ((mkRat (30549) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 2, 8, true⟩, [56, 116, 102, 21, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (93187) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, false⟩, [56, 76, 26, 98, 5, 92], ⟨areaIndex (0, 2, 9), true, ((mkRat (141777) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [56, 76, 26, 98, 91, 49], ⟨areaIndex (0, 4, 9), false, ((mkRat (84767) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 1, 4, false⟩, [56, 76, 26, 98, 106, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (21963) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 8, true⟩, [100, 38, 83, 21, 92, 49, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (84901) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, true⟩, [100, 38, 83, 21, 22, 76], ⟨areaIndex (4, 6, 8), true, ((mkRat (166593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 8, 9, false⟩, [100, 38, 83, 21, 26, 101], ⟨areaIndex (6, 8, 9), false, ((mkRat (142203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [117, 42, 26, 83, 4, 114, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (690021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 4, false⟩, [117, 42, 26, 83, 97, 27, 57], ⟨areaIndex (3, 4, 9), false, ((mkRat (139841) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 8, false⟩, [117, 42, 26, 83, 105, 88], ⟨areaIndex (3, 8, 9), true, ((mkRat (4097) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [117, 42, 26, 83, 22, 122], ⟨areaIndex (4, 8, 9), true, ((mkRat (171773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [58, 43, 127, 40, 7, 64, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (366641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [58, 43, 127, 40, 27, 110, 88], ⟨areaIndex (3, 6, 9), true, ((mkRat (14577) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 8, 4), true, ((mkRat (38) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 8) true .box), ((mkRat (581796661469) 1000000000000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (124343979) 195312500))⟩⟩) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 8), areaIndex (2, 3, 8), (mkRat (65813224) 48828125)⟩, [97, 56], ⟨areaIndex (2, 3, 8), true, ((mkRat (49807) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 2, 3, 7, 8), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (77686441231) 100000000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 8) true .box), ((mkRat (56569846229) 100000000000))⟩⟩) ⟨areaIndex (2, 4, 8), areaIndex (4, 7, 8), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [22, 58], ⟨areaIndex (2, 4, 7), true, ((mkRat (21113) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [26, 118, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (234777) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [126, 128, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (281033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [36, 69, 112], ⟨areaIndex (0, 4, 7), true, ((mkRat (708139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [122, 69, 87], ⟨areaIndex (0, 4, 8), true, ((mkRat (77809) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [27, 80, 109], ⟨areaIndex (1, 3, 4), true, ((mkRat (213351) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [122, 109, 15], ⟨areaIndex (1, 4, 8), true, ((mkRat (181363) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [56, 21, 122], ⟨areaIndex (2, 6, 8), false, ((mkRat (452087) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [56, 26, 127], ⟨areaIndex (2, 4, 9), false, ((mkRat (446907) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [139, 21, 38], ⟨areaIndex (2, 6, 9), false, ((mkRat (260907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [71, 126, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (42361) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 127, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (357773) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [43, 108, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (74337) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [133, 2, 135, 1, 46], ⟨areaIndex (0, 1, 8), true, ((mkRat (156129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [97, 1, 136, 4, 46], ⟨areaIndex (1, 2, 3), true, ((mkRat (54007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 65, 4, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (152773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [71, 146, 107, 7, 124], ⟨areaIndex (3, 4, 7), true, ((mkRat (168731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [141, 2, 137, 7, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (515491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [147, 135, 142, 7, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (91637) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [147, 94, 40, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (88211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 8, 9⟩), [22, 38, 21, 127, 139], ⟨areaIndex (4, 6, 8), true, ((mkRat (45041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [147, 151, 27, 142, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (25003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 8⟩), [151, 113, 15, 69, 121], ⟨areaIndex (1, 4, 6), true, ((mkRat (6559) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 4⟩), [22, 144, 137, 132, 49], ⟨areaIndex (1, 2, 8), true, ((mkRat (104039) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [127, 144, 137, 10, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (117433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 7⟩), [15, 95, 144, 143, 121], ⟨areaIndex (1, 7, 8), true, ((mkRat (400063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [22, 87, 151, 132, 49], ⟨areaIndex (2, 6, 8), true, ((mkRat (18031) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [138, 52, 22, 15, 151], ⟨areaIndex (1, 2, 8), false, ((mkRat (96571) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [22, 42, 26, 151, 138], ⟨areaIndex (4, 8, 9), true, ((mkRat (89913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [98, 10, 26, 94, 101], ⟨areaIndex (0, 2, 9), true, ((mkRat (295573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 7⟩), [104, 40, 98, 107, 125], ⟨areaIndex (2, 7, 9), true, ((mkRat (200361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 6, 8⟩), [104, 42, 26, 129, 140], ⟨areaIndex (3, 8, 9), true, ((mkRat (33313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 6, 7, 8⟩), [161, 42, 26, 108, 140], ⟨areaIndex (7, 8, 9), true, ((mkRat (27777) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [97, 87, 27, 132, 21, 133, 49], ⟨areaIndex (2, 3, 6), true, ((mkRat (27913) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 6 9), [164, 10, 129, 132, 104, 87, 140], ⟨areaIndex (0, 3, 8), true, ((mkRat (593221) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [21, 95, 152, 132, 131, 87, 49], ⟨areaIndex (2, 6, 7), true, ((mkRat (271167) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 6 7 9), [166, 10, 108, 132, 161, 87, 140], ⟨areaIndex (0, 7, 8), true, ((mkRat (62541) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [7, 15, 149, 113, 165, 153, 49], ⟨areaIndex (1, 3, 6), true, ((mkRat (78673) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [134, 15, 142, 113, 167, 153, 49], ⟨areaIndex (1, 6, 7), true, ((mkRat (49637) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 8 9), [159, 113, 10, 153, 94, 15, 49], ⟨areaIndex (1, 6, 9), true, ((mkRat (11373) 100000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [7, 156, 147, 144, 146, 137, 48], ⟨areaIndex (1, 3, 8), true, ((mkRat (502713) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [97, 15, 27, 154, 21, 171, 52], ⟨areaIndex (2, 3, 6), true, ((mkRat (9319) 31250))⟩⟩,
    ⟨.relation (.six 1 8 2 4 6 9), [21, 155, 38, 154, 98, 15, 52], ⟨areaIndex (2, 6, 9), true, ((mkRat (102219) 500000))⟩⟩,
    ⟨.relation (.six 2 4 3 6 8 9), [42, 97, 162, 21, 129, 22, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (341933) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 1 3 4), [1, 98, 148, 160, 2, 104, 46], ⟨areaIndex (1, 2, 9), true, ((mkRat (322599) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 7), [113, 147, 169, 7, 3, 27, 50], ⟨areaIndex (0, 6, 7), true, ((mkRat (88519) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [132, 150, 26, 7, 10, 97, 57], ⟨areaIndex (0, 2, 9), true, ((mkRat (33037) 100000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [20, 159, 33, 98, 130, 40, 125], ⟨areaIndex (2, 7, 8), true, ((mkRat (9737) 40000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 4), [0, 151, 5, 15, 2, 157, 121], ⟨areaIndex (1, 2, 4), true, ((mkRat (300201) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 151, 7, 15, 2, 174, 121], ⟨areaIndex (1, 3, 4), true, ((mkRat (286063) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 151, 7, 15, 2, 174, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (295747) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [1, 38, 7, 170, 2, 129, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (9729) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [7, 108, 147, 182, 146, 38, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (82927) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 163, 135, 107, 165, 40, 57], ⟨areaIndex (0, 7, 9), true, ((mkRat (43587) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 159, 180, 10, 2, 162, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (141263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [172, 44, 114], ⟨areaIndex (0, 2, 6), false, ((mkRat (599773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [138, 186, 181], ⟨areaIndex (0, 2, 8), false, ((mkRat (756113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [26, 177, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (51637) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [150, 7, 119], ⟨areaIndex (0, 3, 9), true, ((mkRat (447021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [115, 114, 181], ⟨areaIndex (0, 3, 8), false, ((mkRat (94101) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [162, 189, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (673273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [152, 69, 176], ⟨areaIndex (0, 4, 7), true, ((mkRat (36689) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [151, 69, 181], ⟨areaIndex (0, 4, 8), true, ((mkRat (166771) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [38, 69, 182], ⟨areaIndex (0, 4, 9), true, ((mkRat (263699) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [58, 48, 193], ⟨areaIndex (0, 7, 8), false, ((mkRat (161653) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [10, 181, 123], ⟨areaIndex (0, 6, 9), true, ((mkRat (15409) 62500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [184, 10, 163], ⟨areaIndex (0, 7, 8), true, ((mkRat (138201) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [38, 153, 170], ⟨areaIndex (1, 4, 9), true, ((mkRat (33791) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [172, 21, 27], ⟨areaIndex (2, 3, 4), true, ((mkRat (30263) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [56, 21, 151], ⟨areaIndex (2, 6, 8), false, ((mkRat (109629) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [21, 173, 38], ⟨areaIndex (2, 4, 9), true, ((mkRat (195219) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 26, 159], ⟨areaIndex (2, 4, 9), false, ((mkRat (219427) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [56, 201, 26], ⟨areaIndex (4, 8, 9), false, ((mkRat (114121) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [200, 173, 42], ⟨areaIndex (2, 8, 9), false, ((mkRat (70539) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [162, 183, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (196053) 500000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [163, 108, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (4929) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 3, 7, 9, 4) true)) ⟨areaIndex (1, 3, 4), areaIndex (1, 4, 9), areaIndex (1, 3, 9), (mkRat (1023) 1000)⟩, [180, 120], ⟨areaIndex (1, 3, 9), true, ((mkRat (5101) 15625))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [199, 202], ⟨areaIndex (2, 3, 9), true, ((mkRat (34561) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 8, 9) true)) ⟨areaIndex (2, 3, 9), areaIndex (2, 8, 9), areaIndex (2, 3, 8), (mkRat (1023) 1000)⟩, [208, 204], ⟨areaIndex (2, 3, 8), true, ((mkRat (119179) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [199], ⟨areaIndex (1, 2, 4), false, ((mkRat (32237) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [187, 26, 10, 177, 146, 20, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (100351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [46, 27, 69, 111, 192, 147], ⟨areaIndex (4, 6, 7), true, ((mkRat (25401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [46, 27, 69, 111, 184, 211, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (59231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [190, 162, 10, 189, 113, 168, 15], ⟨areaIndex (1, 6, 9), true, ((mkRat (122781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 8, false⟩, [49, 151, 181, 69, 188, 22], ⟨areaIndex (2, 6, 8), true, ((mkRat (25057) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [49, 151, 181, 69, 146, 147, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (68789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 8, 9, true⟩, [49, 151, 181, 69, 10, 159], ⟨areaIndex (6, 8, 9), true, ((mkRat (47001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 1, 4, false⟩, [158, 26, 185, 175, 210, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (426499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [52, 151, 15, 153, 0, 5, 188], ⟨areaIndex (0, 2, 6), true, ((mkRat (319443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [52, 151, 15, 153, 1, 7, 191], ⟨areaIndex (0, 3, 6), true, ((mkRat (149731) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [52, 151, 15, 153, 3, 192, 197], ⟨areaIndex (0, 6, 7), true, ((mkRat (475741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 2, 3, false⟩, [218, 38, 214, 153, 145, 199, 208], ⟨areaIndex (2, 3, 6), true, ((mkRat (311827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 4, 8, false⟩, [56, 151, 215, 21, 56], ⟨areaIndex (4, 6, 8), false, ((mkRat (27221) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 2, false⟩, [56, 159, 26, 201, 5, 188], ⟨areaIndex (0, 2, 9), true, ((mkRat (67347) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 3, true⟩, [56, 159, 26, 201, 4, 46, 190], ⟨areaIndex (0, 3, 9), false, ((mkRat (689297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [56, 159, 26, 201, 20, 147, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (6431) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, true⟩, [202, 38, 173, 21, 4, 46, 225], ⟨areaIndex (0, 3, 6), false, ((mkRat (696259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 4, true⟩, [202, 38, 173, 21, 5, 194], ⟨areaIndex (0, 4, 6), true, ((mkRat (99219) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 8, true⟩, [202, 38, 173, 21, 188, 49, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (299537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 1, 4, true⟩, [202, 38, 173, 21, 179, 198], ⟨areaIndex (1, 4, 6), true, ((mkRat (5409) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, true⟩, [202, 38, 173, 21, 22, 159], ⟨areaIndex (4, 6, 8), true, ((mkRat (185177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 8, 9, false⟩, [202, 38, 173, 21, 26, 203], ⟨areaIndex (6, 8, 9), false, ((mkRat (55899) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [200, 217, 26, 173, 4, 227, 190], ⟨areaIndex (0, 3, 9), false, ((mkRat (13349) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 3, 8, false⟩, [200, 217, 26, 173, 209, 205], ⟨areaIndex (3, 8, 9), true, ((mkRat (33563) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 6, true⟩, [200, 217, 26, 173, 21, 223], ⟨areaIndex (4, 6, 9), false, ((mkRat (104967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [200, 217, 26, 173, 22, 231], ⟨areaIndex (4, 8, 9), true, ((mkRat (4701) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 7, 8, false⟩, [200, 217, 26, 173, 178, 206], ⟨areaIndex (7, 8, 9), true, ((mkRat (119083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [26, 224, 10], ⟨areaIndex (0, 2, 8), true, ((mkRat (104547) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [234, 189, 10], ⟨areaIndex (0, 3, 8), true, ((mkRat (674273) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [212, 228, 221], ⟨areaIndex (0, 4, 7), true, ((mkRat (775783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [231, 228, 181], ⟨areaIndex (0, 4, 8), true, ((mkRat (339681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [38, 228, 196], ⟨areaIndex (0, 4, 9), true, ((mkRat (268991) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [50, 27, 230], ⟨areaIndex (1, 3, 6), false, ((mkRat (428743) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [231, 230, 15], ⟨areaIndex (1, 4, 8), true, ((mkRat (206701) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [52, 231, 15], ⟨areaIndex (1, 4, 6), false, ((mkRat (172469) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [38, 230, 214], ⟨areaIndex (1, 4, 9), true, ((mkRat (175503) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [222, 21, 27], ⟨areaIndex (2, 3, 4), true, ((mkRat (497827) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [56, 21, 231], ⟨areaIndex (2, 6, 8), false, ((mkRat (433503) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [56, 26, 236], ⟨areaIndex (2, 4, 9), false, ((mkRat (5383) 12500))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [249, 21, 38], ⟨areaIndex (2, 6, 9), false, ((mkRat (1529) 6250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [150, 234, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (249357) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [234, 183, 217], ⟨areaIndex (3, 6, 8), true, ((mkRat (98527) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [40, 236, 237], ⟨areaIndex (4, 7, 8), true, ((mkRat (400123) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [237, 213, 217], ⟨areaIndex (6, 7, 8), true, ((mkRat (331547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [146, 2, 240, 1, 46], ⟨areaIndex (0, 1, 7), true, ((mkRat (67533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [239, 2, 241, 1, 46], ⟨areaIndex (0, 1, 8), true, ((mkRat (86629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [207, 2, 246, 1, 50], ⟨areaIndex (0, 1, 9), true, ((mkRat (266447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [247, 1, 180, 4, 46], ⟨areaIndex (1, 2, 3), true, ((mkRat (261259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [147, 1, 180, 146, 46], ⟨areaIndex (1, 3, 7), true, ((mkRat (31737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 7, 147, 4, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (78671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [150, 260, 226, 7, 233], ⟨areaIndex (3, 4, 7), true, ((mkRat (23481) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [22, 2, 244, 5, 49], ⟨areaIndex (1, 2, 4), true, ((mkRat (78503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [251, 2, 244, 7, 49], ⟨areaIndex (1, 3, 4), true, ((mkRat (1179) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [261, 242, 40, 7, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (39027) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 9⟩), [21, 246, 38, 262, 249], ⟨areaIndex (1, 4, 6), true, ((mkRat (28723) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 9⟩), [235, 50, 264, 265, 246], ⟨areaIndex (3, 4, 6), false, ((mkRat (7289) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [261, 246, 40, 263, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (196243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 6, 7, 9⟩), [235, 51, 40, 265, 246], ⟨areaIndex (4, 6, 7), false, ((mkRat (9123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 9⟩), [201, 27, 21, 267, 235], ⟨areaIndex (2, 3, 4), true, ((mkRat (103959) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 6, 8, 9⟩), [22, 38, 21, 236, 249], ⟨areaIndex (4, 6, 8), true, ((mkRat (190483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [261, 270, 27, 253, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (114653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 8⟩), [215, 113, 15, 219, 229], ⟨areaIndex (1, 2, 6), true, ((mkRat (37257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [252, 113, 15, 220, 229], ⟨areaIndex (1, 3, 6), true, ((mkRat (190727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 7, 8⟩), [15, 221, 113, 254, 229], ⟨areaIndex (1, 6, 7), true, ((mkRat (156087) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [15, 196, 113, 217, 229], ⟨areaIndex (1, 6, 9), true, ((mkRat (123177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 9⟩), [21, 196, 38, 219, 250], ⟨areaIndex (0, 4, 6), true, ((mkRat (5379) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [21, 273, 27, 272, 245], ⟨areaIndex (2, 3, 6), true, ((mkRat (36641) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [250, 243, 183, 272, 277], ⟨areaIndex (1, 6, 9), false, ((mkRat (9459) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [250, 243, 277, 275, 272], ⟨areaIndex (3, 6, 9), false, ((mkRat (200481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [21, 274, 271, 272, 245], ⟨areaIndex (2, 6, 7), true, ((mkRat (45809) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [21, 275, 38, 272, 245], ⟨areaIndex (2, 6, 9), true, ((mkRat (11357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [21, 275, 38, 272, 250], ⟨areaIndex (1, 4, 6), true, ((mkRat (160131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 9⟩), [250, 245, 21, 275, 272], ⟨areaIndex (4, 6, 9), false, ((mkRat (103127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 7, 9⟩), [280, 275, 272, 213, 250], ⟨areaIndex (1, 6, 7), true, ((mkRat (328847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [27, 284, 216, 282, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (24543) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 7, 9⟩), [285, 275, 282, 213, 283], ⟨areaIndex (1, 6, 7), true, ((mkRat (66103) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [21, 213, 281, 285, 283], ⟨areaIndex (2, 6, 7), true, ((mkRat (47139) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 7, 8, 9⟩), [287, 217, 215, 213, 250], ⟨areaIndex (6, 7, 8), true, ((mkRat (339037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 7, 9⟩), [279, 268, 27, 213, 38], ⟨areaIndex (3, 6, 7), false, ((mkRat (196203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 6, 8⟩), [20, 288, 287, 33, 289], ⟨areaIndex (2, 7, 8), true, ((mkRat (339453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 6, 9⟩), [20, 213, 287, 226, 289], ⟨areaIndex (2, 7, 9), true, ((mkRat (126961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 6⟩), [270, 256, 15, 241, 229], ⟨areaIndex (1, 4, 8), true, ((mkRat (86257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 6⟩), [52, 229, 270, 256, 15], ⟨areaIndex (0, 4, 8), false, ((mkRat (185429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [236, 256, 292, 10, 293], ⟨areaIndex (1, 8, 9), true, ((mkRat (5677) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [22, 181, 270, 238, 293], ⟨areaIndex (2, 6, 8), true, ((mkRat (205483) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [22, 181, 270, 238, 248], ⟨areaIndex (0, 4, 8), true, ((mkRat (175789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 6⟩), [248, 293, 22, 181, 270], ⟨areaIndex (0, 2, 8), false, ((mkRat (610489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [22, 10, 26, 296, 297], ⟨areaIndex (4, 8, 9), true, ((mkRat (106419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [22, 10, 26, 296, 203], ⟨areaIndex (0, 2, 8), true, ((mkRat (71161) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [290, 181, 299, 288, 248], ⟨areaIndex (0, 7, 8), true, ((mkRat (42301) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [26, 181, 295, 10, 232], ⟨areaIndex (0, 2, 8), true, ((mkRat (146971) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [297, 232, 295, 10, 181], ⟨areaIndex (2, 8, 9), false, ((mkRat (20309) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [290, 10, 26, 300, 297], ⟨areaIndex (7, 8, 9), true, ((mkRat (30963) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [298, 181, 270, 10, 232], ⟨areaIndex (0, 4, 8), true, ((mkRat (721489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [298, 181, 270, 10, 293], ⟨areaIndex (6, 8, 9), true, ((mkRat (108749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [293, 232, 270, 10, 181], ⟨areaIndex (4, 8, 9), false, ((mkRat (55121) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [306, 195, 253, 10, 304], ⟨areaIndex (7, 8, 9), false, ((mkRat (195427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [10, 288, 181, 303, 232], ⟨areaIndex (0, 7, 8), true, ((mkRat (691573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [248, 52, 22, 15, 270], ⟨areaIndex (1, 2, 8), false, ((mkRat (2747) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [306, 309, 26, 292, 22], ⟨areaIndex (1, 8, 9), false, ((mkRat (80193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [22, 305, 26, 270, 248], ⟨areaIndex (4, 8, 9), true, ((mkRat (107481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 6, 7, 9⟩), [290, 305, 26, 288, 248], ⟨areaIndex (7, 8, 9), true, ((mkRat (157889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [311, 257, 246, 10, 310], ⟨areaIndex (0, 4, 9), true, ((mkRat (140161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 6, 8⟩), [275, 10, 257, 305, 310], ⟨areaIndex (0, 6, 9), true, ((mkRat (252087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [201, 10, 26, 313, 306], ⟨areaIndex (0, 2, 9), true, ((mkRat (80233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 6, 7⟩), [291, 314, 315, 213, 250], ⟨areaIndex (0, 7, 9), true, ((mkRat (455907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [311, 314, 38, 10, 232], ⟨areaIndex (0, 4, 9), true, ((mkRat (140517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 6, 8⟩), [302, 278, 250, 310, 305], ⟨areaIndex (1, 2, 9), false, ((mkRat (502121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 6, 7, 8⟩), [294, 213, 275, 312, 232], ⟨areaIndex (1, 7, 9), true, ((mkRat (40543) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 6, 8⟩), [208, 305, 26, 183, 250], ⟨areaIndex (3, 8, 9), true, ((mkRat (37191) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [226, 311, 320, 40, 307], ⟨areaIndex (3, 4, 9), true, ((mkRat (100837) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [52, 227, 270, 1, 15, 7, 282], ⟨areaIndex (0, 3, 8), false, ((mkRat (57381) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [216, 2, 286, 7, 259, 276, 243], ⟨areaIndex (0, 4, 7), true, ((mkRat (16817) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [259, 317, 226, 2, 319, 7, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (104757) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 6 8), [282, 308, 270, 255, 15, 323, 52], ⟨areaIndex (0, 6, 7), true, ((mkRat (112399) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [27, 316, 38, 260, 321, 325, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (10977) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 9), [258, 10, 208, 256, 324, 301, 318], ⟨areaIndex (0, 3, 8), true, ((mkRat (729793) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [269, 181, 27, 301, 21, 327, 293], ⟨areaIndex (2, 3, 6), true, ((mkRat (93119) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [269, 10, 321, 301, 208, 304, 322], ⟨areaIndex (2, 4, 9), true, ((mkRat (39907) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 6 9), [250, 322, 328, 10, 208, 181, 301], ⟨areaIndex (3, 6, 9), false, ((mkRat (184037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 6 9), [328, 10, 326, 301, 208, 181, 250], ⟨areaIndex (0, 3, 8), true, ((mkRat (448949) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [250, 293, 38, 301, 329, 181, 21], ⟨areaIndex (0, 8, 9), false, ((mkRat (23539) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [21, 10, 38, 301, 329, 181, 250], ⟨areaIndex (0, 4, 8), true, ((mkRat (185319) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [266, 332, 330, 293, 38, 331, 181], ⟨areaIndex (3, 4, 9), false, ((mkRat (54083) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [334, 195, 40, 331, 226, 333, 10], ⟨areaIndex (3, 4, 7), false, ((mkRat (81047) 500000))⟩⟩]⟩, .interval 261 335⟩

def ppmp_node_rmmmmpmmpEndInput : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmpmmpEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmmpEndSignData1 : List SignStep := (ppmp_node_rmmmmpmmpEnd.signs.drop 0).take 8
def ppmp_node_rmmmmpmmpEndFacts1 : List SFact := ppmp_node_rmmmmpmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmpEndFacts0
theorem ppmp_node_rmmmmpmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts0 ppmp_node_rmmmmpmmpEndSignData1 = some ppmp_node_rmmmmpmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmmpmmpEndSignData2 : List SignStep := (ppmp_node_rmmmmpmmpEnd.signs.drop 8).take 8
def ppmp_node_rmmmmpmmpEndFacts2 : List SFact := ppmp_node_rmmmmpmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmpEndFacts1
theorem ppmp_node_rmmmmpmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts1 ppmp_node_rmmmmpmmpEndSignData2 = some ppmp_node_rmmmmpmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmmpmmpEndSignData3 : List SignStep := (ppmp_node_rmmmmpmmpEnd.signs.drop 16).take 6
def ppmp_node_rmmmmpmmpEndFacts3 : List SFact := ppmp_node_rmmmmpmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmpEndFacts2
theorem ppmp_node_rmmmmpmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts2 ppmp_node_rmmmmpmmpEndSignData3 = some ppmp_node_rmmmmpmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts0 ppmp_node_rmmmmpmmpEnd.signs = some ppmp_node_rmmmmpmmpEndFacts3 := by
  let chunks := ppmp_node_rmmmmpmmpEndSignData1 ++ (ppmp_node_rmmmmpmmpEndSignData2 ++ (ppmp_node_rmmmmpmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts0 steps = some ppmp_node_rmmmmpmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmmmmpmmpEndSigns2_checked (ppmp_node_rmmmmpmmpEndSigns3_checked)))

theorem ppmp_node_rmmmmpmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds4_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds5_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds6_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds7_checked :
    (listSlice ppmp_node_rmmmmpmmpEnd.area.seeds (56,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndSeeds_checked : ppmp_node_rmmmmpmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmmpEndSeeds0_checked, ppmp_node_rmmmmpmmpEndSeeds1_checked, ppmp_node_rmmmmpmmpEndSeeds2_checked, ppmp_node_rmmmmpmmpEndSeeds3_checked, ppmp_node_rmmmmpmmpEndSeeds4_checked, ppmp_node_rmmmmpmmpEndSeeds5_checked, ppmp_node_rmmmmpmmpEndSeeds6_checked, ppmp_node_rmmmmpmmpEndSeeds7_checked]

def ppmp_node_rmmmmpmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (21074238653) 125000000000))⟩,
    ⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3251362101) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨29, true, ((mkRat (912696889) 5000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨47, true, ((mkRat (65168566861) 100000000000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨23, false, ((mkRat (40100498667) 200000000000))⟩,
    ⟨28, false, ((mkRat (176383) 200000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨147, false, ((mkRat (307676834109) 500000000000))⟩,
    ⟨148, false, ((mkRat (450645175413) 1000000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581796661469) 1000000000000))⟩,
    ⟨247, false, ((mkRat (77686441231) 100000000000))⟩,
    ⟨248, false, ((mkRat (2224) 3125))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨28, true, ((mkRat (368539) 1000000))⟩,
    ⟨468, false, ((mkRat (132323) 500000))⟩,
    ⟨268, false, ((mkRat (6571) 12500))⟩,
    ⟨18, true, ((mkRat (214549) 1000000))⟩,
    ⟨238, true, ((mkRat (116479) 1000000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨124, true, ((mkRat (120063) 500000))⟩,
    ⟨48, true, ((mkRat (221201) 500000))⟩,
    ⟨49, true, ((mkRat (52009) 125000))⟩,
    ⟨46, true, ((mkRat (191173) 1000000))⟩,
    ⟨348, true, ((mkRat (20939) 62500))⟩,
    ⟨349, true, ((mkRat (37353) 250000))⟩,
    ⟨234, true, ((mkRat (90403) 250000))⟩,
    ⟨468, true, ((mkRat (144889) 1000000))⟩,
    ⟨236, true, ((mkRat (24511) 125000))⟩,
    ⟨278, true, ((mkRat (19053) 125000))⟩,
    ⟨489, true, ((mkRat (14841) 100000))⟩,
    ⟨16, true, ((mkRat (109387) 1000000))⟩,
    ⟨128, true, ((mkRat (87453) 200000))⟩,
    ⟨36, true, ((mkRat (431871) 1000000))⟩,
    ⟨136, true, ((mkRat (230569) 1000000))⟩,
    ⟨138, true, ((mkRat (345199) 1000000))⟩,
    ⟨236, true, ((mkRat (236103) 1000000))⟩,
    ⟨269, true, ((mkRat (5219) 31250))⟩,
    ⟨79, true, ((mkRat (222431) 1000000))⟩,
    ⟨29, true, ((mkRat (138953) 500000))⟩,
    ⟨369, true, ((mkRat (51309) 500000))⟩,
    ⟨68, true, ((mkRat (132353) 500000))⟩,
    ⟨368, true, ((mkRat (331967) 1000000))⟩,
    ⟨69, true, ((mkRat (10359) 50000))⟩,
    ⟨79, true, ((mkRat (138257) 500000))⟩,
    ⟨24, false, ((mkRat (828001) 1000000))⟩,
    ⟨28, true, ((mkRat (231953) 500000))⟩,
    ⟨38, true, ((mkRat (539757) 1000000))⟩,
    ⟨49, true, ((mkRat (491353) 1000000))⟩,
    ⟨78, true, ((mkRat (231257) 500000))⟩,
    ⟨148, true, ((mkRat (330889) 1000000))⟩,
    ⟨234, true, ((mkRat (422103) 1000000))⟩,
    ⟨249, true, ((mkRat (22063) 62500))⟩,
    ⟨289, false, ((mkRat (105131) 500000))⟩,
    ⟨249, false, ((mkRat (47027) 100000))⟩,
    ⟨489, false, ((mkRat (33209) 125000))⟩,
    ⟨268, true, ((mkRat (22063) 62500))⟩,
    ⟨348, true, ((mkRat (195411) 500000))⟩,
    ⟨239, true, ((mkRat (228063) 1000000))⟩,
    ⟨238, true, ((mkRat (45297) 250000))⟩,
    ⟨124, false, ((mkRat (577897) 1000000))⟩,
    ⟨379, true, ((mkRat (4933) 50000))⟩,
    ⟨679, true, ((mkRat (27837) 250000))⟩,
    ⟨146, true, ((mkRat (103133) 1000000))⟩,
    ⟨367, true, ((mkRat (118853) 1000000))⟩,
    ⟨36, true, ((mkRat (552119) 1000000))⟩,
    ⟨67, true, ((mkRat (211983) 500000))⟩,
    ⟨16, true, ((mkRat (37147) 250000))⟩,
    ⟨36, false, ((mkRat (348739) 500000))⟩,
    ⟨368, false, ((mkRat (539279) 1000000))⟩,
    ⟨468, true, ((mkRat (30549) 200000))⟩,
    ⟨268, false, ((mkRat (93187) 200000))⟩,
    ⟨29, true, ((mkRat (141777) 500000))⟩,
    ⟨49, false, ((mkRat (84767) 125000))⟩,
    ⟨149, false, ((mkRat (21963) 50000))⟩,
    ⟨68, false, ((mkRat (84901) 250000))⟩,
    ⟨468, true, ((mkRat (166593) 1000000))⟩,
    ⟨689, false, ((mkRat (142203) 1000000))⟩,
    ⟨39, false, ((mkRat (690021) 1000000))⟩,
    ⟨349, false, ((mkRat (139841) 500000))⟩,
    ⟨389, true, ((mkRat (4097) 40000))⟩,
    ⟨489, true, ((mkRat (171773) 1000000))⟩,
    ⟨39, true, ((mkRat (366641) 1000000))⟩,
    ⟨369, true, ((mkRat (14577) 100000))⟩,
    ⟨238, true, ((mkRat (49807) 250000))⟩,
    ⟨247, true, ((mkRat (21113) 50000))⟩,
    ⟨28, true, ((mkRat (234777) 500000))⟩,
    ⟨38, true, ((mkRat (281033) 500000))⟩,
    ⟨47, true, ((mkRat (708139) 1000000))⟩,
    ⟨48, true, ((mkRat (77809) 125000))⟩,
    ⟨134, true, ((mkRat (213351) 500000))⟩,
    ⟨148, true, ((mkRat (181363) 500000))⟩,
    ⟨268, false, ((mkRat (452087) 1000000))⟩,
    ⟨249, false, ((mkRat (446907) 1000000))⟩,
    ⟨269, false, ((mkRat (260907) 1000000))⟩,
    ⟨348, true, ((mkRat (42361) 100000))⟩,
    ⟨478, true, ((mkRat (357773) 1000000))⟩,
    ⟨678, true, ((mkRat (74337) 250000))⟩,
    ⟨18, true, ((mkRat (156129) 500000))⟩,
    ⟨123, true, ((mkRat (54007) 250000))⟩,
    ⟨37, true, ((mkRat (152773) 1000000))⟩,
    ⟨347, true, ((mkRat (168731) 1000000))⟩,
    ⟨134, true, ((mkRat (515491) 1000000))⟩,
    ⟨348, true, ((mkRat (91637) 200000))⟩,
    ⟨349, true, ((mkRat (88211) 500000))⟩,
    ⟨468, true, ((mkRat (45041) 250000))⟩,
    ⟨467, true, ((mkRat (25003) 250000))⟩,
    ⟨146, true, ((mkRat (6559) 50000))⟩,
    ⟨128, true, ((mkRat (104039) 200000))⟩,
    ⟨189, true, ((mkRat (117433) 1000000))⟩,
    ⟨178, true, ((mkRat (400063) 1000000))⟩,
    ⟨268, true, ((mkRat (18031) 50000))⟩,
    ⟨128, false, ((mkRat (96571) 125000))⟩,
    ⟨489, true, ((mkRat (89913) 500000))⟩,
    ⟨29, true, ((mkRat (295573) 1000000))⟩,
    ⟨279, true, ((mkRat (200361) 1000000))⟩,
    ⟨389, true, ((mkRat (33313) 250000))⟩,
    ⟨789, true, ((mkRat (27777) 250000))⟩,
    ⟨236, true, ((mkRat (27913) 100000))⟩,
    ⟨38, true, ((mkRat (593221) 1000000))⟩,
    ⟨267, true, ((mkRat (271167) 1000000))⟩,
    ⟨78, true, ((mkRat (62541) 125000))⟩,
    ⟨136, true, ((mkRat (78673) 250000))⟩,
    ⟨167, true, ((mkRat (49637) 200000))⟩,
    ⟨169, true, ((mkRat (11373) 100000))⟩,
    ⟨138, true, ((mkRat (502713) 1000000))⟩,
    ⟨236, true, ((mkRat (9319) 31250))⟩,
    ⟨269, true, ((mkRat (102219) 500000))⟩,
    ⟨368, true, ((mkRat (341933) 1000000))⟩,
    ⟨129, true, ((mkRat (322599) 1000000))⟩,
    ⟨67, true, ((mkRat (88519) 200000))⟩,
    ⟨29, true, ((mkRat (33037) 100000))⟩,
    ⟨278, true, ((mkRat (9737) 40000))⟩,
    ⟨124, true, ((mkRat (300201) 1000000))⟩,
    ⟨134, true, ((mkRat (286063) 500000))⟩,
    ⟨68, true, ((mkRat (295747) 1000000))⟩,
    ⟨69, true, ((mkRat (9729) 40000))⟩,
    ⟨369, true, ((mkRat (82927) 500000))⟩,
    ⟨79, true, ((mkRat (43587) 125000))⟩,
    ⟨189, true, ((mkRat (141263) 1000000))⟩,
    ⟨26, false, ((mkRat (599773) 1000000))⟩,
    ⟨28, false, ((mkRat (756113) 1000000))⟩,
    ⟨28, true, ((mkRat (51637) 100000))⟩,
    ⟨39, true, ((mkRat (447021) 1000000))⟩,
    ⟨38, false, ((mkRat (94101) 100000))⟩,
    ⟨38, true, ((mkRat (673273) 1000000))⟩,
    ⟨47, true, ((mkRat (36689) 50000))⟩,
    ⟨48, true, ((mkRat (166771) 250000))⟩,
    ⟨49, true, ((mkRat (263699) 500000))⟩,
    ⟨78, false, ((mkRat (161653) 200000))⟩,
    ⟨69, true, ((mkRat (15409) 62500))⟩,
    ⟨78, true, ((mkRat (138201) 250000))⟩,
    ⟨149, true, ((mkRat (33791) 100000))⟩,
    ⟨234, true, ((mkRat (30263) 62500))⟩,
    ⟨268, false, ((mkRat (109629) 250000))⟩,
    ⟨249, true, ((mkRat (195219) 500000))⟩,
    ⟨249, false, ((mkRat (219427) 500000))⟩,
    ⟨489, false, ((mkRat (114121) 500000))⟩,
    ⟨289, false, ((mkRat (70539) 500000))⟩,
    ⟨368, true, ((mkRat (196053) 500000))⟩,
    ⟨678, true, ((mkRat (4929) 15625))⟩,
    ⟨139, true, ((mkRat (5101) 15625))⟩,
    ⟨239, true, ((mkRat (34561) 125000))⟩,
    ⟨238, true, ((mkRat (119179) 500000))⟩,
    ⟨124, false, ((mkRat (32237) 62500))⟩,
    ⟨379, true, ((mkRat (100351) 1000000))⟩,
    ⟨467, true, ((mkRat (25401) 250000))⟩,
    ⟨679, true, ((mkRat (59231) 500000))⟩,
    ⟨169, true, ((mkRat (122781) 1000000))⟩,
    ⟨268, true, ((mkRat (25057) 62500))⟩,
    ⟨367, true, ((mkRat (68789) 500000))⟩,
    ⟨689, true, ((mkRat (47001) 500000))⟩,
    ⟨149, false, ((mkRat (426499) 1000000))⟩,
    ⟨26, true, ((mkRat (319443) 1000000))⟩,
    ⟨36, true, ((mkRat (149731) 250000))⟩,
    ⟨67, true, ((mkRat (475741) 1000000))⟩,
    ⟨236, true, ((mkRat (311827) 1000000))⟩,
    ⟨468, false, ((mkRat (27221) 125000))⟩,
    ⟨29, true, ((mkRat (67347) 200000))⟩,
    ⟨39, false, ((mkRat (689297) 1000000))⟩,
    ⟨379, true, ((mkRat (6431) 62500))⟩,
    ⟨36, false, ((mkRat (696259) 1000000))⟩,
    ⟨46, true, ((mkRat (99219) 500000))⟩,
    ⟨68, false, ((mkRat (299537) 1000000))⟩,
    ⟨146, true, ((mkRat (5409) 40000))⟩,
    ⟨468, true, ((mkRat (185177) 1000000))⟩,
    ⟨689, false, ((mkRat (55899) 500000))⟩,
    ⟨39, false, ((mkRat (13349) 20000))⟩,
    ⟨389, true, ((mkRat (33563) 250000))⟩,
    ⟨469, false, ((mkRat (104967) 1000000))⟩,
    ⟨489, true, ((mkRat (4701) 25000))⟩,
    ⟨789, true, ((mkRat (119083) 1000000))⟩,
    ⟨28, true, ((mkRat (104547) 200000))⟩,
    ⟨38, true, ((mkRat (674273) 1000000))⟩,
    ⟨47, true, ((mkRat (775783) 1000000))⟩,
    ⟨48, true, ((mkRat (339681) 500000))⟩,
    ⟨49, true, ((mkRat (268991) 500000))⟩,
    ⟨136, false, ((mkRat (428743) 1000000))⟩,
    ⟨148, true, ((mkRat (206701) 500000))⟩,
    ⟨146, false, ((mkRat (172469) 1000000))⟩,
    ⟨149, true, ((mkRat (175503) 500000))⟩,
    ⟨234, true, ((mkRat (497827) 1000000))⟩,
    ⟨268, false, ((mkRat (433503) 1000000))⟩,
    ⟨249, false, ((mkRat (5383) 12500))⟩,
    ⟨269, false, ((mkRat (1529) 6250))⟩,
    ⟨348, true, ((mkRat (249357) 500000))⟩,
    ⟨368, true, ((mkRat (98527) 250000))⟩,
    ⟨478, true, ((mkRat (400123) 1000000))⟩,
    ⟨678, true, ((mkRat (331547) 1000000))⟩,
    ⟨17, true, ((mkRat (67533) 200000))⟩,
    ⟨18, true, ((mkRat (86629) 250000))⟩,
    ⟨19, true, ((mkRat (266447) 1000000))⟩,
    ⟨123, true, ((mkRat (261259) 1000000))⟩,
    ⟨137, true, ((mkRat (31737) 200000))⟩,
    ⟨37, true, ((mkRat (78671) 500000))⟩,
    ⟨347, true, ((mkRat (23481) 125000))⟩,
    ⟨124, true, ((mkRat (78503) 250000))⟩,
    ⟨134, true, ((mkRat (1179) 2000))⟩,
    ⟨349, true, ((mkRat (39027) 200000))⟩,
    ⟨146, true, ((mkRat (28723) 200000))⟩,
    ⟨346, false, ((mkRat (7289) 62500))⟩,
    ⟨349, true, ((mkRat (196243) 1000000))⟩,
    ⟨467, false, ((mkRat (9123) 62500))⟩,
    ⟨234, true, ((mkRat (103959) 200000))⟩,
    ⟨468, true, ((mkRat (190483) 1000000))⟩,
    ⟨467, true, ((mkRat (114653) 1000000))⟩,
    ⟨126, true, ((mkRat (37257) 125000))⟩,
    ⟨136, true, ((mkRat (190727) 500000))⟩,
    ⟨167, true, ((mkRat (156087) 500000))⟩,
    ⟨169, true, ((mkRat (123177) 1000000))⟩,
    ⟨46, true, ((mkRat (5379) 25000))⟩,
    ⟨236, true, ((mkRat (36641) 100000))⟩,
    ⟨169, false, ((mkRat (9459) 62500))⟩,
    ⟨369, false, ((mkRat (200481) 1000000))⟩,
    ⟨267, true, ((mkRat (45809) 125000))⟩,
    ⟨269, true, ((mkRat (11357) 50000))⟩,
    ⟨146, true, ((mkRat (160131) 1000000))⟩,
    ⟨469, false, ((mkRat (103127) 1000000))⟩,
    ⟨167, true, ((mkRat (328847) 1000000))⟩,
    ⟨467, true, ((mkRat (24543) 200000))⟩,
    ⟨167, true, ((mkRat (66103) 200000))⟩,
    ⟨267, true, ((mkRat (47139) 125000))⟩,
    ⟨678, true, ((mkRat (339037) 1000000))⟩,
    ⟨367, false, ((mkRat (196203) 1000000))⟩,
    ⟨278, true, ((mkRat (339453) 1000000))⟩,
    ⟨279, true, ((mkRat (126961) 500000))⟩,
    ⟨148, true, ((mkRat (86257) 200000))⟩,
    ⟨48, false, ((mkRat (185429) 250000))⟩,
    ⟨189, true, ((mkRat (5677) 40000))⟩,
    ⟨268, true, ((mkRat (205483) 500000))⟩,
    ⟨48, true, ((mkRat (175789) 250000))⟩,
    ⟨28, false, ((mkRat (610489) 1000000))⟩,
    ⟨489, true, ((mkRat (106419) 500000))⟩,
    ⟨28, true, ((mkRat (71161) 125000))⟩,
    ⟨78, true, ((mkRat (42301) 62500))⟩,
    ⟨28, true, ((mkRat (146971) 250000))⟩,
    ⟨289, false, ((mkRat (20309) 200000))⟩,
    ⟨789, true, ((mkRat (30963) 200000))⟩,
    ⟨48, true, ((mkRat (721489) 1000000))⟩,
    ⟨689, true, ((mkRat (108749) 1000000))⟩,
    ⟨489, false, ((mkRat (55121) 250000))⟩,
    ⟨789, false, ((mkRat (195427) 1000000))⟩,
    ⟨78, true, ((mkRat (691573) 1000000))⟩,
    ⟨128, false, ((mkRat (2747) 4000))⟩,
    ⟨189, false, ((mkRat (80193) 500000))⟩,
    ⟨489, true, ((mkRat (107481) 500000))⟩,
    ⟨789, true, ((mkRat (157889) 1000000))⟩,
    ⟨49, true, ((mkRat (140161) 250000))⟩,
    ⟨69, true, ((mkRat (252087) 1000000))⟩,
    ⟨29, true, ((mkRat (80233) 200000))⟩,
    ⟨79, true, ((mkRat (455907) 1000000))⟩,
    ⟨49, true, ((mkRat (140517) 250000))⟩,
    ⟨129, false, ((mkRat (502121) 1000000))⟩,
    ⟨179, true, ((mkRat (40543) 125000))⟩,
    ⟨389, true, ((mkRat (37191) 200000))⟩,
    ⟨349, true, ((mkRat (100837) 500000))⟩,
    ⟨38, false, ((mkRat (57381) 62500))⟩,
    ⟨47, true, ((mkRat (16817) 20000))⟩,
    ⟨139, true, ((mkRat (104757) 250000))⟩,
    ⟨67, true, ((mkRat (112399) 200000))⟩,
    ⟨369, true, ((mkRat (10977) 62500))⟩,
    ⟨38, true, ((mkRat (729793) 1000000))⟩,
    ⟨236, true, ((mkRat (93119) 250000))⟩,
    ⟨249, true, ((mkRat (39907) 100000))⟩,
    ⟨369, false, ((mkRat (184037) 1000000))⟩,
    ⟨38, true, ((mkRat (448949) 500000))⟩,
    ⟨89, false, ((mkRat (23539) 250000))⟩,
    ⟨48, true, ((mkRat (185319) 250000))⟩,
    ⟨349, false, ((mkRat (54083) 250000))⟩,
    ⟨347, false, ((mkRat (81047) 500000))⟩]
theorem ppmp_node_rmmmmpmmpEndRecords_eq : ppmp_node_rmmmmpmmpEndRecords = ppmp_node_rmmmmpmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmmpEndArea0_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea1_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea2_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea3_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea4_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea5_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea6_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea7_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea8_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea9_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea10_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea11_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea12_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea13_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea14_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea15_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea16_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea17_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea18_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea19_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea20_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea21_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea22_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea23_checked :
    ppmp_node_rmmmmpmmpEnd.area.checkSlice .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 ppmp_node_rmmmmpmmpEndRecords (276,1) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmpEndArea_checked :
    ppmp_node_rmmmmpmmpEnd.area.check .ppmp ppmp_node_rmmmmpmmpEndInput ppmp_node_rmmmmpmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 1)] ppmp_node_rmmmmpmmpEndRecords_eq (by decide +kernel) ppmp_node_rmmmmpmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmmpEndArea0_checked, ppmp_node_rmmmmpmmpEndArea1_checked, ppmp_node_rmmmmpmmpEndArea2_checked, ppmp_node_rmmmmpmmpEndArea3_checked, ppmp_node_rmmmmpmmpEndArea4_checked, ppmp_node_rmmmmpmmpEndArea5_checked, ppmp_node_rmmmmpmmpEndArea6_checked, ppmp_node_rmmmmpmmpEndArea7_checked, ppmp_node_rmmmmpmmpEndArea8_checked, ppmp_node_rmmmmpmmpEndArea9_checked, ppmp_node_rmmmmpmmpEndArea10_checked, ppmp_node_rmmmmpmmpEndArea11_checked, ppmp_node_rmmmmpmmpEndArea12_checked, ppmp_node_rmmmmpmmpEndArea13_checked, ppmp_node_rmmmmpmmpEndArea14_checked, ppmp_node_rmmmmpmmpEndArea15_checked, ppmp_node_rmmmmpmmpEndArea16_checked, ppmp_node_rmmmmpmmpEndArea17_checked, ppmp_node_rmmmmpmmpEndArea18_checked, ppmp_node_rmmmmpmmpEndArea19_checked, ppmp_node_rmmmmpmmpEndArea20_checked, ppmp_node_rmmmmpmmpEndArea21_checked, ppmp_node_rmmmmpmmpEndArea22_checked, ppmp_node_rmmmmpmmpEndArea23_checked]

theorem ppmp_node_rmmmmpmmpEnd_checked : ppmp_node_rmmmmpmmpEnd.check .ppmp ppmp_node_rmmmmpmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmmmpmmpEndSigns_checked ppmp_node_rmmmmpmmpEndArea_checked
  rw [← ppmp_node_rmmmmpmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmmpmmp : Branch :=
  .area ppmp_node_rmmmmpmmpEnd

theorem ppmp_node_rmmmmpmmp_checked : ppmp_node_rmmmmpmmp.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmpmmpEnd.check .ppmp ppmp_node_rmmmmpmmpEndInput (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmpmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
