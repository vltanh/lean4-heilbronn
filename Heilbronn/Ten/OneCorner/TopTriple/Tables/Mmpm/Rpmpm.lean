module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (9024186031) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-15819592657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 6) false ((mkRat (9023686031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2616218543) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-15819592657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-19310368833) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (572249491) 6250000000)),
    .box (1, 7, 8) false ((mkRat (3299690539) 250000000000)),
    .box (2, 4, 8) false ((mkRat (572249491) 6250000000)),
    .box (2, 7, 9) true ((mkRat (3299690539) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 3, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 3, 4, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 1, 3, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 2, 3, 4, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), true)⟩ false ((mkRat (57994315693) 100000000000)),
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (314549183877) 500000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (918456253) 3906250000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (57994315693) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 4, 8) false .box, ((mkRat (270397605169) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [31, 19, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [38, 25, 13], ⟨areaIndex (1, 4, 6), false, ((mkRat (88699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 8⟩), [2, 8, 3, 7, 35], ⟨areaIndex (0, 1, 6), true, ((mkRat (18989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [36, 42, 16, 0, 4], ⟨areaIndex (1, 3, 6), false, ((mkRat (67233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [21, 10, 23, 9, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (31583) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [17, 23, 18, 21, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [17, 1, 11, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [17, 28, 47, 27, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 6⟩), [19, 2, 9, 7, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (180093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [22, 2, 14, 5, 37], ⟨areaIndex (0, 7, 9), true, ((mkRat (182659) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 8), [20, 2, 13, 5, 46, 7, 35], ⟨areaIndex (1, 3, 6), true, ((mkRat (96927) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 6 8), [25, 2, 13, 6, 12, 7, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (102797) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 6 8), [25, 2, 13, 6, 12, 7, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (336061) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 6 8 9), [13, 51, 29, 2, 15, 7, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (16409) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [16, 54, 20, 6, 47, 7, 31], ⟨areaIndex (4, 6, 8), true, ((mkRat (113261) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [24, 0, 7, 48, 6, 52, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (303607) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 7 8 9), [21, 55, 23, 50, 22, 13, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (40831) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 6), [4, 13, 16, 3, 57, 46, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (58429) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [44, 47, 13, 4, 3, 16, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (184721) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 47, 54, 16, 60, 17, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (173109) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 56, 4, 13, 1, 20, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (216357) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 27, 4, 14, 1, 22, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (57499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 4, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 4, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [47, 4, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (43229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 62, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (241233) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [16, 52, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (15389) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [17, 68, 37], ⟨areaIndex (1, 4, 7), true, ((mkRat (143943) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [56, 53, 13], ⟨areaIndex (1, 4, 8), true, ((mkRat (82371) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [21, 20, 61], ⟨areaIndex (3, 6, 7), true, ((mkRat (359109) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [21, 23, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (87331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 3, true⟩, [31, 71, 7, 59, 31], ⟨areaIndex (0, 3, 6), false, ((mkRat (459257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [31, 71, 7, 59, 4, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (165511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [31, 71, 7, 59, 64, 17], ⟨areaIndex (4, 6, 7), true, ((mkRat (179391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 4, true⟩, [31, 21, 67, 66, 4, 64], ⟨areaIndex (0, 4, 8), true, ((mkRat (337637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 7, true⟩, [31, 21, 67, 66, 31], ⟨areaIndex (3, 7, 8), false, ((mkRat (42551) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [31, 21, 67, 66, 64, 17], ⟨areaIndex (4, 7, 8), true, ((mkRat (44197) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [31, 21, 67, 66, 63, 72], ⟨areaIndex (7, 8, 9), true, ((mkRat (208397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 8, true⟩, [34, 56, 62, 74, 67, 78], ⟨areaIndex (6, 7, 8), true, ((mkRat (174779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 0, 4, true⟩, [35, 80, 62, 7, 64, 76], ⟨areaIndex (0, 4, 6), true, ((mkRat (190463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 1, 4, true⟩, [35, 80, 62, 7, 1, 69, 70], ⟨areaIndex (1, 4, 6), true, ((mkRat (216837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 7), 6, 3, 7, true⟩, [35, 80, 62, 7, 31, 77], ⟨areaIndex (3, 6, 7), false, ((mkRat (459337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [38, 56, 13, 82, 0, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (382319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 3, false⟩, [83, 80, 21, 20, 84, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (22537) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 0, 6, false⟩, [83, 80, 21, 20, 73, 7], ⟨areaIndex (0, 6, 8), false, ((mkRat (254461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [40, 79, 23, 21, 17, 49], ⟨areaIndex (3, 4, 8), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [40, 79, 23, 21, 16, 75, 26], ⟨areaIndex (4, 6, 8), true, ((mkRat (27227) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [41, 79, 28, 27, 17, 87], ⟨areaIndex (3, 4, 9), true, ((mkRat (134427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [71, 84, 7], ⟨areaIndex (0, 3, 7), true, ((mkRat (208607) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [31, 84, 7], ⟨areaIndex (3, 6, 7), false, ((mkRat (436047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [88, 81, 62], ⟨areaIndex (0, 4, 8), true, ((mkRat (366709) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [7, 62, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (60517) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [38, 88, 13], ⟨areaIndex (1, 4, 6), false, ((mkRat (311661) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [91, 21, 20], ⟨areaIndex (6, 7, 8), false, ((mkRat (250047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [90, 1, 64, 0, 30], ⟨areaIndex (0, 1, 7), true, ((mkRat (47507) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [85, 1, 92, 0, 30], ⟨areaIndex (0, 1, 8), true, ((mkRat (161951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [84, 96, 0, 7, 31], ⟨areaIndex (0, 1, 6), true, ((mkRat (1257) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 7, 84, 64, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (403331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [87, 90, 21, 4, 39], ⟨areaIndex (0, 3, 8), true, ((mkRat (15499) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [89, 100, 23, 4, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (141337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 4, 8⟩), [88, 98, 13, 99, 86], ⟨areaIndex (1, 4, 6), true, ((mkRat (127503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 7⟩), [21, 62, 20, 93, 95], ⟨areaIndex (0, 3, 8), true, ((mkRat (130267) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [102, 103, 88, 0, 13, 4, 73], ⟨areaIndex (1, 4, 8), true, ((mkRat (228881) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [102, 103, 88, 0, 13, 4, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (388743) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 6 8), [88, 96, 13, 64, 104, 7, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (13017) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [16, 106, 20, 64, 101, 7, 31], ⟨areaIndex (4, 6, 8), true, ((mkRat (14213) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [98, 101, 13, 4, 97, 16, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (221847) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 101, 106, 16, 108, 17, 30], ⟨areaIndex (6, 7, 8), true, ((mkRat (21777) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 107, 4, 13, 1, 20, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (58547) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [21, 31, 103], ⟨areaIndex (0, 7, 8), false, ((mkRat (69729) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [21, 20, 109], ⟨areaIndex (3, 6, 7), true, ((mkRat (40377) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [31, 112, 7, 105, 103, 111], ⟨areaIndex (0, 6, 8), false, ((mkRat (227181) 1000000))⟩⟩]⟩, .interval 110 113⟩

def mmpm_node_rpmpmEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))

def mmpm_node_rpmpmEndSignData1 : List SignStep := (mmpm_node_rpmpmEnd.signs.drop 0).take 8
def mmpm_node_rpmpmEndFacts1 : List SFact := mmpm_node_rpmpmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpmEndFacts0
theorem mmpm_node_rpmpmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts0 mmpm_node_rpmpmEndSignData1 = some mmpm_node_rpmpmEndFacts1 := by
  decide +kernel

def mmpm_node_rpmpmEndSignData2 : List SignStep := (mmpm_node_rpmpmEnd.signs.drop 8).take 8
def mmpm_node_rpmpmEndFacts2 : List SFact := mmpm_node_rpmpmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpmEndFacts1
theorem mmpm_node_rpmpmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts1 mmpm_node_rpmpmEndSignData2 = some mmpm_node_rpmpmEndFacts2 := by
  decide +kernel

def mmpm_node_rpmpmEndSignData3 : List SignStep := (mmpm_node_rpmpmEnd.signs.drop 16).take 8
def mmpm_node_rpmpmEndFacts3 : List SFact := mmpm_node_rpmpmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpmEndFacts2
theorem mmpm_node_rpmpmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts2 mmpm_node_rpmpmEndSignData3 = some mmpm_node_rpmpmEndFacts3 := by
  decide +kernel

def mmpm_node_rpmpmEndSignData4 : List SignStep := (mmpm_node_rpmpmEnd.signs.drop 24).take 7
def mmpm_node_rpmpmEndFacts4 : List SFact := mmpm_node_rpmpmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmpmEndFacts3
theorem mmpm_node_rpmpmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts3 mmpm_node_rpmpmEndSignData4 = some mmpm_node_rpmpmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpmpmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts0 mmpm_node_rpmpmEnd.signs = some mmpm_node_rpmpmEndFacts4 := by
  let chunks := mmpm_node_rpmpmEndSignData1 ++ (mmpm_node_rpmpmEndSignData2 ++ (mmpm_node_rpmpmEndSignData3 ++ (mmpm_node_rpmpmEndSignData4)))
  have hSteps : chunks = mmpm_node_rpmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts0 steps = some mmpm_node_rpmpmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpmpmEndSigns1_checked (replaySigns_compose mmpm_node_rpmpmEndSigns2_checked (replaySigns_compose mmpm_node_rpmpmEndSigns3_checked (mmpm_node_rpmpmEndSigns4_checked))))

theorem mmpm_node_rpmpmEndSeeds0_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds1_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds2_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds3_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds4_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds5_checked :
    (listSlice mmpm_node_rpmpmEnd.area.seeds (40,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndSeeds_checked : mmpm_node_rpmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpmEndSeeds0_checked, mmpm_node_rpmpmEndSeeds1_checked, mmpm_node_rpmpmEndSeeds2_checked, mmpm_node_rpmpmEndSeeds3_checked, mmpm_node_rpmpmEndSeeds4_checked, mmpm_node_rpmpmEndSeeds5_checked]

def mmpm_node_rpmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (918456253) 3906250000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨78, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨148, false, ((mkRat (270397605169) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨36, false, ((mkRat (269683) 500000))⟩,
    ⟨146, false, ((mkRat (88699) 250000))⟩,
    ⟨16, true, ((mkRat (18989) 200000))⟩,
    ⟨136, false, ((mkRat (67233) 200000))⟩,
    ⟨138, true, ((mkRat (31583) 200000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨167, true, ((mkRat (180093) 1000000))⟩,
    ⟨79, true, ((mkRat (182659) 1000000))⟩,
    ⟨136, true, ((mkRat (96927) 500000))⟩,
    ⟨146, true, ((mkRat (102797) 500000))⟩,
    ⟨78, true, ((mkRat (336061) 1000000))⟩,
    ⟨169, true, ((mkRat (16409) 125000))⟩,
    ⟨468, true, ((mkRat (113261) 1000000))⟩,
    ⟨46, true, ((mkRat (303607) 1000000))⟩,
    ⟨789, true, ((mkRat (40831) 250000))⟩,
    ⟨36, true, ((mkRat (58429) 200000))⟩,
    ⟨68, true, ((mkRat (184721) 1000000))⟩,
    ⟨678, true, ((mkRat (173109) 1000000))⟩,
    ⟨68, true, ((mkRat (216357) 1000000))⟩,
    ⟨79, true, ((mkRat (57499) 250000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨38, true, ((mkRat (43229) 200000))⟩,
    ⟨78, true, ((mkRat (241233) 500000))⟩,
    ⟨134, true, ((mkRat (15389) 31250))⟩,
    ⟨147, true, ((mkRat (143943) 500000))⟩,
    ⟨148, true, ((mkRat (82371) 200000))⟩,
    ⟨367, true, ((mkRat (359109) 1000000))⟩,
    ⟨379, true, ((mkRat (87331) 250000))⟩,
    ⟨36, false, ((mkRat (459257) 1000000))⟩,
    ⟨46, true, ((mkRat (165511) 500000))⟩,
    ⟨467, true, ((mkRat (179391) 500000))⟩,
    ⟨48, true, ((mkRat (337637) 500000))⟩,
    ⟨378, false, ((mkRat (42551) 200000))⟩,
    ⟨478, true, ((mkRat (44197) 100000))⟩,
    ⟨789, true, ((mkRat (208397) 1000000))⟩,
    ⟨678, true, ((mkRat (174779) 1000000))⟩,
    ⟨46, true, ((mkRat (190463) 500000))⟩,
    ⟨146, true, ((mkRat (216837) 1000000))⟩,
    ⟨367, false, ((mkRat (459337) 1000000))⟩,
    ⟨36, true, ((mkRat (382319) 1000000))⟩,
    ⟨38, true, ((mkRat (22537) 100000))⟩,
    ⟨68, false, ((mkRat (254461) 1000000))⟩,
    ⟨348, true, ((mkRat (134279) 1000000))⟩,
    ⟨468, true, ((mkRat (27227) 200000))⟩,
    ⟨349, true, ((mkRat (134427) 1000000))⟩,
    ⟨37, true, ((mkRat (208607) 250000))⟩,
    ⟨367, false, ((mkRat (436047) 1000000))⟩,
    ⟨48, true, ((mkRat (366709) 500000))⟩,
    ⟨78, true, ((mkRat (60517) 125000))⟩,
    ⟨146, false, ((mkRat (311661) 1000000))⟩,
    ⟨678, false, ((mkRat (250047) 1000000))⟩,
    ⟨17, true, ((mkRat (47507) 125000))⟩,
    ⟨18, true, ((mkRat (161951) 500000))⟩,
    ⟨16, true, ((mkRat (1257) 6250))⟩,
    ⟨46, true, ((mkRat (403331) 1000000))⟩,
    ⟨38, true, ((mkRat (15499) 62500))⟩,
    ⟨348, true, ((mkRat (141337) 1000000))⟩,
    ⟨146, true, ((mkRat (127503) 500000))⟩,
    ⟨38, true, ((mkRat (130267) 500000))⟩,
    ⟨148, true, ((mkRat (228881) 500000))⟩,
    ⟨36, true, ((mkRat (388743) 1000000))⟩,
    ⟨78, true, ((mkRat (13017) 25000))⟩,
    ⟨468, true, ((mkRat (14213) 100000))⟩,
    ⟨68, true, ((mkRat (221847) 1000000))⟩,
    ⟨678, true, ((mkRat (21777) 100000))⟩,
    ⟨68, true, ((mkRat (58547) 250000))⟩,
    ⟨78, false, ((mkRat (69729) 125000))⟩,
    ⟨367, true, ((mkRat (40377) 100000))⟩,
    ⟨68, false, ((mkRat (227181) 1000000))⟩]
theorem mmpm_node_rpmpmEndRecords_eq : mmpm_node_rpmpmEndRecords = mmpm_node_rpmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmpmEndArea0_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea1_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea2_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea3_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea4_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea5_checked :
    mmpm_node_rpmpmEnd.area.checkSlice .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 mmpm_node_rpmpmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmpmEndArea_checked :
    mmpm_node_rpmpmEnd.area.check .mmpm mmpm_node_rpmpmEndInput mmpm_node_rpmpmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12)] mmpm_node_rpmpmEndRecords_eq (by decide +kernel) mmpm_node_rpmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmpmEndArea0_checked, mmpm_node_rpmpmEndArea1_checked, mmpm_node_rpmpmEndArea2_checked, mmpm_node_rpmpmEndArea3_checked, mmpm_node_rpmpmEndArea4_checked, mmpm_node_rpmpmEndArea5_checked]

theorem mmpm_node_rpmpmEnd_checked : mmpm_node_rpmpmEnd.check .mmpm mmpm_node_rpmpmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmpmEndSigns_checked mmpm_node_rpmpmEndArea_checked
  rw [← mmpm_node_rpmpmEndRecords_eq]
  decide +kernel

def mmpm_node_rpmpm : Branch :=
  .area mmpm_node_rpmpmEnd

theorem mmpm_node_rpmpm_checked : mmpm_node_rpmpm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))) = true := by
  change mmpm_node_rpmpmEnd.check .mmpm mmpm_node_rpmpmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))) = true
  rw [mmpm_node_rpmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
