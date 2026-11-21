module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmppmStage0 : Stage :=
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
    .capacity ⟨(1, 3, 8), [6], 9, ((1, 8, 9), true)⟩ true ((mkRat (139071420861) 250000000000)),
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .mesh (1, 3, 7, 8, 6, 9) false,
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), true)⟩ false ((mkRat (57994315693) 100000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [36, 29, 12], ⟨areaIndex (0, 3, 8), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [39, 16, 21], ⟨areaIndex (3, 6, 7), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [39, 29, 18], ⟨areaIndex (1, 7, 8), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 19, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [16, 3, 21, 1, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (32757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [29, 1, 18, 7, 39], ⟨areaIndex (0, 3, 8), true, ((mkRat (64441) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 26, 29, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (138997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [29, 14, 30, 12, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [16, 8, 21, 6, 43, 33, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (238971) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [17, 10, 29, 46, 18, 9, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (223559) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [15, 9, 24, 3, 16, 8, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (130829) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [48, 23, 31, 17, 30, 20, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (18633) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 53, 23, 6, 13, 15, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (223723) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 48, 12, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (10449) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [21, 53, 32, 15, 23, 24, 41], ⟨areaIndex (1, 6, 9), true, ((mkRat (107233) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [15, 49, 20, 30, 17, 31, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (138753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 54, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (409723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 6, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (29049) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (316829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [28, 16, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (293233) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [23, 56, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (293233) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 57, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (65593) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 27, 55], ⟨areaIndex (3, 6, 7), true, ((mkRat (29049) 100000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [39], ⟨areaIndex (1, 4, 7), true, ((mkRat (15427) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [35, 24, 50, 51, 14, 30, 31], ⟨areaIndex (6, 8, 9), true, ((mkRat (110477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [36, 29, 60, 47, 36], ⟨areaIndex (0, 3, 8), false, ((mkRat (131969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [36, 29, 60, 47, 13, 66], ⟨areaIndex (7, 8, 9), true, ((mkRat (49721) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [38, 24, 52, 16, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (147753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 7, true⟩, [39, 65, 63, 16, 39], ⟨areaIndex (3, 6, 7), false, ((mkRat (512329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 4, false⟩, [39, 29, 64, 18, 2, 35, 37], ⟨areaIndex (0, 4, 8), false, ((mkRat (426663) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 4, 7, false⟩, [39, 29, 64, 18, 40, 41], ⟨areaIndex (4, 7, 8), false, ((mkRat (529483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 66, 23, 62, 67, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (110589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 70, 31, 75, 61, 17, 18], ⟨areaIndex (1, 3, 9), true, ((mkRat (190827) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [74, 70, 31, 75, 52, 63, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (67637) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [74, 70, 31, 75, 24, 65, 27], ⟨areaIndex (3, 6, 9), true, ((mkRat (127687) 1000000))⟩⟩,
    ⟨.relation (.mesh (1, 3, 7, 8, 6, 9) false 1), [16], ⟨areaIndex (1, 3, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.mesh (1, 3, 7, 8, 6, 9) false 2), [39], ⟨areaIndex (3, 7, 8), false, ((mkRat (8407) 50000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [10, 11, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (296477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 76, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (105977) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 77, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (160637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [16, 58, 83, 1, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (94233) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 53, 29, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (193133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [29, 81, 30, 60, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (10341) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [16, 59, 83, 6, 72, 33, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (295649) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [79, 10, 29, 84, 18, 9, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (227993) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [61, 9, 24, 58, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (29743) 200000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [85, 23, 31, 79, 30, 67, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (100669) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [58, 90, 23, 6, 13, 61, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (1983) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 85, 60, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (110657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 91, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (3471) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [85, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (14399) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 92], ⟨areaIndex (0, 7, 8), true, ((mkRat (296657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 89], ⟨areaIndex (1, 3, 4), true, ((mkRat (66943) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 96, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (130153) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 85, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (521281) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 27, 92], ⟨areaIndex (3, 6, 7), true, ((mkRat (296657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 86], ⟨areaIndex (3, 7, 9), true, ((mkRat (28941) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [35, 24, 87, 88, 81, 30, 31], ⟨areaIndex (6, 8, 9), true, ((mkRat (2803) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [36, 29, 95, 94, 36], ⟨areaIndex (0, 3, 8), false, ((mkRat (521709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [36, 29, 95, 94, 13, 100], ⟨areaIndex (7, 8, 9), true, ((mkRat (20739) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 100, 23, 76, 97, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (113747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [82, 103, 30, 29, 99, 78], ⟨areaIndex (3, 6, 8), true, ((mkRat (18619) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [98, 103, 31, 104, 96, 79, 18], ⟨areaIndex (1, 3, 9), true, ((mkRat (387211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [98, 103, 31, 104, 89, 83, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (18101) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [98, 103, 31, 104, 24, 99, 105], ⟨areaIndex (3, 6, 9), true, ((mkRat (64677) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [10, 11, 101], ⟨areaIndex (0, 8, 9), true, ((mkRat (7453) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 106, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (418351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 107, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (41351) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 105, 92], ⟨areaIndex (3, 6, 7), true, ((mkRat (18547) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 90, 29, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (99517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 108, 30, 112, 110], ⟨areaIndex (3, 6, 8), true, ((mkRat (94723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [29, 109, 30, 95, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (4241) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [96, 9, 24, 93, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (30601) 200000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [113, 23, 31, 79, 30, 97, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (20357) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [93, 117, 23, 6, 13, 96, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (257157) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 113, 95, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (111791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 118, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (443157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 119], ⟨areaIndex (0, 7, 8), true, ((mkRat (297791) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 116], ⟨areaIndex (1, 3, 4), true, ((mkRat (67801) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 122, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (134443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [114, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (280723) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 124], ⟨areaIndex (1, 7, 8), false, ((mkRat (524839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 113, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (25769) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 114, 119], ⟨areaIndex (3, 6, 7), true, ((mkRat (149757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 115], ⟨areaIndex (3, 7, 9), true, ((mkRat (11681) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 128, 23, 106, 122, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (43909) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 128, 23, 106, 123, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (361) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [110, 115, 30, 29, 127, 108], ⟨areaIndex (3, 6, 8), true, ((mkRat (95337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [126, 115, 31, 130, 122, 79, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (195321) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [126, 115, 31, 130, 116, 111, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (4633) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [126, 115, 31, 130, 24, 127, 131], ⟨areaIndex (3, 6, 9), true, ((mkRat (130789) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 132, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (10373) 25000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 133, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (20891) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 131, 119], ⟨areaIndex (3, 6, 7), true, ((mkRat (9379) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 117, 29, 135], ⟨areaIndex (3, 4, 8), true, ((mkRat (10059) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 134, 30, 137, 135], ⟨areaIndex (3, 6, 8), true, ((mkRat (19317) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [128, 31, 30, 130, 129], ⟨areaIndex (7, 8, 9), true, ((mkRat (53949) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [122, 9, 24, 120, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (15439) 100000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [138, 23, 31, 79, 30, 123, 125], ⟨areaIndex (3, 4, 9), true, ((mkRat (205379) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [120, 142, 23, 6, 13, 122, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (32623) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 138, 121, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (112099) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 143, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (55873) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 144], ⟨areaIndex (0, 7, 8), true, ((mkRat (298099) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (34039) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 147, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (33957) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [139, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (56517) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 149], ⟨areaIndex (1, 7, 8), false, ((mkRat (522977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 138, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (256617) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 139, 144], ⟨areaIndex (3, 6, 7), true, ((mkRat (75421) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 140], ⟨areaIndex (3, 7, 9), true, ((mkRat (146949) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 153, 23, 132, 147, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (348429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 153, 23, 132, 148, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (58127) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [135, 140, 30, 29, 152, 134], ⟨areaIndex (3, 6, 8), true, ((mkRat (48467) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [151, 140, 31, 155, 147, 79, 149], ⟨areaIndex (1, 3, 9), true, ((mkRat (392739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [151, 140, 31, 155, 141, 136, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (74811) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [151, 140, 31, 155, 24, 152, 156], ⟨areaIndex (3, 6, 9), true, ((mkRat (26341) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 157, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (412823) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 158, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (167811) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 156, 144], ⟨areaIndex (3, 6, 7), true, ((mkRat (302033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 142, 29, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (20261) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 159, 30, 162, 160], ⟨areaIndex (3, 6, 8), true, ((mkRat (97711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [153, 31, 30, 155, 154], ⟨areaIndex (7, 8, 9), true, ((mkRat (54737) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [147, 9, 24, 145, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (77461) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [163, 23, 31, 79, 30, 148, 150], ⟨areaIndex (3, 4, 9), true, ((mkRat (206611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [145, 167, 23, 6, 13, 147, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (262799) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 163, 146, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (112263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 168, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (448799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 169], ⟨areaIndex (0, 7, 8), true, ((mkRat (298263) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 166], ⟨areaIndex (1, 3, 4), true, ((mkRat (170461) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 172, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (3409) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [164, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (283711) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 174], ⟨areaIndex (1, 7, 8), false, ((mkRat (521851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 163, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (127951) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 164, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (151487) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 165], ⟨areaIndex (3, 7, 9), true, ((mkRat (147737) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 178, 23, 157, 172, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (346241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 178, 23, 157, 173, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (116667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [160, 165, 30, 29, 177, 159], ⟨areaIndex (3, 6, 8), true, ((mkRat (97923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [176, 165, 31, 180, 172, 79, 174], ⟨areaIndex (1, 3, 9), true, ((mkRat (394019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [176, 165, 31, 180, 166, 161, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (150331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [176, 165, 31, 180, 24, 177, 181], ⟨areaIndex (3, 6, 9), true, ((mkRat (33069) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 182, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (411543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 183, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (336331) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 181, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (151593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 167, 29, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (203519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 184, 30, 187, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (19681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [178, 31, 30, 180, 179], ⟨areaIndex (7, 8, 9), true, ((mkRat (1107) 10000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [172, 9, 24, 170, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (155161) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [188, 23, 31, 79, 30, 173, 175], ⟨areaIndex (3, 4, 9), true, ((mkRat (207313) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [170, 192, 23, 6, 13, 172, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (52743) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 188, 171, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (112363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 193, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (89943) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 194], ⟨areaIndex (0, 7, 8), true, ((mkRat (298363) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 191], ⟨areaIndex (1, 3, 4), true, ((mkRat (341161) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 197, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (136599) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [189, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (56881) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 199], ⟨areaIndex (1, 7, 8), false, ((mkRat (521157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [41, 188, 29], ⟨areaIndex (4, 7, 8), false, ((mkRat (102179) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 189, 194], ⟨areaIndex (3, 6, 7), true, ((mkRat (37971) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 190], ⟨areaIndex (3, 7, 9), true, ((mkRat (2967) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 203, 23, 182, 197, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (68919) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 203, 23, 182, 198, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (29233) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [185, 190, 30, 29, 202, 184], ⟨areaIndex (3, 6, 8), true, ((mkRat (12317) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [201, 190, 31, 205, 197, 79, 199], ⟨areaIndex (1, 3, 9), true, ((mkRat (394821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [201, 190, 31, 205, 191, 186, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (150763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [201, 190, 31, 205, 24, 202, 206], ⟨areaIndex (3, 6, 9), true, ((mkRat (132633) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 207, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (410741) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 208, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (336763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 206, 194], ⟨areaIndex (3, 6, 7), true, ((mkRat (303899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 192, 29, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (8163) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 209, 30, 212, 210], ⟨areaIndex (3, 6, 8), true, ((mkRat (98839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [203, 31, 30, 205, 204], ⟨areaIndex (7, 8, 9), true, ((mkRat (111631) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [197, 9, 24, 195, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (155279) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [213, 23, 31, 79, 30, 198, 200], ⟨areaIndex (3, 4, 9), true, ((mkRat (207731) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [195, 217, 23, 6, 13, 197, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (264211) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 213, 196, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (4497) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 218, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (450211) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 219], ⟨areaIndex (0, 7, 8), true, ((mkRat (11937) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 216], ⟨areaIndex (1, 3, 4), true, ((mkRat (341279) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 222, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (136717) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [214, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (284839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 224], ⟨areaIndex (1, 7, 8), false, ((mkRat (520723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 214, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (38033) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 215], ⟨areaIndex (3, 7, 9), true, ((mkRat (297631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 227, 23, 207, 222, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (171683) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 227, 23, 207, 223, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (14639) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [41, 229, 227, 217, 41], ⟨areaIndex (4, 7, 9), false, ((mkRat (75513) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [210, 215, 30, 29, 226, 209], ⟨areaIndex (3, 6, 8), true, ((mkRat (49461) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [210, 215, 30, 29, 41, 230], ⟨areaIndex (4, 7, 8), false, ((mkRat (15943) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [232, 215, 31, 229, 222, 79, 224], ⟨areaIndex (1, 3, 9), true, ((mkRat (197683) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [232, 215, 31, 229, 216, 211, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (75531) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [232, 215, 31, 229, 24, 226, 231], ⟨areaIndex (3, 6, 9), true, ((mkRat (13287) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 233, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (102549) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 234, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (168531) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 231, 219], ⟨areaIndex (3, 6, 7), true, ((mkRat (304347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 217, 29, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (204441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 235, 30, 238, 236], ⟨areaIndex (3, 6, 8), true, ((mkRat (49563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [227, 31, 30, 229, 228], ⟨areaIndex (7, 8, 9), true, ((mkRat (28083) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [222, 9, 24, 220, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (77671) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [239, 23, 31, 79, 30, 223, 225], ⟨areaIndex (3, 4, 9), true, ((mkRat (207991) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [220, 243, 23, 6, 13, 222, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (264497) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 239, 221, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (22493) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [222, 241, 223, 30, 79, 31, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (158071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [222, 35, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (107143) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 244, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (450497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 245], ⟨areaIndex (0, 7, 8), true, ((mkRat (59693) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 242], ⟨areaIndex (1, 3, 4), true, ((mkRat (170671) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 250, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (6839) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [240, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (142563) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 252], ⟨areaIndex (1, 7, 8), false, ((mkRat (130109) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 246, 241], ⟨areaIndex (1, 7, 8), true, ((mkRat (363403) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 240, 245], ⟨areaIndex (3, 6, 7), true, ((mkRat (304591) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 241], ⟨areaIndex (3, 7, 9), true, ((mkRat (74583) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [39, 29, 254, 252, 247, 34], ⟨areaIndex (0, 1, 8), false, ((mkRat (398891) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [39, 256, 23, 233, 247, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (799039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 256, 23, 233, 250, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (342449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 256, 23, 233, 251, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (2931) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [41, 260, 256, 243, 41], ⟨areaIndex (4, 7, 9), false, ((mkRat (301091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [236, 241, 30, 29, 255, 235], ⟨areaIndex (3, 6, 8), true, ((mkRat (99181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [236, 241, 30, 29, 41, 261], ⟨areaIndex (4, 7, 8), false, ((mkRat (509563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [263, 241, 31, 260, 250, 79, 252], ⟨areaIndex (1, 3, 9), true, ((mkRat (197881) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [263, 241, 31, 260, 242, 237, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (75643) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [263, 241, 31, 260, 24, 255, 262], ⟨areaIndex (3, 6, 9), true, ((mkRat (133039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 264, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (2049) 5000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 265, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (168643) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 262, 245], ⟨areaIndex (3, 6, 7), true, ((mkRat (152323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [16, 248, 268, 1, 39], ⟨areaIndex (0, 1, 6), true, ((mkRat (39993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 9⟩), [250, 23, 264, 251, 39], ⟨areaIndex (1, 4, 9), true, ((mkRat (95571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 243, 29, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (204697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 266, 30, 269, 267], ⟨areaIndex (3, 6, 8), true, ((mkRat (1552) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [256, 31, 30, 260, 259], ⟨areaIndex (7, 8, 9), true, ((mkRat (56429) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [250, 9, 24, 248, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (77689) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [272, 23, 31, 79, 30, 251, 253], ⟨areaIndex (3, 4, 9), true, ((mkRat (208163) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [248, 276, 23, 6, 13, 250, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (132337) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 272, 249, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (112493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 277, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (225337) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [276, 6, 258], ⟨areaIndex (0, 4, 9), true, ((mkRat (357297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [9, 10, 278], ⟨areaIndex (0, 7, 8), true, ((mkRat (298493) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 275], ⟨areaIndex (1, 3, 4), true, ((mkRat (170689) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 282, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (8551) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [273, 16, 22], ⟨areaIndex (1, 3, 8), true, ((mkRat (17833) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [29, 39, 284], ⟨areaIndex (1, 7, 8), false, ((mkRat (260117) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 273, 278], ⟨areaIndex (3, 6, 7), true, ((mkRat (304821) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 274], ⟨areaIndex (3, 7, 9), true, ((mkRat (149429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [257, 22, 10, 270, 280, 271, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (124109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [39, 287, 23, 264, 282, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (68353) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 287, 23, 264, 283, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (29333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [41, 290, 287, 276, 41], ⟨areaIndex (4, 7, 9), false, ((mkRat (300393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [267, 274, 30, 29, 286, 266], ⟨areaIndex (3, 6, 8), true, ((mkRat (99367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [267, 274, 30, 29, 41, 291], ⟨areaIndex (4, 7, 8), false, ((mkRat (127279) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [293, 274, 31, 290, 282, 79, 284], ⟨areaIndex (1, 3, 9), true, ((mkRat (198023) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [293, 274, 31, 290, 275, 268, 22], ⟨areaIndex (1, 6, 9), true, ((mkRat (151451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [293, 274, 31, 290, 24, 286, 292], ⟨areaIndex (3, 6, 9), true, ((mkRat (3329) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [39, 294, 23], ⟨areaIndex (3, 7, 9), false, ((mkRat (102379) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [23, 295, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (337451) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [29, 292, 278], ⟨areaIndex (3, 6, 7), true, ((mkRat (15243) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [290, 288, 32], ⟨areaIndex (4, 6, 7), true, ((mkRat (334441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 30, 276, 29, 297], ⟨areaIndex (3, 4, 8), true, ((mkRat (102439) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [29, 296, 30, 299, 297], ⟨areaIndex (3, 6, 8), true, ((mkRat (99473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [287, 31, 30, 290, 289], ⟨areaIndex (7, 8, 9), true, ((mkRat (28313) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [282, 9, 24, 279, 16, 59, 36], ⟨areaIndex (1, 4, 6), true, ((mkRat (155399) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [301, 23, 31, 79, 30, 283, 285], ⟨areaIndex (3, 4, 9), true, ((mkRat (104141) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [279, 305, 23, 6, 13, 282, 41], ⟨areaIndex (0, 1, 9), true, ((mkRat (26479) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [9, 301, 281, 24, 10, 25, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (112513) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [282, 303, 283, 30, 79, 31, 41], ⟨areaIndex (1, 8, 9), true, ((mkRat (79243) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [282, 35, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (171409) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [23, 306, 13], ⟨areaIndex (0, 1, 7), true, ((mkRat (45079) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 16, 304], ⟨areaIndex (1, 3, 4), true, ((mkRat (341399) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [25, 311, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (136837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [39, 16, 298], ⟨areaIndex (3, 6, 7), false, ((mkRat (468111) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [23, 308, 303], ⟨areaIndex (1, 7, 8), true, ((mkRat (182369) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [29, 302, 307], ⟨areaIndex (3, 6, 7), true, ((mkRat (152493) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [29, 30, 303], ⟨areaIndex (3, 7, 9), true, ((mkRat (74813) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [290, 31, 303], ⟨areaIndex (4, 7, 8), true, ((mkRat (5056) 15625))⟩⟩,
    ⟨.relation (.contact 0), [309], ⟨areaIndex (0, 2, 4), false, ((mkRat (171409) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 4, true⟩, [39, 315, 298, 16, 33, 6, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (32299) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [39, 316, 23, 294, 312, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (117399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [297, 303, 30, 29, 25, 305], ⟨areaIndex (3, 4, 8), true, ((mkRat (40981) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 318 (0, 2, 4) true, [((mkRat (171409) 200000), []), (-1, [1])]⟩,
    ⟨.endpoint 309 (0, 1, 3) false, [((mkRat (171409) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 310 (0, 1, 7) false, [((mkRat (-45079) 100000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 79 (1, 3, 7) true, [((mkRat (-411711) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 311 (1, 3, 4) true, [((mkRat (658601) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 71 (0, 2, 6) true, [((mkRat (-147753) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 315 (3, 6, 7) false, [((mkRat (-152493) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 313 (3, 6, 7) false, [((mkRat (468111) 1000000), []), (-1, [2, 6]), (1, [2, 8]), (1, [6, 9]), (1, [7]), (-1, [7, 8]), (-1, [9])]⟩,
    ⟨.endpoint 300 (4, 6, 7) true, [((mkRat (-334441) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 80 (3, 7, 8) true, [((mkRat (8407) 50000), []), (1, [2, 8]), (-1, [2, 10]), (-1, [8, 11]), (-1, [9]), (1, [9, 10]), (1, [11])]⟩,
    ⟨.endpoint 317 (4, 7, 8) false, [((mkRat (-5056) 15625), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 321 (3, 4, 8) false, [((mkRat (-240981) 200000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 316 (3, 7, 9) true, [((mkRat (-74813) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 320 (4, 7, 9) false, [((mkRat (-117399) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 305 (3, 4, 9) false, [((mkRat (-604141) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 16 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 23 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 319 (0, 4, 6) false, [((mkRat (-32299) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 314 (1, 7, 8) false, [((mkRat (-182369) 500000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 298 (1, 6, 7) true, [((mkRat (-337451) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.mesh (1, 3, 7, 8, 6, 9) false 2), [((mkRat (-365211) 500000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 10]), (-1, [8, 11]), (1, [9, 10]), (1, [11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 31 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 9 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩],
    [⟨0, 1, false, ((mkRat (171409) 200000))⟩,
    ⟨1, 0, false, ((mkRat (171409) 200000))⟩,
    ⟨2, 0, true, ((mkRat (45079) 100000))⟩,
    ⟨3, 3, true, ((mkRat (3391) 31250))⟩,
    ⟨4, 2, false, ((mkRat (221527) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (880857) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (879911) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (88289) 500000))⟩,
    ⟨5, 9, true, ((mkRat (46243) 50000))⟩,
    ⟨6, 0, false, ((mkRat (82283) 100000))⟩,
    ⟨7, 7, true, ((mkRat (86199) 500000))⟩,
    ⟨8, 6, false, ((mkRat (132117) 200000))⟩,
    ⟨9, 6, true, ((mkRat (53407) 200000))⟩,
    ⟨10, 7, false, ((mkRat (624851) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (693629) 1000000))⟩,
    ⟨12, 11, false, ((mkRat (63703) 100000))⟩,
    ⟨13, 10, true, ((mkRat (696661) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (435599) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (333483) 500000))⟩,
    ⟨15, 13, false, ((mkRat (108539) 125000))⟩,
    ⟨16, 12, true, ((mkRat (235479) 500000))⟩,
    ⟨16, 13, true, ((mkRat (167687) 250000))⟩,
    ⟨17, 7, true, ((mkRat (58371) 250000))⟩,
    ⟨18, 7, true, ((mkRat (313013) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (851401) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (71391) 200000))⟩,
    ⟨21, 11, false, ((mkRat (308463) 500000))⟩,
    ⟨22, 7, false, ((mkRat (120483) 200000))⟩,
    ⟨23, 1, false, ((mkRat (82283) 100000))⟩,
    ⟨24, 10, true, ((mkRat (15817) 20000))⟩,
    ⟨25, 1, true, ((mkRat (526679) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (1766) 15625))⟩,
    ⟨3, 3, true, ((mkRat (1766) 15625))⟩,
    ⟨4, 3, false, ((mkRat (217567) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (895457) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (468223) 500000))⟩,
    ⟨6, 0, false, ((mkRat (810307) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (656151) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (17903) 20000))⟩,
    ⟨13, 11, true, ((mkRat (448889) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (82827) 125000))⟩,
    ⟨16, 12, true, ((mkRat (99289) 200000))⟩,
    ⟨16, 13, true, ((mkRat (68523) 100000))⟩,
    ⟨27, 13, true, ((mkRat (690353) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (373289) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (80541) 250000))⟩,
    ⟨19, 13, false, ((mkRat (423409) 500000))⟩,
    ⟨21, 11, false, ((mkRat (615373) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (149331) 250000))⟩,
    ⟨23, 0, true, ((mkRat (526679) 1000000))⟩,
    ⟨23, 1, false, ((mkRat (810307) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (813043) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (114771) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (114771) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (216023) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (224687) 250000))⟩,
    ⟨5, 9, true, ((mkRat (938193) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (808453) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (655473) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (894943) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (451299) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (13239) 20000))⟩,
    ⟨16, 12, true, ((mkRat (503239) 1000000))⟩,
    ⟨27, 13, true, ((mkRat (703213) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (23909) 62500))⟩,
    ⟨18, 7, true, ((mkRat (87421) 250000))⟩,
    ⟨19, 13, false, ((mkRat (169211) 200000))⟩,
    ⟨21, 11, false, ((mkRat (615139) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (149139) 250000))⟩,
    ⟨23, 1, false, ((mkRat (808453) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (203751) 250000))⟩],
    [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23909) 62500), (mkRat (655473) 1000000)), ((mkRat (87421) 250000), (mkRat (149139) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (203751) 250000), (mkRat (894943) 1000000)), ((mkRat (451299) 1000000), (mkRat (615139) 1000000)), ((mkRat (503239) 1000000), (mkRat (13239) 20000)), ((mkRat (703213) 1000000), (mkRat (169211) 200000))]⟩⟩

def mmpm_node_rpmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-116970944303) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-146635877473) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-5863271929) 10000000000)),
    .box (0, 4, 6) false ((mkRat (-63418545803) 250000000000)),
    .box (0, 4, 8) false ((mkRat (-682119827803) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-64094332147) 200000000000)),
    .box (0, 7, 8) false ((mkRat (-37373011943) 250000000000)),
    .box (0, 7, 9) true ((mkRat (7484680669) 250000000000)),
    .box (0, 8, 9) true ((mkRat (-82965073401) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-5754754759) 15625000000)),
    .box (1, 2, 9) true ((mkRat (-321763485547) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-63130661) 400000000)),
    .box (1, 3, 9) true ((mkRat (-340390629) 1600000000)),
    .box (1, 6, 7) true ((mkRat (-2735787863) 31250000000)),
    .box (1, 6, 9) true ((mkRat (-10638471173) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-30865694507) 125000000000)),
    .box (1, 8, 9) true ((mkRat (-1549671363) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-27391406657) 100000000000)),
    .box (2, 4, 9) false ((mkRat (-11139047759) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-328144049) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-10798213467) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-126372757697) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-221010643) 3125000000)),
    .box (3, 6, 8) false ((mkRat (-16954551879) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (36597841451) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (283578513) 20000000000)),
    .box (4, 6, 9) true ((mkRat (7273737623) 500000000000)),
    .box (6, 7, 8) false ((mkRat (-1214507247) 500000000000)),
    .box (6, 7, 9) true ((mkRat (14416976059) 250000000000)),
    .box (6, 8, 9) true ((mkRat (5097956271) 1000000000000)),
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .mesh (1, 3, 7, 8, 6, 9) false],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (526679) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (118337924473) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (480927545353) 500000000000))),
    (.floor (0, 3, 7) true, ((mkRat (152323) 200000))),
    (.floor (0, 4, 7) false, ((mkRat (27309) 40000))),
    (.floor (0, 4, 8) false, ((mkRat (682119827803) 1000000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8, 9], ((mkRat (823) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (19518957231) 200000000000))),
    (.floor (1, 4, 7) false, ((mkRat (5230957023) 40000000000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (986827617559) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (224212448323) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (892322651197) 1000000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (132514935601) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (885229) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (783630382441) 1000000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (174051070293) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (485726037529) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (262724459223) 1000000000000)))], #[⟨.relation (.fan (1, 3, 4) 6), [19, 11, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (141797) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [32, 23, 13], ⟨areaIndex (1, 7, 8), false, ((mkRat (513229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 8⟩), [23, 0, 13, 4, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (295371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [20, 18, 24, 15, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (57063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [25, 6, 26, 39, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (85751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [24, 26, 25, 40, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (26257) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [37, 7, 19, 2, 11, 5, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (18661) 125000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [41, 18, 26, 12, 25, 15, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (101953) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 41, 9, 19, 8, 20, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (107859) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [16, 44, 27, 37, 18, 19, 33], ⟨areaIndex (1, 6, 9), true, ((mkRat (117291) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 4 7 8 9), [42, 19, 26, 21, 40, 22, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (95379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 3, 29], ⟨areaIndex (0, 4, 7), true, ((mkRat (151801) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 3, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (190883) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [19, 11, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (41911) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 50, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (144059) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [47, 11, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (30567) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [23, 22, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (293859) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (72757) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [32, 54, 18, 52, 50, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (333449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [32, 54, 18, 52, 51, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (12027) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [35, 42, 26, 56, 50, 12, 13], ⟨areaIndex (1, 3, 9), true, ((mkRat (6177) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [35, 42, 26, 56, 19, 53, 22], ⟨areaIndex (3, 6, 9), true, ((mkRat (131457) 1000000))⟩⟩,
    ⟨.relation (.mesh (1, 3, 7, 8, 6, 9) false 1), [11], ⟨areaIndex (1, 3, 7), true, ((mkRat (411711) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [32, 57, 18], ⟨areaIndex (3, 7, 9), false, ((mkRat (396901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [49, 1, 48, 0, 28], ⟨areaIndex (0, 1, 7), true, ((mkRat (119261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 25, 44, 23, 60], ⟨areaIndex (3, 4, 8), true, ((mkRat (210393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [23, 58, 25, 53, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (49829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [54, 26, 25, 56, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (14339) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [50, 7, 19, 61, 11, 48, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (162941) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [62, 18, 26, 59, 25, 51, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (213437) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [19, 11, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (348941) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 67, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (9857) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [63, 11, 17], ⟨areaIndex (1, 3, 8), true, ((mkRat (142829) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [23, 32, 69], ⟨areaIndex (1, 7, 8), false, ((mkRat (506571) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (37589) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [32, 71, 18, 57, 67, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (31657) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [32, 71, 18, 57, 68, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [60, 64, 25, 23, 33, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (238979) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [74, 64, 26, 73, 67, 59, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (405483) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [32, 75, 18], ⟨areaIndex (3, 7, 9), false, ((mkRat (193373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [23, 75, 25, 59, 76], ⟨areaIndex (1, 3, 8), true, ((mkRat (36939) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 25, 66, 23, 76], ⟨areaIndex (3, 4, 8), true, ((mkRat (218209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [71, 26, 25, 73, 72], ⟨areaIndex (7, 8, 9), true, ((mkRat (125499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [67, 7, 19, 61, 11, 48, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (164357) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [78, 18, 26, 59, 25, 68, 70], ⟨areaIndex (3, 4, 9), true, ((mkRat (27523) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [19, 11, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (350357) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 82, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (19891) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [23, 32, 77], ⟨areaIndex (1, 7, 8), false, ((mkRat (496717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 79], ⟨areaIndex (3, 7, 9), true, ((mkRat (311499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [32, 85, 18, 75, 82, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (302271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [32, 85, 18, 75, 83, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (16113) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [33, 87, 85, 81, 33], ⟨areaIndex (4, 7, 9), false, ((mkRat (62987) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [76, 79, 25, 23, 33, 88], ⟨areaIndex (4, 7, 8), false, ((mkRat (23367) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [89, 79, 26, 87, 82, 59, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (415293) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [32, 90, 18], ⟨areaIndex (3, 7, 9), false, ((mkRat (47117) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [23, 90, 25, 59, 91], ⟨areaIndex (1, 3, 8), true, ((mkRat (305623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 25, 81, 23, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (225553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [85, 26, 25, 87, 86], ⟨areaIndex (7, 8, 9), true, ((mkRat (135499) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [82, 7, 19, 61, 11, 48, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (20563) 125000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [93, 18, 26, 59, 25, 83, 84], ⟨areaIndex (3, 4, 9), true, ((mkRat (14137) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [61, 96, 18, 3, 10, 82, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (73357) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [18, 97, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (119857) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [19, 11, 95], ⟨areaIndex (1, 3, 4), true, ((mkRat (43813) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 99, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (6371) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 94], ⟨areaIndex (3, 7, 9), true, ((mkRat (321499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 7, false⟩, [32, 101, 18, 90, 32], ⟨areaIndex (1, 7, 9), false, ((mkRat (148437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [32, 101, 18, 90, 99, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (4522) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [32, 101, 18, 90, 100, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (26151) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [33, 104, 101, 96, 33], ⟨areaIndex (4, 7, 9), false, ((mkRat (11797) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [91, 94, 25, 23, 32, 102], ⟨areaIndex (1, 7, 8), false, ((mkRat (242517) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [91, 94, 25, 23, 33, 105], ⟨areaIndex (4, 7, 8), false, ((mkRat (455159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [107, 94, 26, 104, 99, 59, 92], ⟨areaIndex (1, 3, 9), true, ((mkRat (212391) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [101, 108, 18], ⟨areaIndex (1, 3, 7), true, ((mkRat (839281) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [32, 108, 18], ⟨areaIndex (3, 7, 9), false, ((mkRat (367447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [23, 108, 25, 109, 110], ⟨areaIndex (1, 3, 8), true, ((mkRat (319931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 25, 96, 23, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (116449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [101, 26, 25, 104, 103], ⟨areaIndex (7, 8, 9), true, ((mkRat (145329) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [99, 7, 19, 98, 11, 48, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (82383) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [112, 18, 26, 109, 25, 100, 106], ⟨areaIndex (3, 4, 9), true, ((mkRat (236117) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [98, 115, 18, 3, 10, 99, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (60041) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [18, 116, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (97241) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [19, 11, 114], ⟨areaIndex (1, 3, 4), true, ((mkRat (175383) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 7)), [20, 118, 32], ⟨areaIndex (1, 4, 7), true, ((mkRat (159537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 25, 113], ⟨areaIndex (3, 7, 9), true, ((mkRat (331329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [32, 120, 18, 108, 32], ⟨areaIndex (1, 3, 9), false, ((mkRat (4609) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [32, 120, 18, 108, 118, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (69179) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [32, 120, 18, 108, 119, 20], ⟨areaIndex (4, 7, 9), true, ((mkRat (66311) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 4, 7, false⟩, [33, 123, 120, 115, 33], ⟨areaIndex (4, 7, 9), false, ((mkRat (43237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 9, false⟩, [110, 113, 25, 23, 121, 18], ⟨areaIndex (1, 8, 9), false, ((mkRat (204057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [110, 113, 25, 23, 33, 124], ⟨areaIndex (4, 7, 8), false, ((mkRat (441677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [126, 113, 26, 123, 118, 109, 111], ⟨areaIndex (1, 3, 9), true, ((mkRat (439431) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [120, 127, 18], ⟨areaIndex (1, 3, 7), true, ((mkRat (10797) 12500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [32, 127, 18], ⟨areaIndex (3, 7, 9), false, ((mkRat (176399) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [115, 120, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (175017) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [129, 23, 25], ⟨areaIndex (7, 8, 9), false, ((mkRat (83399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [130, 18, 120, 119, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (133259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [122, 125, 26, 127, 25], ⟨areaIndex (1, 4, 9), false, ((mkRat (167729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [120, 26, 25, 132, 131], ⟨areaIndex (3, 4, 9), true, ((mkRat (51807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [120, 26, 25, 132, 122], ⟨areaIndex (7, 8, 9), true, ((mkRat (7807) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [118, 7, 19, 117, 11, 48, 29], ⟨areaIndex (1, 4, 6), true, ((mkRat (20687) 125000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [33, 125, 119, 25, 128, 26, 135], ⟨areaIndex (1, 3, 4), false, ((mkRat (20731) 50000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [118, 135, 119, 25, 128, 26, 125], ⟨areaIndex (3, 4, 7), true, ((mkRat (734771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [137, 3, 1], ⟨areaIndex (0, 1, 3), true, ((mkRat (128047) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 7)), [128, 29, 139], ⟨areaIndex (0, 1, 7), true, ((mkRat (121429) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [138, 3, 29], ⟨areaIndex (0, 4, 7), true, ((mkRat (24993) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 9)), [134, 121, 133], ⟨areaIndex (1, 3, 4), false, ((mkRat (184797) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 7, false⟩, [142, 19, 136, 11, 140, 29, 141], ⟨areaIndex (0, 6, 7), false, ((mkRat (45743) 500000))⟩⟩]⟩, .interval 7 143⟩

def mmpm_node_rpmppmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmppmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmppmStage0SignData1 : List SignStep := (mmpm_node_rpmppmStage0.signs.drop 0).take 8
def mmpm_node_rpmppmStage0Facts1 : List SFact := mmpm_node_rpmppmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmStage0Facts0
theorem mmpm_node_rpmppmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts0 mmpm_node_rpmppmStage0SignData1 = some mmpm_node_rpmppmStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmppmStage0SignData2 : List SignStep := (mmpm_node_rpmppmStage0.signs.drop 8).take 8
def mmpm_node_rpmppmStage0Facts2 : List SFact := mmpm_node_rpmppmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmStage0Facts1
theorem mmpm_node_rpmppmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts1 mmpm_node_rpmppmStage0SignData2 = some mmpm_node_rpmppmStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmppmStage0SignData3 : List SignStep := (mmpm_node_rpmppmStage0.signs.drop 16).take 8
def mmpm_node_rpmppmStage0Facts3 : List SFact := mmpm_node_rpmppmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmStage0Facts2
theorem mmpm_node_rpmppmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts2 mmpm_node_rpmppmStage0SignData3 = some mmpm_node_rpmppmStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmppmStage0SignData4 : List SignStep := (mmpm_node_rpmppmStage0.signs.drop 24).take 6
def mmpm_node_rpmppmStage0Facts4 : List SFact := mmpm_node_rpmppmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmStage0Facts3
theorem mmpm_node_rpmppmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts3 mmpm_node_rpmppmStage0SignData4 = some mmpm_node_rpmppmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts0 mmpm_node_rpmppmStage0.signs = some mmpm_node_rpmppmStage0Facts4 := by
  let chunks := mmpm_node_rpmppmStage0SignData1 ++ (mmpm_node_rpmppmStage0SignData2 ++ (mmpm_node_rpmppmStage0SignData3 ++ (mmpm_node_rpmppmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rpmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts0 steps = some mmpm_node_rpmppmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmppmStage0Signs1_checked (replaySigns_compose mmpm_node_rpmppmStage0Signs2_checked (replaySigns_compose mmpm_node_rpmppmStage0Signs3_checked (mmpm_node_rpmppmStage0Signs4_checked))))

theorem mmpm_node_rpmppmStage0Seeds0_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds1_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds2_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds3_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds4_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds5_checked :
    (listSlice mmpm_node_rpmppmStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Seeds_checked : mmpm_node_rpmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmppmStage0Seeds0_checked, mmpm_node_rpmppmStage0Seeds1_checked, mmpm_node_rpmppmStage0Seeds2_checked, mmpm_node_rpmppmStage0Seeds3_checked, mmpm_node_rpmppmStage0Seeds4_checked, mmpm_node_rpmppmStage0Seeds5_checked]

def mmpm_node_rpmppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨38, false, ((mkRat (269683) 500000))⟩,
    ⟨367, false, ((mkRat (263281) 500000))⟩,
    ⟨178, false, ((mkRat (263281) 500000))⟩,
    ⟨379, false, ((mkRat (263281) 500000))⟩,
    ⟨16, true, ((mkRat (32757) 200000))⟩,
    ⟨38, true, ((mkRat (64441) 250000))⟩,
    ⟨348, true, ((mkRat (138997) 1000000))⟩,
    ⟨789, true, ((mkRat (24053) 250000))⟩,
    ⟨46, true, ((mkRat (238971) 1000000))⟩,
    ⟨36, true, ((mkRat (223559) 1000000))⟩,
    ⟨146, true, ((mkRat (130829) 1000000))⟩,
    ⟨349, true, ((mkRat (18633) 100000))⟩,
    ⟨19, true, ((mkRat (223723) 1000000))⟩,
    ⟨678, true, ((mkRat (10449) 100000))⟩,
    ⟨169, true, ((mkRat (107233) 1000000))⟩,
    ⟨189, true, ((mkRat (138753) 1000000))⟩,
    ⟨17, true, ((mkRat (409723) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨78, true, ((mkRat (29049) 100000))⟩,
    ⟨134, true, ((mkRat (316829) 1000000))⟩,
    ⟨139, true, ((mkRat (293233) 1000000))⟩,
    ⟨167, true, ((mkRat (293233) 1000000))⟩,
    ⟨178, true, ((mkRat (65593) 200000))⟩,
    ⟨367, true, ((mkRat (29049) 100000))⟩,
    ⟨379, true, ((mkRat (70553) 250000))⟩,
    ⟨147, true, ((mkRat (15427) 125000))⟩,
    ⟨689, true, ((mkRat (110477) 1000000))⟩,
    ⟨38, false, ((mkRat (131969) 250000))⟩,
    ⟨789, true, ((mkRat (49721) 500000))⟩,
    ⟨26, true, ((mkRat (147753) 1000000))⟩,
    ⟨367, false, ((mkRat (512329) 1000000))⟩,
    ⟨48, false, ((mkRat (426663) 500000))⟩,
    ⟨478, false, ((mkRat (529483) 1000000))⟩,
    ⟨479, true, ((mkRat (110589) 1000000))⟩,
    ⟨139, true, ((mkRat (190827) 500000))⟩,
    ⟨169, true, ((mkRat (67637) 500000))⟩,
    ⟨369, true, ((mkRat (127687) 1000000))⟩,
    ⟨137, true, ((mkRat (411711) 500000))⟩,
    ⟨378, false, ((mkRat (8407) 50000))⟩,
    ⟨89, true, ((mkRat (296477) 1000000))⟩,
    ⟨379, false, ((mkRat (105977) 250000))⟩,
    ⟨167, true, ((mkRat (160637) 500000))⟩,
    ⟨16, true, ((mkRat (94233) 500000))⟩,
    ⟨348, true, ((mkRat (193133) 1000000))⟩,
    ⟨789, true, ((mkRat (10341) 100000))⟩,
    ⟨46, true, ((mkRat (295649) 1000000))⟩,
    ⟨36, true, ((mkRat (227993) 1000000))⟩,
    ⟨146, true, ((mkRat (29743) 200000))⟩,
    ⟨349, true, ((mkRat (100669) 500000))⟩,
    ⟨19, true, ((mkRat (1983) 8000))⟩,
    ⟨678, true, ((mkRat (110657) 1000000))⟩,
    ⟨17, true, ((mkRat (3471) 8000))⟩,
    ⟨38, true, ((mkRat (14399) 50000))⟩,
    ⟨78, true, ((mkRat (296657) 1000000))⟩,
    ⟨134, true, ((mkRat (66943) 200000))⟩,
    ⟨147, true, ((mkRat (130153) 1000000))⟩,
    ⟨478, false, ((mkRat (521281) 1000000))⟩,
    ⟨367, true, ((mkRat (296657) 1000000))⟩,
    ⟨379, true, ((mkRat (28941) 100000))⟩,
    ⟨689, true, ((mkRat (2803) 25000))⟩,
    ⟨38, false, ((mkRat (521709) 1000000))⟩,
    ⟨789, true, ((mkRat (20739) 200000))⟩,
    ⟨479, true, ((mkRat (113747) 1000000))⟩,
    ⟨368, true, ((mkRat (18619) 200000))⟩,
    ⟨139, true, ((mkRat (387211) 1000000))⟩,
    ⟨169, true, ((mkRat (18101) 125000))⟩,
    ⟨369, true, ((mkRat (64677) 500000))⟩,
    ⟨89, true, ((mkRat (7453) 25000))⟩,
    ⟨379, false, ((mkRat (418351) 1000000))⟩,
    ⟨167, true, ((mkRat (41351) 125000))⟩,
    ⟨367, true, ((mkRat (18547) 62500))⟩,
    ⟨348, true, ((mkRat (99517) 500000))⟩,
    ⟨368, true, ((mkRat (94723) 1000000))⟩,
    ⟨789, true, ((mkRat (4241) 40000))⟩,
    ⟨146, true, ((mkRat (30601) 200000))⟩,
    ⟨349, true, ((mkRat (20357) 100000))⟩,
    ⟨19, true, ((mkRat (257157) 1000000))⟩,
    ⟨678, true, ((mkRat (111791) 1000000))⟩,
    ⟨17, true, ((mkRat (443157) 1000000))⟩,
    ⟨78, true, ((mkRat (297791) 1000000))⟩,
    ⟨134, true, ((mkRat (67801) 200000))⟩,
    ⟨147, true, ((mkRat (134443) 1000000))⟩,
    ⟨138, true, ((mkRat (280723) 1000000))⟩,
    ⟨178, false, ((mkRat (524839) 1000000))⟩,
    ⟨478, false, ((mkRat (25769) 50000))⟩,
    ⟨367, true, ((mkRat (149757) 500000))⟩,
    ⟨379, true, ((mkRat (11681) 40000))⟩,
    ⟨349, false, ((mkRat (43909) 125000))⟩,
    ⟨479, true, ((mkRat (361) 3125))⟩,
    ⟨368, true, ((mkRat (95337) 1000000))⟩,
    ⟨139, true, ((mkRat (195321) 500000))⟩,
    ⟨169, true, ((mkRat (4633) 31250))⟩,
    ⟨369, true, ((mkRat (130789) 1000000))⟩,
    ⟨379, false, ((mkRat (10373) 25000))⟩,
    ⟨167, true, ((mkRat (20891) 62500))⟩,
    ⟨367, true, ((mkRat (9379) 31250))⟩,
    ⟨348, true, ((mkRat (10059) 50000))⟩,
    ⟨368, true, ((mkRat (19317) 200000))⟩,
    ⟨789, true, ((mkRat (53949) 500000))⟩,
    ⟨146, true, ((mkRat (15439) 100000))⟩,
    ⟨349, true, ((mkRat (205379) 1000000))⟩,
    ⟨19, true, ((mkRat (32623) 125000))⟩,
    ⟨678, true, ((mkRat (112099) 1000000))⟩,
    ⟨17, true, ((mkRat (55873) 125000))⟩,
    ⟨78, true, ((mkRat (298099) 1000000))⟩,
    ⟨134, true, ((mkRat (34039) 100000))⟩,
    ⟨147, true, ((mkRat (33957) 250000))⟩,
    ⟨138, true, ((mkRat (56517) 200000))⟩,
    ⟨178, false, ((mkRat (522977) 1000000))⟩,
    ⟨478, false, ((mkRat (256617) 500000))⟩,
    ⟨367, true, ((mkRat (75421) 250000))⟩,
    ⟨379, true, ((mkRat (146949) 500000))⟩,
    ⟨349, false, ((mkRat (348429) 1000000))⟩,
    ⟨479, true, ((mkRat (58127) 500000))⟩,
    ⟨368, true, ((mkRat (48467) 500000))⟩,
    ⟨139, true, ((mkRat (392739) 1000000))⟩,
    ⟨169, true, ((mkRat (74811) 500000))⟩,
    ⟨369, true, ((mkRat (26341) 200000))⟩,
    ⟨379, false, ((mkRat (412823) 1000000))⟩,
    ⟨167, true, ((mkRat (167811) 500000))⟩,
    ⟨367, true, ((mkRat (302033) 1000000))⟩,
    ⟨348, true, ((mkRat (20261) 100000))⟩,
    ⟨368, true, ((mkRat (97711) 1000000))⟩,
    ⟨789, true, ((mkRat (54737) 500000))⟩,
    ⟨146, true, ((mkRat (77461) 500000))⟩,
    ⟨349, true, ((mkRat (206611) 1000000))⟩,
    ⟨19, true, ((mkRat (262799) 1000000))⟩,
    ⟨678, true, ((mkRat (112263) 1000000))⟩,
    ⟨17, true, ((mkRat (448799) 1000000))⟩,
    ⟨78, true, ((mkRat (298263) 1000000))⟩,
    ⟨134, true, ((mkRat (170461) 500000))⟩,
    ⟨147, true, ((mkRat (3409) 25000))⟩,
    ⟨138, true, ((mkRat (283711) 1000000))⟩,
    ⟨178, false, ((mkRat (521851) 1000000))⟩,
    ⟨478, false, ((mkRat (127951) 250000))⟩,
    ⟨367, true, ((mkRat (151487) 500000))⟩,
    ⟨379, true, ((mkRat (147737) 500000))⟩,
    ⟨349, false, ((mkRat (346241) 1000000))⟩,
    ⟨479, true, ((mkRat (116667) 1000000))⟩,
    ⟨368, true, ((mkRat (97923) 1000000))⟩,
    ⟨139, true, ((mkRat (394019) 1000000))⟩,
    ⟨169, true, ((mkRat (150331) 1000000))⟩,
    ⟨369, true, ((mkRat (33069) 250000))⟩,
    ⟨379, false, ((mkRat (411543) 1000000))⟩,
    ⟨167, true, ((mkRat (336331) 1000000))⟩,
    ⟨367, true, ((mkRat (151593) 500000))⟩,
    ⟨348, true, ((mkRat (203519) 1000000))⟩,
    ⟨368, true, ((mkRat (19681) 200000))⟩,
    ⟨789, true, ((mkRat (1107) 10000))⟩,
    ⟨146, true, ((mkRat (155161) 1000000))⟩,
    ⟨349, true, ((mkRat (207313) 1000000))⟩,
    ⟨19, true, ((mkRat (52743) 200000))⟩,
    ⟨678, true, ((mkRat (112363) 1000000))⟩,
    ⟨17, true, ((mkRat (89943) 200000))⟩,
    ⟨78, true, ((mkRat (298363) 1000000))⟩,
    ⟨134, true, ((mkRat (341161) 1000000))⟩,
    ⟨147, true, ((mkRat (136599) 1000000))⟩,
    ⟨138, true, ((mkRat (56881) 200000))⟩,
    ⟨178, false, ((mkRat (521157) 1000000))⟩,
    ⟨478, false, ((mkRat (102179) 200000))⟩,
    ⟨367, true, ((mkRat (37971) 125000))⟩,
    ⟨379, true, ((mkRat (2967) 10000))⟩,
    ⟨349, false, ((mkRat (68919) 200000))⟩,
    ⟨479, true, ((mkRat (29233) 250000))⟩,
    ⟨368, true, ((mkRat (12317) 125000))⟩,
    ⟨139, true, ((mkRat (394821) 1000000))⟩,
    ⟨169, true, ((mkRat (150763) 1000000))⟩,
    ⟨369, true, ((mkRat (132633) 1000000))⟩,
    ⟨379, false, ((mkRat (410741) 1000000))⟩,
    ⟨167, true, ((mkRat (336763) 1000000))⟩,
    ⟨367, true, ((mkRat (303899) 1000000))⟩,
    ⟨348, true, ((mkRat (8163) 40000))⟩,
    ⟨368, true, ((mkRat (98839) 1000000))⟩,
    ⟨789, true, ((mkRat (111631) 1000000))⟩,
    ⟨146, true, ((mkRat (155279) 1000000))⟩,
    ⟨349, true, ((mkRat (207731) 1000000))⟩,
    ⟨19, true, ((mkRat (264211) 1000000))⟩,
    ⟨678, true, ((mkRat (4497) 40000))⟩,
    ⟨17, true, ((mkRat (450211) 1000000))⟩,
    ⟨78, true, ((mkRat (11937) 40000))⟩,
    ⟨134, true, ((mkRat (341279) 1000000))⟩,
    ⟨147, true, ((mkRat (136717) 1000000))⟩,
    ⟨138, true, ((mkRat (284839) 1000000))⟩,
    ⟨178, false, ((mkRat (520723) 1000000))⟩,
    ⟨367, true, ((mkRat (38033) 125000))⟩,
    ⟨379, true, ((mkRat (297631) 1000000))⟩,
    ⟨349, false, ((mkRat (171683) 500000))⟩,
    ⟨479, true, ((mkRat (14639) 125000))⟩,
    ⟨479, false, ((mkRat (75513) 250000))⟩,
    ⟨368, true, ((mkRat (49461) 500000))⟩,
    ⟨478, false, ((mkRat (15943) 31250))⟩,
    ⟨139, true, ((mkRat (197683) 500000))⟩,
    ⟨169, true, ((mkRat (75531) 500000))⟩,
    ⟨369, true, ((mkRat (13287) 100000))⟩,
    ⟨379, false, ((mkRat (102549) 250000))⟩,
    ⟨167, true, ((mkRat (168531) 500000))⟩,
    ⟨367, true, ((mkRat (304347) 1000000))⟩,
    ⟨348, true, ((mkRat (204441) 1000000))⟩,
    ⟨368, true, ((mkRat (49563) 500000))⟩,
    ⟨789, true, ((mkRat (28083) 250000))⟩,
    ⟨146, true, ((mkRat (77671) 500000))⟩,
    ⟨349, true, ((mkRat (207991) 1000000))⟩,
    ⟨19, true, ((mkRat (264497) 1000000))⟩,
    ⟨678, true, ((mkRat (22493) 200000))⟩,
    ⟨189, true, ((mkRat (158071) 1000000))⟩,
    ⟨13, false, ((mkRat (107143) 125000))⟩,
    ⟨17, true, ((mkRat (450497) 1000000))⟩,
    ⟨78, true, ((mkRat (59693) 200000))⟩,
    ⟨134, true, ((mkRat (170671) 500000))⟩,
    ⟨147, true, ((mkRat (6839) 50000))⟩,
    ⟨138, true, ((mkRat (142563) 500000))⟩,
    ⟨178, false, ((mkRat (130109) 250000))⟩,
    ⟨178, true, ((mkRat (363403) 1000000))⟩,
    ⟨367, true, ((mkRat (304591) 1000000))⟩,
    ⟨379, true, ((mkRat (74583) 250000))⟩,
    ⟨18, false, ((mkRat (398891) 500000))⟩,
    ⟨39, false, ((mkRat (799039) 1000000))⟩,
    ⟨349, false, ((mkRat (342449) 1000000))⟩,
    ⟨479, true, ((mkRat (2931) 25000))⟩,
    ⟨479, false, ((mkRat (301091) 1000000))⟩,
    ⟨368, true, ((mkRat (99181) 1000000))⟩,
    ⟨478, false, ((mkRat (509563) 1000000))⟩,
    ⟨139, true, ((mkRat (197881) 500000))⟩,
    ⟨169, true, ((mkRat (75643) 500000))⟩,
    ⟨369, true, ((mkRat (133039) 1000000))⟩,
    ⟨379, false, ((mkRat (2049) 5000))⟩,
    ⟨167, true, ((mkRat (168643) 500000))⟩,
    ⟨367, true, ((mkRat (152323) 500000))⟩,
    ⟨16, true, ((mkRat (39993) 200000))⟩,
    ⟨149, true, ((mkRat (95571) 1000000))⟩,
    ⟨348, true, ((mkRat (204697) 1000000))⟩,
    ⟨368, true, ((mkRat (1552) 15625))⟩,
    ⟨789, true, ((mkRat (56429) 500000))⟩,
    ⟨146, true, ((mkRat (77689) 500000))⟩,
    ⟨349, true, ((mkRat (208163) 1000000))⟩,
    ⟨19, true, ((mkRat (132337) 500000))⟩,
    ⟨678, true, ((mkRat (112493) 1000000))⟩,
    ⟨17, true, ((mkRat (225337) 500000))⟩,
    ⟨49, true, ((mkRat (357297) 1000000))⟩,
    ⟨78, true, ((mkRat (298493) 1000000))⟩,
    ⟨134, true, ((mkRat (170689) 500000))⟩,
    ⟨147, true, ((mkRat (8551) 62500))⟩,
    ⟨138, true, ((mkRat (17833) 62500))⟩,
    ⟨178, false, ((mkRat (260117) 500000))⟩,
    ⟨367, true, ((mkRat (304821) 1000000))⟩,
    ⟨379, true, ((mkRat (149429) 500000))⟩,
    ⟨469, true, ((mkRat (124109) 1000000))⟩,
    ⟨349, false, ((mkRat (68353) 200000))⟩,
    ⟨479, true, ((mkRat (29333) 250000))⟩,
    ⟨479, false, ((mkRat (300393) 1000000))⟩,
    ⟨368, true, ((mkRat (99367) 1000000))⟩,
    ⟨478, false, ((mkRat (127279) 250000))⟩,
    ⟨139, true, ((mkRat (198023) 500000))⟩,
    ⟨169, true, ((mkRat (151451) 1000000))⟩,
    ⟨369, true, ((mkRat (3329) 25000))⟩,
    ⟨379, false, ((mkRat (102379) 250000))⟩,
    ⟨167, true, ((mkRat (337451) 1000000))⟩,
    ⟨367, true, ((mkRat (15243) 50000))⟩,
    ⟨467, true, ((mkRat (334441) 1000000))⟩,
    ⟨348, true, ((mkRat (102439) 500000))⟩,
    ⟨368, true, ((mkRat (99473) 1000000))⟩,
    ⟨789, true, ((mkRat (28313) 250000))⟩,
    ⟨146, true, ((mkRat (155399) 1000000))⟩,
    ⟨349, true, ((mkRat (104141) 500000))⟩,
    ⟨19, true, ((mkRat (26479) 100000))⟩,
    ⟨678, true, ((mkRat (112513) 1000000))⟩,
    ⟨189, true, ((mkRat (79243) 500000))⟩,
    ⟨13, false, ((mkRat (171409) 200000))⟩,
    ⟨17, true, ((mkRat (45079) 100000))⟩,
    ⟨134, true, ((mkRat (341399) 1000000))⟩,
    ⟨147, true, ((mkRat (136837) 1000000))⟩,
    ⟨367, false, ((mkRat (468111) 1000000))⟩,
    ⟨178, true, ((mkRat (182369) 500000))⟩,
    ⟨367, true, ((mkRat (152493) 500000))⟩,
    ⟨379, true, ((mkRat (74813) 250000))⟩,
    ⟨478, true, ((mkRat (5056) 15625))⟩,
    ⟨24, false, ((mkRat (171409) 200000))⟩,
    ⟨46, true, ((mkRat (32299) 100000))⟩,
    ⟨479, true, ((mkRat (117399) 1000000))⟩,
    ⟨348, true, ((mkRat (40981) 200000))⟩]
theorem mmpm_node_rpmppmStage0Records_eq : mmpm_node_rpmppmStage0Records = mmpm_node_rpmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmppmStage0Area0_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area1_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area2_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area3_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area4_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area5_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area6_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area7_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area8_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area9_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area10_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area11_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area12_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area13_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area14_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area15_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area16_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area17_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area18_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area19_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area20_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area21_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area22_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area23_checked :
    mmpm_node_rpmppmStage0.area.checkSlice .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records (276,4) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Area_checked :
    mmpm_node_rpmppmStage0.area.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 4)] mmpm_node_rpmppmStage0Records_eq (by decide +kernel) mmpm_node_rpmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmppmStage0Area0_checked, mmpm_node_rpmppmStage0Area1_checked, mmpm_node_rpmppmStage0Area2_checked, mmpm_node_rpmppmStage0Area3_checked, mmpm_node_rpmppmStage0Area4_checked, mmpm_node_rpmppmStage0Area5_checked, mmpm_node_rpmppmStage0Area6_checked, mmpm_node_rpmppmStage0Area7_checked, mmpm_node_rpmppmStage0Area8_checked, mmpm_node_rpmppmStage0Area9_checked, mmpm_node_rpmppmStage0Area10_checked, mmpm_node_rpmppmStage0Area11_checked, mmpm_node_rpmppmStage0Area12_checked, mmpm_node_rpmppmStage0Area13_checked, mmpm_node_rpmppmStage0Area14_checked, mmpm_node_rpmppmStage0Area15_checked, mmpm_node_rpmppmStage0Area16_checked, mmpm_node_rpmppmStage0Area17_checked, mmpm_node_rpmppmStage0Area18_checked, mmpm_node_rpmppmStage0Area19_checked, mmpm_node_rpmppmStage0Area20_checked, mmpm_node_rpmppmStage0Area21_checked, mmpm_node_rpmppmStage0Area22_checked, mmpm_node_rpmppmStage0Area23_checked]

theorem mmpm_node_rpmppmStage0Factors0_checked :
    (listSlice mmpm_node_rpmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Factors1_checked :
    (listSlice mmpm_node_rpmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Factors2_checked :
    (listSlice mmpm_node_rpmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Factors3_checked :
    (listSlice mmpm_node_rpmppmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Factors_checked : mmpm_node_rpmppmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmppmStage0Factors0_checked, mmpm_node_rpmppmStage0Factors1_checked, mmpm_node_rpmppmStage0Factors2_checked, mmpm_node_rpmppmStage0Factors3_checked]

def mmpm_node_rpmppmStage0CutData1 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmppmStage0CutBox1 : Box := [((mkRat (45079) 100000), (mkRat (171409) 200000)), ((mkRat (6383) 15625), (mkRat (171409) 200000)), ((mkRat (50719) 500000), (mkRat (221527) 1000000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmppmStage0Cut1_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0CutData1 = some mmpm_node_rpmppmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData2 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmppmStage0CutBox2 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (6383) 15625), (mkRat (171409) 200000)), ((mkRat (50719) 500000), (mkRat (88289) 500000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (880857) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmppmStage0Cut2_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox1 mmpm_node_rpmppmStage0CutData2 = some mmpm_node_rpmppmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData3 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmppmStage0CutBox3 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (6383) 15625), (mkRat (171409) 200000)), ((mkRat (50719) 500000), (mkRat (88289) 500000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (53407) 200000), (mkRat (132117) 200000)), ((mkRat (86199) 500000), (mkRat (624851) 1000000)), ((mkRat (880857) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (693629) 1000000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmppmStage0Cut3_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox2 mmpm_node_rpmppmStage0CutData3 = some mmpm_node_rpmppmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData4 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmppmStage0CutBox4 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (6383) 15625), (mkRat (171409) 200000)), ((mkRat (50719) 500000), (mkRat (88289) 500000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (53407) 200000), (mkRat (132117) 200000)), ((mkRat (86199) 500000), (mkRat (624851) 1000000)), ((mkRat (880857) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (696661) 1000000), (mkRat (448253) 500000)), ((mkRat (435599) 1000000), (mkRat (63703) 100000)), ((mkRat (36229) 100000), (mkRat (333483) 500000)), ((mkRat (143891) 250000), (mkRat (108539) 125000))]
theorem mmpm_node_rpmppmStage0Cut4_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox3 mmpm_node_rpmppmStage0CutData4 = some mmpm_node_rpmppmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData5 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmppmStage0CutBox5 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (6383) 15625), (mkRat (171409) 200000)), ((mkRat (50719) 500000), (mkRat (88289) 500000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (53407) 200000), (mkRat (132117) 200000)), ((mkRat (313013) 1000000), (mkRat (624851) 1000000)), ((mkRat (880857) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (696661) 1000000), (mkRat (448253) 500000)), ((mkRat (435599) 1000000), (mkRat (63703) 100000)), ((mkRat (235479) 500000), (mkRat (333483) 500000)), ((mkRat (167687) 250000), (mkRat (851401) 1000000))]
theorem mmpm_node_rpmppmStage0Cut5_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox4 mmpm_node_rpmppmStage0CutData5 = some mmpm_node_rpmppmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData6 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmppmStage0CutBox6 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (6383) 15625), (mkRat (82283) 100000)), ((mkRat (50719) 500000), (mkRat (88289) 500000)), ((mkRat (3391) 31250), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (71391) 200000), (mkRat (132117) 200000)), ((mkRat (313013) 1000000), (mkRat (120483) 200000)), ((mkRat (880857) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (15817) 20000), (mkRat (448253) 500000)), ((mkRat (435599) 1000000), (mkRat (308463) 500000)), ((mkRat (235479) 500000), (mkRat (333483) 500000)), ((mkRat (167687) 250000), (mkRat (851401) 1000000))]
theorem mmpm_node_rpmppmStage0Cut6_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox5 mmpm_node_rpmppmStage0CutData6 = some mmpm_node_rpmppmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData7 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmppmStage0CutBox7 : Box := [((mkRat (45079) 100000), (mkRat (82283) 100000)), ((mkRat (526679) 1000000), (mkRat (82283) 100000)), ((mkRat (1766) 15625), (mkRat (88289) 500000)), ((mkRat (1766) 15625), (mkRat (217567) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (71391) 200000), (mkRat (132117) 200000)), ((mkRat (313013) 1000000), (mkRat (120483) 200000)), ((mkRat (895457) 1000000), 1), ((mkRat (46243) 50000), 1), ((mkRat (15817) 20000), (mkRat (448253) 500000)), ((mkRat (435599) 1000000), (mkRat (308463) 500000)), ((mkRat (235479) 500000), (mkRat (333483) 500000)), ((mkRat (167687) 250000), (mkRat (851401) 1000000))]
theorem mmpm_node_rpmppmStage0Cut7_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox6 mmpm_node_rpmppmStage0CutData7 = some mmpm_node_rpmppmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData8 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmppmStage0CutBox8 : Box := [((mkRat (45079) 100000), (mkRat (810307) 1000000)), ((mkRat (526679) 1000000), (mkRat (82283) 100000)), ((mkRat (1766) 15625), (mkRat (88289) 500000)), ((mkRat (1766) 15625), (mkRat (217567) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (71391) 200000), (mkRat (656151) 1000000)), ((mkRat (313013) 1000000), (mkRat (120483) 200000)), ((mkRat (895457) 1000000), 1), ((mkRat (468223) 500000), 1), ((mkRat (15817) 20000), (mkRat (17903) 20000)), ((mkRat (448889) 1000000), (mkRat (308463) 500000)), ((mkRat (235479) 500000), (mkRat (333483) 500000)), ((mkRat (167687) 250000), (mkRat (851401) 1000000))]
theorem mmpm_node_rpmppmStage0Cut8_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox7 mmpm_node_rpmppmStage0CutData8 = some mmpm_node_rpmppmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData9 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmppmStage0CutBox9 : Box := [((mkRat (45079) 100000), (mkRat (810307) 1000000)), ((mkRat (526679) 1000000), (mkRat (82283) 100000)), ((mkRat (1766) 15625), (mkRat (88289) 500000)), ((mkRat (1766) 15625), (mkRat (217567) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (373289) 1000000), (mkRat (656151) 1000000)), ((mkRat (313013) 1000000), (mkRat (120483) 200000)), ((mkRat (895457) 1000000), 1), ((mkRat (468223) 500000), 1), ((mkRat (15817) 20000), (mkRat (17903) 20000)), ((mkRat (448889) 1000000), (mkRat (308463) 500000)), ((mkRat (99289) 200000), (mkRat (82827) 125000)), ((mkRat (690353) 1000000), (mkRat (851401) 1000000))]
theorem mmpm_node_rpmppmStage0Cut9_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox8 mmpm_node_rpmppmStage0CutData9 = some mmpm_node_rpmppmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData10 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmppmStage0CutBox10 : Box := [((mkRat (526679) 1000000), (mkRat (810307) 1000000)), ((mkRat (526679) 1000000), (mkRat (82283) 100000)), ((mkRat (1766) 15625), (mkRat (88289) 500000)), ((mkRat (1766) 15625), (mkRat (217567) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (373289) 1000000), (mkRat (656151) 1000000)), ((mkRat (80541) 250000), (mkRat (149331) 250000)), ((mkRat (895457) 1000000), 1), ((mkRat (468223) 500000), 1), ((mkRat (15817) 20000), (mkRat (17903) 20000)), ((mkRat (448889) 1000000), (mkRat (615373) 1000000)), ((mkRat (99289) 200000), (mkRat (82827) 125000)), ((mkRat (690353) 1000000), (mkRat (423409) 500000))]
theorem mmpm_node_rpmppmStage0Cut10_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox9 mmpm_node_rpmppmStage0CutData10 = some mmpm_node_rpmppmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData11 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmppmStage0CutBox11 : Box := [((mkRat (526679) 1000000), (mkRat (810307) 1000000)), ((mkRat (526679) 1000000), (mkRat (810307) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (373289) 1000000), (mkRat (656151) 1000000)), ((mkRat (80541) 250000), (mkRat (149331) 250000)), ((mkRat (895457) 1000000), 1), ((mkRat (468223) 500000), 1), ((mkRat (813043) 1000000), (mkRat (17903) 20000)), ((mkRat (448889) 1000000), (mkRat (615373) 1000000)), ((mkRat (99289) 200000), (mkRat (82827) 125000)), ((mkRat (690353) 1000000), (mkRat (423409) 500000))]
theorem mmpm_node_rpmppmStage0Cut11_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox10 mmpm_node_rpmppmStage0CutData11 = some mmpm_node_rpmppmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData12 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rpmppmStage0CutBox12 : Box := [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (810307) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (373289) 1000000), (mkRat (655473) 1000000)), ((mkRat (80541) 250000), (mkRat (149331) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (813043) 1000000), (mkRat (894943) 1000000)), ((mkRat (448889) 1000000), (mkRat (615373) 1000000)), ((mkRat (99289) 200000), (mkRat (82827) 125000)), ((mkRat (690353) 1000000), (mkRat (423409) 500000))]
theorem mmpm_node_rpmppmStage0Cut12_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox11 mmpm_node_rpmppmStage0CutData12 = some mmpm_node_rpmppmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData13 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rpmppmStage0CutBox13 : Box := [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (810307) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23909) 62500), (mkRat (655473) 1000000)), ((mkRat (80541) 250000), (mkRat (149331) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (813043) 1000000), (mkRat (894943) 1000000)), ((mkRat (451299) 1000000), (mkRat (615373) 1000000)), ((mkRat (503239) 1000000), (mkRat (13239) 20000)), ((mkRat (703213) 1000000), (mkRat (423409) 500000))]
theorem mmpm_node_rpmppmStage0Cut13_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox12 mmpm_node_rpmppmStage0CutData13 = some mmpm_node_rpmppmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData14 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rpmppmStage0CutBox14 : Box := [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23909) 62500), (mkRat (655473) 1000000)), ((mkRat (87421) 250000), (mkRat (149139) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (813043) 1000000), (mkRat (894943) 1000000)), ((mkRat (451299) 1000000), (mkRat (615139) 1000000)), ((mkRat (503239) 1000000), (mkRat (13239) 20000)), ((mkRat (703213) 1000000), (mkRat (169211) 200000))]
theorem mmpm_node_rpmppmStage0Cut14_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox13 mmpm_node_rpmppmStage0CutData14 = some mmpm_node_rpmppmStage0CutBox14 := by
  decide +kernel

def mmpm_node_rpmppmStage0CutData15 : List Cut := (mmpm_node_rpmppmStage0.coordinate.updates.drop 70).take 1
def mmpm_node_rpmppmStage0CutBox15 : Box := [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23909) 62500), (mkRat (655473) 1000000)), ((mkRat (87421) 250000), (mkRat (149139) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (203751) 250000), (mkRat (894943) 1000000)), ((mkRat (451299) 1000000), (mkRat (615139) 1000000)), ((mkRat (503239) 1000000), (mkRat (13239) 20000)), ((mkRat (703213) 1000000), (mkRat (169211) 200000))]
theorem mmpm_node_rpmppmStage0Cut15_checked : fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0CutBox14 mmpm_node_rpmppmStage0CutData15 = some mmpm_node_rpmppmStage0CutBox15 := by
  decide +kernel

theorem mmpm_node_rpmppmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0.coordinate.updates = some mmpm_node_rpmppmStage0.coordinate.final := by
  let chunks := mmpm_node_rpmppmStage0CutData1 ++ (mmpm_node_rpmppmStage0CutData2 ++ (mmpm_node_rpmppmStage0CutData3 ++ (mmpm_node_rpmppmStage0CutData4 ++ (mmpm_node_rpmppmStage0CutData5 ++ (mmpm_node_rpmppmStage0CutData6 ++ (mmpm_node_rpmppmStage0CutData7 ++ (mmpm_node_rpmppmStage0CutData8 ++ (mmpm_node_rpmppmStage0CutData9 ++ (mmpm_node_rpmppmStage0CutData10 ++ (mmpm_node_rpmppmStage0CutData11 ++ (mmpm_node_rpmppmStage0CutData12 ++ (mmpm_node_rpmppmStage0CutData13 ++ (mmpm_node_rpmppmStage0CutData14 ++ (mmpm_node_rpmppmStage0CutData15))))))))))))))
  have hUpdates : chunks = mmpm_node_rpmppmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmppmStage0CutBox15 = mmpm_node_rpmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0Input updates = some mmpm_node_rpmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmppmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut13_checked (fastRefineBox_compose mmpm_node_rpmppmStage0Cut14_checked (mmpm_node_rpmppmStage0Cut15_checked))))))))))))))))

theorem mmpm_node_rpmppmStage0Coordinate_checked :
    mmpm_node_rpmppmStage0.coordinate.check .mmpm mmpm_node_rpmppmStage0Input mmpm_node_rpmppmStage0Facts4 mmpm_node_rpmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmppmStage0Factors_checked mmpm_node_rpmppmStage0Cuts_checked

theorem mmpm_node_rpmppmStage0_checked : mmpm_node_rpmppmStage0.check .mmpm mmpm_node_rpmppmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmppmStage0Signs_checked mmpm_node_rpmppmStage0Area_checked (mmpm_node_rpmppmStage0Records_eq ▸ mmpm_node_rpmppmStage0Coordinate_checked)

def mmpm_node_rpmppmEndInput : Box := [((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (526679) 1000000), (mkRat (808453) 1000000)), ((mkRat (114771) 1000000), (mkRat (88289) 500000)), ((mkRat (114771) 1000000), (mkRat (216023) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23909) 62500), (mkRat (655473) 1000000)), ((mkRat (87421) 250000), (mkRat (149139) 250000)), ((mkRat (224687) 250000), 1), ((mkRat (938193) 1000000), 1), ((mkRat (203751) 250000), (mkRat (894943) 1000000)), ((mkRat (451299) 1000000), (mkRat (615139) 1000000)), ((mkRat (503239) 1000000), (mkRat (13239) 20000)), ((mkRat (703213) 1000000), (mkRat (169211) 200000))]

def mmpm_node_rpmppmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmppmEndSignData1 : List SignStep := (mmpm_node_rpmppmEnd.signs.drop 0).take 8
def mmpm_node_rpmppmEndFacts1 : List SFact := mmpm_node_rpmppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmEndFacts0
theorem mmpm_node_rpmppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts0 mmpm_node_rpmppmEndSignData1 = some mmpm_node_rpmppmEndFacts1 := by
  decide +kernel

def mmpm_node_rpmppmEndSignData2 : List SignStep := (mmpm_node_rpmppmEnd.signs.drop 8).take 8
def mmpm_node_rpmppmEndFacts2 : List SFact := mmpm_node_rpmppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmEndFacts1
theorem mmpm_node_rpmppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts1 mmpm_node_rpmppmEndSignData2 = some mmpm_node_rpmppmEndFacts2 := by
  decide +kernel

def mmpm_node_rpmppmEndSignData3 : List SignStep := (mmpm_node_rpmppmEnd.signs.drop 16).take 8
def mmpm_node_rpmppmEndFacts3 : List SFact := mmpm_node_rpmppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmEndFacts2
theorem mmpm_node_rpmppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts2 mmpm_node_rpmppmEndSignData3 = some mmpm_node_rpmppmEndFacts3 := by
  decide +kernel

def mmpm_node_rpmppmEndSignData4 : List SignStep := (mmpm_node_rpmppmEnd.signs.drop 24).take 8
def mmpm_node_rpmppmEndFacts4 : List SFact := mmpm_node_rpmppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmppmEndFacts3
theorem mmpm_node_rpmppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts3 mmpm_node_rpmppmEndSignData4 = some mmpm_node_rpmppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rpmppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts0 mmpm_node_rpmppmEnd.signs = some mmpm_node_rpmppmEndFacts4 := by
  let chunks := mmpm_node_rpmppmEndSignData1 ++ (mmpm_node_rpmppmEndSignData2 ++ (mmpm_node_rpmppmEndSignData3 ++ (mmpm_node_rpmppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rpmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts0 steps = some mmpm_node_rpmppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rpmppmEndSigns1_checked (replaySigns_compose mmpm_node_rpmppmEndSigns2_checked (replaySigns_compose mmpm_node_rpmppmEndSigns3_checked (mmpm_node_rpmppmEndSigns4_checked))))

theorem mmpm_node_rpmppmEndSeeds0_checked :
    (listSlice mmpm_node_rpmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndSeeds1_checked :
    (listSlice mmpm_node_rpmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndSeeds2_checked :
    (listSlice mmpm_node_rpmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndSeeds3_checked :
    (listSlice mmpm_node_rpmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndSeeds4_checked :
    (listSlice mmpm_node_rpmppmEnd.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndSeeds_checked : mmpm_node_rpmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmppmEndSeeds0_checked, mmpm_node_rpmppmEndSeeds1_checked, mmpm_node_rpmppmEndSeeds2_checked, mmpm_node_rpmppmEndSeeds3_checked, mmpm_node_rpmppmEndSeeds4_checked]

def mmpm_node_rpmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (526679) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (118337924473) 250000000000))⟩,
    ⟨34, true, ((mkRat (480927545353) 500000000000))⟩,
    ⟨37, true, ((mkRat (152323) 200000))⟩,
    ⟨47, true, ((mkRat (27309) 40000))⟩,
    ⟨48, true, ((mkRat (682119827803) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (823) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (19518957231) 200000000000))⟩,
    ⟨147, true, ((mkRat (5230957023) 40000000000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (986827617559) 1000000000000))⟩,
    ⟨37, false, ((mkRat (224212448323) 250000000000))⟩,
    ⟨47, false, ((mkRat (892322651197) 1000000000000))⟩,
    ⟨89, false, ((mkRat (132514935601) 250000000000))⟩,
    ⟨137, false, ((mkRat (885229) 1000000))⟩,
    ⟨347, false, ((mkRat (783630382441) 1000000000000))⟩,
    ⟨349, false, ((mkRat (174051070293) 500000000000))⟩,
    ⟨478, false, ((mkRat (485726037529) 1000000000000))⟩,
    ⟨479, false, ((mkRat (262724459223) 1000000000000))⟩,
    ⟨134, true, ((mkRat (141797) 500000))⟩,
    ⟨178, false, ((mkRat (513229) 1000000))⟩,
    ⟨38, true, ((mkRat (295371) 1000000))⟩,
    ⟨479, true, ((mkRat (57063) 500000))⟩,
    ⟨348, true, ((mkRat (85751) 500000))⟩,
    ⟨789, true, ((mkRat (26257) 250000))⟩,
    ⟨146, true, ((mkRat (18661) 125000))⟩,
    ⟨349, true, ((mkRat (101953) 500000))⟩,
    ⟨678, true, ((mkRat (107859) 1000000))⟩,
    ⟨169, true, ((mkRat (117291) 1000000))⟩,
    ⟨369, true, ((mkRat (95379) 1000000))⟩,
    ⟨47, true, ((mkRat (151801) 200000))⟩,
    ⟨37, true, ((mkRat (190883) 250000))⟩,
    ⟨134, true, ((mkRat (41911) 125000))⟩,
    ⟨147, true, ((mkRat (144059) 1000000))⟩,
    ⟨139, true, ((mkRat (30567) 100000))⟩,
    ⟨367, true, ((mkRat (293859) 1000000))⟩,
    ⟨379, true, ((mkRat (72757) 250000))⟩,
    ⟨349, false, ((mkRat (333449) 1000000))⟩,
    ⟨479, true, ((mkRat (12027) 100000))⟩,
    ⟨139, true, ((mkRat (6177) 15625))⟩,
    ⟨369, true, ((mkRat (131457) 1000000))⟩,
    ⟨137, true, ((mkRat (411711) 500000))⟩,
    ⟨379, false, ((mkRat (396901) 1000000))⟩,
    ⟨17, true, ((mkRat (119261) 250000))⟩,
    ⟨348, true, ((mkRat (210393) 1000000))⟩,
    ⟨368, true, ((mkRat (49829) 500000))⟩,
    ⟨789, true, ((mkRat (14339) 125000))⟩,
    ⟨146, true, ((mkRat (162941) 1000000))⟩,
    ⟨349, true, ((mkRat (213437) 1000000))⟩,
    ⟨134, true, ((mkRat (348941) 1000000))⟩,
    ⟨147, true, ((mkRat (9857) 62500))⟩,
    ⟨138, true, ((mkRat (142829) 500000))⟩,
    ⟨178, false, ((mkRat (506571) 1000000))⟩,
    ⟨379, true, ((mkRat (37589) 125000))⟩,
    ⟨349, false, ((mkRat (31657) 100000))⟩,
    ⟨479, true, ((mkRat (31621) 250000))⟩,
    ⟨478, false, ((mkRat (238979) 500000))⟩,
    ⟨139, true, ((mkRat (405483) 1000000))⟩,
    ⟨379, false, ((mkRat (193373) 500000))⟩,
    ⟨138, true, ((mkRat (36939) 125000))⟩,
    ⟨348, true, ((mkRat (218209) 1000000))⟩,
    ⟨789, true, ((mkRat (125499) 1000000))⟩,
    ⟨146, true, ((mkRat (164357) 1000000))⟩,
    ⟨349, true, ((mkRat (27523) 125000))⟩,
    ⟨134, true, ((mkRat (350357) 1000000))⟩,
    ⟨147, true, ((mkRat (19891) 125000))⟩,
    ⟨178, false, ((mkRat (496717) 1000000))⟩,
    ⟨379, true, ((mkRat (311499) 1000000))⟩,
    ⟨349, false, ((mkRat (302271) 1000000))⟩,
    ⟨479, true, ((mkRat (16113) 125000))⟩,
    ⟨479, false, ((mkRat (62987) 250000))⟩,
    ⟨478, false, ((mkRat (23367) 50000))⟩,
    ⟨139, true, ((mkRat (415293) 1000000))⟩,
    ⟨379, false, ((mkRat (47117) 125000))⟩,
    ⟨138, true, ((mkRat (305623) 1000000))⟩,
    ⟨348, true, ((mkRat (225553) 1000000))⟩,
    ⟨789, true, ((mkRat (135499) 1000000))⟩,
    ⟨146, true, ((mkRat (20563) 125000))⟩,
    ⟨349, true, ((mkRat (14137) 62500))⟩,
    ⟨19, true, ((mkRat (73357) 250000))⟩,
    ⟨17, true, ((mkRat (119857) 250000))⟩,
    ⟨134, true, ((mkRat (43813) 125000))⟩,
    ⟨147, true, ((mkRat (6371) 40000))⟩,
    ⟨379, true, ((mkRat (321499) 1000000))⟩,
    ⟨179, false, ((mkRat (148437) 1000000))⟩,
    ⟨349, false, ((mkRat (4522) 15625))⟩,
    ⟨479, true, ((mkRat (26151) 200000))⟩,
    ⟨479, false, ((mkRat (11797) 50000))⟩,
    ⟨178, false, ((mkRat (242517) 500000))⟩,
    ⟨478, false, ((mkRat (455159) 1000000))⟩,
    ⟨139, true, ((mkRat (212391) 500000))⟩,
    ⟨137, true, ((mkRat (839281) 1000000))⟩,
    ⟨379, false, ((mkRat (367447) 1000000))⟩,
    ⟨138, true, ((mkRat (319931) 1000000))⟩,
    ⟨348, true, ((mkRat (116449) 500000))⟩,
    ⟨789, true, ((mkRat (145329) 1000000))⟩,
    ⟨146, true, ((mkRat (82383) 500000))⟩,
    ⟨349, true, ((mkRat (236117) 1000000))⟩,
    ⟨19, true, ((mkRat (60041) 200000))⟩,
    ⟨17, true, ((mkRat (97241) 200000))⟩,
    ⟨134, true, ((mkRat (175383) 500000))⟩,
    ⟨147, true, ((mkRat (159537) 1000000))⟩,
    ⟨379, true, ((mkRat (331329) 1000000))⟩,
    ⟨139, false, ((mkRat (4609) 10000))⟩,
    ⟨349, false, ((mkRat (69179) 250000))⟩,
    ⟨479, true, ((mkRat (66311) 500000))⟩,
    ⟨479, false, ((mkRat (43237) 200000))⟩,
    ⟨189, false, ((mkRat (204057) 1000000))⟩,
    ⟨478, false, ((mkRat (441677) 1000000))⟩,
    ⟨139, true, ((mkRat (439431) 1000000))⟩,
    ⟨137, true, ((mkRat (10797) 12500))⟩,
    ⟨379, false, ((mkRat (176399) 500000))⟩,
    ⟨347, true, ((mkRat (175017) 250000))⟩,
    ⟨789, false, ((mkRat (83399) 500000))⟩,
    ⟨479, true, ((mkRat (133259) 1000000))⟩,
    ⟨149, false, ((mkRat (167729) 1000000))⟩,
    ⟨349, true, ((mkRat (51807) 200000))⟩,
    ⟨789, true, ((mkRat (7807) 50000))⟩,
    ⟨146, true, ((mkRat (20687) 125000))⟩,
    ⟨134, false, ((mkRat (20731) 50000))⟩,
    ⟨347, true, ((mkRat (734771) 1000000))⟩,
    ⟨13, true, ((mkRat (128047) 200000))⟩,
    ⟨17, true, ((mkRat (121429) 200000))⟩,
    ⟨47, true, ((mkRat (24993) 31250))⟩,
    ⟨134, false, ((mkRat (184797) 500000))⟩,
    ⟨67, false, ((mkRat (45743) 500000))⟩]
theorem mmpm_node_rpmppmEndRecords_eq : mmpm_node_rpmppmEndRecords = mmpm_node_rpmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmppmEndArea0_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea1_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea2_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea3_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea4_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea5_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea6_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea7_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea8_checked :
    mmpm_node_rpmppmEnd.area.checkSlice .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 mmpm_node_rpmppmEndRecords (96,11) = true := by
  decide +kernel

theorem mmpm_node_rpmppmEndArea_checked :
    mmpm_node_rpmppmEnd.area.check .mmpm mmpm_node_rpmppmEndInput mmpm_node_rpmppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 11)] mmpm_node_rpmppmEndRecords_eq (by decide +kernel) mmpm_node_rpmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmppmEndArea0_checked, mmpm_node_rpmppmEndArea1_checked, mmpm_node_rpmppmEndArea2_checked, mmpm_node_rpmppmEndArea3_checked, mmpm_node_rpmppmEndArea4_checked, mmpm_node_rpmppmEndArea5_checked, mmpm_node_rpmppmEndArea6_checked, mmpm_node_rpmppmEndArea7_checked, mmpm_node_rpmppmEndArea8_checked]

theorem mmpm_node_rpmppmEnd_checked : mmpm_node_rpmppmEnd.check .mmpm mmpm_node_rpmppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rpmppmEndSigns_checked mmpm_node_rpmppmEndArea_checked
  rw [← mmpm_node_rpmppmEndRecords_eq]
  decide +kernel

def mmpm_node_rpmppm : Branch :=
  .refine mmpm_node_rpmppmStage0 (.area mmpm_node_rpmppmEnd)

theorem mmpm_node_rpmppm_checked : mmpm_node_rpmppm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  change mmpm_node_rpmppmStage0.check .mmpm mmpm_node_rpmppmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) && (mmpm_node_rpmppmEnd.check .mmpm mmpm_node_rpmppmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 6, 8) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))) = true
  rw [mmpm_node_rpmppmStage0_checked, mmpm_node_rpmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
