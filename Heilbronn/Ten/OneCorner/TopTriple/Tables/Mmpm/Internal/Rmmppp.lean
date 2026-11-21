module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppp in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpppStage0 : Stage :=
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
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (57994315693) 100000000000)),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [30, 24, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [19, 1, 14, 6, 33], ⟨areaIndex (0, 3, 6), true, ((mkRat (96857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [17, 22, 18, 21, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [17, 25, 39, 24, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 12, 25, 11, 37], ⟨areaIndex (7, 8, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 38, 40, 7, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (82859) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [16, 11, 23, 6, 40, 7, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (108013) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 40, 11, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (103961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 5, 28], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [17, 5, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [40, 5, 29], ⟨areaIndex (0, 4, 9), true, ((mkRat (221781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (289961) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (289961) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [27, 16, 42, 38, 12, 22, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (110477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [29, 43, 9, 38, 2, 13, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (113119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 49, 7, 42, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (114821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [30, 49, 7, 42, 46, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (303333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 48, 47, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (105681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [30, 24, 48, 47, 10, 50], ⟨areaIndex (7, 8, 9), true, ((mkRat (99279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [32, 16, 52, 14, 0, 3, 4], ⟨areaIndex (0, 2, 6), true, ((mkRat (147753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [35, 56, 22, 21, 17, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [36, 56, 25, 24, 17, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (134427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [36, 56, 25, 24, 16, 54, 20], ⟨areaIndex (3, 6, 9), true, ((mkRat (3973) 31250))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (296477) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 14, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (299119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [58, 46, 21, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (230751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [59, 63, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [59, 45, 24, 5, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (46177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [64, 65, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (34949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 61, 25, 48, 55], ⟨areaIndex (7, 8, 9), true, ((mkRat (103213) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 53, 66, 7, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (172593) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 66, 48, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (21119) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (58319) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 69], ⟨areaIndex (4, 6, 7), true, ((mkRat (58319) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 67], ⟨areaIndex (4, 7, 8), true, ((mkRat (289213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [27, 16, 68, 53, 61, 22, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (2803) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [29, 60, 9, 53, 2, 62, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (23059) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 71, 7, 68, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (47031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [30, 71, 7, 68, 46, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (76161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 70, 65, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (526771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 70, 65, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (296623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 72, 21, 64, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (234701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 78, 66, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (47149) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [36, 67, 25, 24, 16, 76, 20], ⟨areaIndex (3, 6, 9), true, ((mkRat (127349) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 73], ⟨areaIndex (0, 8, 9), true, ((mkRat (7453) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 14, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (60259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [66, 79, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (70363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [84, 80, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (141151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 82, 25, 70, 77], ⟨areaIndex (7, 8, 9), true, ((mkRat (6507) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 75, 85, 7, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (173707) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 85, 70, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (26469) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 88], ⟨areaIndex (0, 7, 9), true, ((mkRat (72969) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 88], ⟨areaIndex (4, 6, 7), true, ((mkRat (72969) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 86], ⟨areaIndex (4, 7, 8), true, ((mkRat (4533) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [27, 16, 87, 75, 82, 22, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (56137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [29, 81, 9, 75, 2, 83, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (115531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 90, 7, 87, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (14753) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [30, 90, 7, 87, 46, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (304869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 89, 80, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (52649) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 89, 80, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (296837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 91, 21, 84, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (236587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 97, 85, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (236971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [36, 86, 25, 24, 16, 95, 20], ⟨areaIndex (3, 6, 9), true, ((mkRat (25477) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 92], ⟨areaIndex (0, 8, 9), true, ((mkRat (149137) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 14, 93], ⟨areaIndex (1, 3, 4), true, ((mkRat (301531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [85, 98, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (28281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [103, 99, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (70769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 101, 25, 89, 96], ⟨areaIndex (7, 8, 9), true, ((mkRat (26061) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 94, 104, 7, 35], ⟨areaIndex (0, 4, 6), true, ((mkRat (34783) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 104, 89, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (105939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 107], ⟨areaIndex (0, 7, 9), true, ((mkRat (291939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [34, 103, 21], ⟨areaIndex (4, 7, 8), false, ((mkRat (573009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 104, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (143219) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (291939) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 105], ⟨areaIndex (4, 7, 8), true, ((mkRat (72561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [27, 16, 106, 94, 101, 22, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (3509) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [29, 100, 9, 94, 2, 102, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (28889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 111, 7, 106, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (47243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [30, 111, 7, 106, 46, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (304919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 108, 99, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (526427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 108, 99, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (59377) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 112, 21, 103, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (237201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 118, 104, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (118661) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [109, 105, 25, 24, 16, 116, 20], ⟨areaIndex (3, 6, 9), true, ((mkRat (63697) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 113], ⟨areaIndex (0, 8, 9), true, ((mkRat (18643) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 14, 114], ⟨areaIndex (1, 3, 4), true, ((mkRat (75389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [104, 119, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (141613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [124, 120, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (70827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 122, 25, 108, 117], ⟨areaIndex (7, 8, 9), true, ((mkRat (104271) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 115, 125, 7, 110], ⟨areaIndex (0, 4, 6), true, ((mkRat (34801) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 125, 108, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (26489) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 128], ⟨areaIndex (0, 7, 9), true, ((mkRat (72989) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 125, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (14319) 25000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 128], ⟨areaIndex (4, 6, 7), true, ((mkRat (72989) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 126], ⟨areaIndex (4, 7, 8), true, ((mkRat (290271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [27, 16, 127, 115, 122, 22, 25], ⟨areaIndex (6, 8, 9), true, ((mkRat (11229) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [29, 121, 9, 115, 2, 123, 15], ⟨areaIndex (1, 4, 6), true, ((mkRat (115559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 131, 7, 127, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (236287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 129, 120, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (52641) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 129, 120, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (148449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 132, 21, 124, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (23739) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 137, 125, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (237427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 133], ⟨areaIndex (0, 8, 9), true, ((mkRat (29829) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 14, 134], ⟨areaIndex (1, 3, 4), true, ((mkRat (301559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [125, 138, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (35419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [142, 139, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (17711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 140, 25, 129, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (104277) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 135, 143, 7, 130], ⟨areaIndex (0, 4, 6), true, ((mkRat (87029) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 143, 129, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (105961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [141, 27, 26], ⟨areaIndex (0, 1, 3), false, ((mkRat (28027) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 146], ⟨areaIndex (0, 7, 9), true, ((mkRat (291961) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 143, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (286363) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 146], ⟨areaIndex (4, 6, 7), true, ((mkRat (291961) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (290277) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [147], ⟨areaIndex (0, 2, 4), false, ((mkRat (28027) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 150, 7, 145, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (23633) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 148, 139, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (105281) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 148, 139, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (296901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 151, 21, 142, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (237447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 155, 143, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (237457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [143, 156, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (28339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [158, 157, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 140, 25, 148, 154], ⟨areaIndex (7, 8, 9), true, ((mkRat (104279) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 153, 159, 7, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (174077) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 159, 148, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (52981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 162], ⟨areaIndex (0, 7, 9), true, ((mkRat (145981) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 159, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (114543) 200000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 162], ⟨areaIndex (4, 6, 7), true, ((mkRat (145981) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 160], ⟨areaIndex (4, 7, 8), true, ((mkRat (290279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 165, 7, 161, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (47269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 163, 157, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (131601) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [30, 24, 163, 157, 5, 34], ⟨areaIndex (3, 4, 9), false, ((mkRat (73921) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 163, 157, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (148451) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 166, 21, 158, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (29683) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 170, 159, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (237467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [159, 171, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [173, 172, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 140, 25, 163, 168], ⟨areaIndex (7, 8, 9), true, ((mkRat (2607) 25000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 167, 174, 7, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (174083) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [7, 174, 163, 16, 9, 17, 27], ⟨areaIndex (6, 7, 9), true, ((mkRat (105963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [7, 9, 177], ⟨areaIndex (0, 7, 9), true, ((mkRat (291963) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 174, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [24, 23, 177], ⟨areaIndex (4, 6, 7), true, ((mkRat (291963) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 175], ⟨areaIndex (4, 7, 8), true, ((mkRat (7257) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 180, 7, 176, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (4727) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [30, 180, 7, 176, 46, 17], ⟨areaIndex (3, 6, 7), true, ((mkRat (304939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [30, 24, 178, 172, 30], ⟨areaIndex (0, 4, 9), false, ((mkRat (526403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [30, 24, 178, 172, 46, 17], ⟨areaIndex (3, 7, 9), true, ((mkRat (296903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 181, 21, 173, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (237469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [34, 181, 21, 173, 34], ⟨areaIndex (3, 4, 8), false, ((mkRat (212067) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 185, 174, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [174, 186, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [189, 188, 25, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 182, 190, 7, 179], ⟨areaIndex (0, 4, 6), true, ((mkRat (34817) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [190, 5, 184], ⟨areaIndex (0, 3, 9), true, ((mkRat (563473) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 190, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (572711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [27, 16, 191, 182, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (5879) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [30, 180, 7, 191, 5, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (236351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 181, 21, 189, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [34, 24, 185, 190, 5, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (237471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [190, 196, 22, 5, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [17, 9, 24, 195, 190, 7, 193], ⟨areaIndex (0, 4, 6), true, ((mkRat (87043) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [34, 181, 21, 198, 5, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (237471) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 152 (0, 2, 4) true, [((mkRat (28027) 31250), []), (-1, [1])]⟩,
    ⟨.endpoint 147 (0, 1, 3) false, [((mkRat (28027) 31250), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 141 (1, 3, 4) true, [((mkRat (698441) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 57 (0, 2, 6) true, [((mkRat (-147753) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 183 (3, 6, 7) false, [((mkRat (-304939) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 180 (4, 6, 7) true, [((mkRat (-291963) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 194 (0, 1, 6) false, [((mkRat (-5879) 62500), []), (1, [0, 6])]⟩,
    ⟨.endpoint 181 (4, 7, 8) false, [((mkRat (-7257) 25000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 198 (3, 4, 8) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 185 (3, 7, 9) true, [((mkRat (-296903) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 190 (3, 4, 9) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 7 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 9 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 14 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 192 (0, 3, 9) true, [((mkRat (-563473) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 199 (0, 4, 6) false, [((mkRat (-87043) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 178 (0, 7, 9) true, [((mkRat (-291963) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (4873) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 200, (mkRat (237471) 1000000)⟩, ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 5, (mkRat (37926928039) 40000000000)⟩, ⟨.record 29, (mkRat (42987801349) 50000000000)⟩, ⟨.record 197, (mkRat (237471) 1000000)⟩, ⟨.record 169, (mkRat (73921) 200000)⟩⟩, false, ⟨.record 184, (mkRat (526403) 1000000)⟩⟩, [((mkRat (-153128516799) 200000000000), []), ((mkRat (153128516799) 200000000000), [2, 3]), ((mkRat (-258409116799) 200000000000), [2, 12]), ((mkRat (258409116799) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (4873) 10000)), ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (93) 1000)⟩, ⟨.record 197, (mkRat (237471) 1000000)⟩, ⟨.record 200, (mkRat (237471) 1000000)⟩, ⟨.record 187, (mkRat (212067) 500000)⟩, ⟨.record 5, (mkRat (37926928039) 40000000000)⟩, ⟨.record 31, (mkRat (42987801349) 50000000000)⟩⟩, false, ⟨.record 27, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-258409116799) 200000000000), []), ((mkRat (258409116799) 200000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-258409116799) 200000000000), [3, 11]), ((mkRat (258409116799) 200000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, false, ((mkRat (28027) 31250))⟩,
    ⟨1, 0, false, ((mkRat (28027) 31250))⟩,
    ⟨2, 3, true, ((mkRat (51847) 500000))⟩,
    ⟨3, 2, false, ((mkRat (225711) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (876039) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (875727) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (874413) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (20593) 125000))⟩,
    ⟨6, 6, false, ((mkRat (660637) 1000000))⟩,
    ⟨7, 7, false, ((mkRat (674287) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (107573) 1000000))⟩,
    ⟨9, 11, false, ((mkRat (338069) 500000))⟩,
    ⟨10, 10, true, ((mkRat (292221) 500000))⟩,
    ⟨10, 11, true, ((mkRat (363289) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (33479) 50000))⟩,
    ⟨12, 13, false, ((mkRat (896241) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (91223) 250000))⟩,
    ⟨13, 13, true, ((mkRat (295393) 500000))⟩,
    ⟨14, 7, true, ((mkRat (46801) 250000))⟩,
    ⟨15, 6, true, ((mkRat (11249) 62500))⟩,
    ⟨16, 7, true, ((mkRat (298647) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (300243) 500000))⟩,
    ⟨18, 6, true, ((mkRat (205053) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (152877) 250000))⟩,
    ⟨20, 1, false, ((mkRat (874413) 1000000))⟩,
    ⟨21, 0, false, ((mkRat (431153) 500000))⟩,
    ⟨22, 1, false, ((mkRat (431153) 500000))⟩,
    ⟨23, 13, true, ((mkRat (615911) 1000000))⟩,
    ⟨24, 10, true, ((mkRat (73413) 125000))⟩,
    ⟨25, 1, true, ((mkRat (412031) 1000000))⟩,
    ⟨25, 2, true, ((mkRat (2157) 20000))⟩,
    ⟨2, 3, true, ((mkRat (2157) 20000))⟩,
    ⟨3, 2, false, ((mkRat (27763) 125000))⟩,
    ⟨3, 3, false, ((mkRat (27763) 125000))⟩,
    ⟨3, 8, true, ((mkRat (442873) 500000))⟩,
    ⟨3, 9, true, ((mkRat (442873) 500000))⟩,
    ⟨6, 6, false, ((mkRat (329099) 500000))⟩,
    ⟨7, 7, false, ((mkRat (672743) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (447879) 500000))⟩,
    ⟨9, 11, false, ((mkRat (674629) 1000000))⟩,
    ⟨10, 10, true, ((mkRat (296027) 500000))⟩,
    ⟨10, 11, true, ((mkRat (14837) 40000))⟩,
    ⟨11, 12, false, ((mkRat (333603) 500000))⟩,
    ⟨12, 13, false, ((mkRat (447879) 500000))⟩,
    ⟨13, 12, true, ((mkRat (14837) 40000))⟩,
    ⟨14, 6, false, ((mkRat (327263) 500000))⟩,
    ⟨15, 6, true, ((mkRat (227489) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (3809) 12500))⟩,
    ⟨19, 13, true, ((mkRat (155127) 250000))⟩,
    ⟨20, 0, true, ((mkRat (412031) 1000000))⟩,
    ⟨21, 0, false, ((mkRat (427239) 500000))⟩,
    ⟨22, 1, false, ((mkRat (427239) 500000))⟩,
    ⟨24, 10, true, ((mkRat (29669) 50000))⟩,
    ⟨25, 1, true, ((mkRat (209361) 500000))⟩,
    ⟨25, 2, true, ((mkRat (54419) 500000))⟩,
    ⟨2, 0, true, ((mkRat (209361) 500000))⟩,
    ⟨2, 3, true, ((mkRat (54419) 500000))⟩,
    ⟨3, 2, false, ((mkRat (110621) 500000))⟩,
    ⟨3, 3, false, ((mkRat (110621) 500000))⟩,
    ⟨3, 8, true, ((mkRat (221899) 250000))⟩,
    ⟨3, 9, true, ((mkRat (221899) 250000))⟩,
    ⟨7, 7, false, ((mkRat (33619) 50000))⟩,
    ⟨26, 10, false, ((mkRat (447821) 500000))⟩,
    ⟨9, 11, false, ((mkRat (168567) 250000))⟩,
    ⟨10, 10, true, ((mkRat (593579) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (74441) 200000))⟩,
    ⟨11, 12, false, ((mkRat (666837) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (447821) 500000))⟩,
    ⟨13, 12, true, ((mkRat (74441) 200000))⟩,
    ⟨14, 6, false, ((mkRat (40797) 62500))⟩,
    ⟨15, 6, true, ((mkRat (230469) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (77361) 250000))⟩,
    ⟨19, 13, true, ((mkRat (62233) 100000))⟩,
    ⟨21, 0, false, ((mkRat (106651) 125000))⟩,
    ⟨22, 1, false, ((mkRat (106651) 125000))⟩,
    ⟨24, 10, true, ((mkRat (594623) 1000000))⟩],
    [((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (40797) 62500)), ((mkRat (77361) 250000), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (594623) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]⟩⟩

def mmpm_node_rmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-5157120063) 31250000000)),
    .box (0, 3, 8) true ((mkRat (-43512843159) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-237398824223) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-2042757601) 25000000000)),
    .box (0, 4, 8) false ((mkRat (-55680824893) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-43512843159) 250000000000)),
    .box (0, 8, 9) true ((mkRat (39787559363) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-605884331) 6250000000)),
    .box (1, 2, 9) true ((mkRat (-15072665877) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-434290503) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-11628632251) 500000000000)),
    .box (2, 4, 8) false ((mkRat (2336409497) 100000000000)),
    .box (2, 4, 9) false ((mkRat (4385579961) 50000000000)),
    .box (2, 6, 7) false ((mkRat (11117469243) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-2183967821) 50000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (28263716541) 50000000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (76924658259) 125000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (209361) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (237762994359) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (333177) 500000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247038572439) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (112924478319) 125000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (85513195221) 100000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (112924478319) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (85513195221) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (445581) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (198542427561) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (55946704779) 100000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (55946704779) 100000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [24, 19, 9], ⟨areaIndex (0, 4, 9), false, ((mkRat (132849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 7⟩), [15, 0, 11, 4, 26], ⟨areaIndex (0, 3, 6), true, ((mkRat (20063) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [13, 17, 14, 16, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (65411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [13, 20, 32, 19, 29], ⟨areaIndex (3, 4, 9), true, ((mkRat (137109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 10, 20, 9, 30], ⟨areaIndex (7, 8, 9), true, ((mkRat (19531) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 31, 33, 5, 28], ⟨areaIndex (0, 4, 6), true, ((mkRat (34301) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 33, 9, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (104477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 3, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (92707) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 3, 24], ⟨areaIndex (0, 3, 7), true, ((mkRat (92707) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 3, 23], ⟨areaIndex (0, 4, 9), true, ((mkRat (233029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 36], ⟨areaIndex (0, 7, 9), true, ((mkRat (290477) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (290477) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 34], ⟨areaIndex (4, 7, 8), true, ((mkRat (56731) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [21, 12, 35, 31, 10, 17, 20], ⟨areaIndex (6, 8, 9), true, ((mkRat (22101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 41, 5, 35, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (47741) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 40, 39, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (519919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [24, 19, 40, 39, 8, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (5039) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [28, 46, 17, 16, 13, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (69077) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [29, 46, 20, 19, 13, 47], ⟨areaIndex (3, 4, 9), true, ((mkRat (17291) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [6, 7, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (59301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [47, 38, 16, 3, 27], ⟨areaIndex (0, 3, 8), true, ((mkRat (24039) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [48, 50, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (142317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [48, 37, 19, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (30069) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [51, 52, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (71733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 49, 20, 40, 45], ⟨areaIndex (7, 8, 9), true, ((mkRat (20999) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 44, 53, 5, 28], ⟨areaIndex (0, 4, 6), true, ((mkRat (178891) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 53, 40, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (26539) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 54, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (74859) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (73039) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 53, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (69713) 125000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 56], ⟨areaIndex (4, 6, 7), true, ((mkRat (73039) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 54], ⟨areaIndex (4, 7, 8), true, ((mkRat (58199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 60, 5, 55, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (244769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 58, 52, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (3239) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 58, 52, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (300787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 61, 16, 51, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (244277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 64, 53, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (4907) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [53, 65, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (72207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [67, 66, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (72433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 57, 20, 58, 63], ⟨areaIndex (7, 8, 9), true, ((mkRat (106163) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 62, 68, 5, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (180701) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 68, 58, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (21289) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 69, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (60167) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 71], ⟨areaIndex (0, 7, 9), true, ((mkRat (58489) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 68, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (34769) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 71], ⟨areaIndex (4, 6, 7), true, ((mkRat (58489) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 69], ⟨areaIndex (4, 7, 8), true, ((mkRat (292163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 75, 5, 70, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (49251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 73, 66, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (517951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 73, 66, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (301009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 76, 16, 67, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (61559) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 79, 68, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (123329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [68, 80, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (72573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [82, 81, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (72649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 72, 20, 73, 78], ⟨areaIndex (7, 8, 9), true, ((mkRat (4261) 40000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 77, 83, 5, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (181477) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 83, 73, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (106513) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 84, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (301269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (292513) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 83, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (17371) 31250))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 86], ⟨areaIndex (4, 6, 7), true, ((mkRat (292513) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 84], ⟨areaIndex (4, 7, 8), true, ((mkRat (11701) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 90, 5, 85, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (61723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 88, 81, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (517883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 88, 81, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (301061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 91, 16, 82, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (246919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 94, 83, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (247061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [83, 95, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (72693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [97, 96, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (36359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 87, 20, 88, 93], ⟨areaIndex (7, 8, 9), true, ((mkRat (106629) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 92, 98, 5, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (181747) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 98, 88, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (106533) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 99, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (301393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 101], ⟨areaIndex (0, 7, 9), true, ((mkRat (292533) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 98, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (277867) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 101], ⟨areaIndex (4, 6, 7), true, ((mkRat (292533) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 99], ⟨areaIndex (4, 7, 8), true, ((mkRat (292629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 105, 5, 100, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (247113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 103, 96, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (517863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 103, 96, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (301077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 106, 16, 97, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (247143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 109, 98, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (24719) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [98, 110, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (18183) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [112, 111, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (3637) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 102, 20, 103, 108], ⟨areaIndex (7, 8, 9), true, ((mkRat (106659) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 107, 113, 5, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (181837) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 113, 103, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (106539) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 114, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (301429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 116], ⟨areaIndex (0, 7, 9), true, ((mkRat (292539) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 113, 19], ⟨areaIndex (3, 7, 9), false, ((mkRat (55569) 100000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 116], ⟨areaIndex (4, 6, 7), true, ((mkRat (292539) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 114], ⟨areaIndex (4, 7, 8), true, ((mkRat (292659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [24, 120, 5, 115, 3, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (247187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 118, 111, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (517857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 118, 111, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (301081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 121, 16, 112, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (15451) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 124, 113, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (247231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [113, 125, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (145489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [127, 126, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (72747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 117, 20, 118, 123], ⟨areaIndex (7, 8, 9), true, ((mkRat (26667) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [13, 7, 19, 122, 128, 5, 119], ⟨areaIndex (0, 4, 6), true, ((mkRat (90933) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 128, 118, 12, 7, 13, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (106541) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 129, 37, 17, 38, 20, 27], ⟨areaIndex (0, 8, 9), true, ((mkRat (942) 3125))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 7, 131], ⟨areaIndex (0, 7, 9), true, ((mkRat (292541) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [19, 18, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (292541) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 129], ⟨areaIndex (4, 7, 8), true, ((mkRat (73167) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 3, 7, false⟩, [24, 134, 5, 130, 38, 13], ⟨areaIndex (3, 6, 7), true, ((mkRat (311609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [24, 19, 133, 126, 24], ⟨areaIndex (0, 4, 9), false, ((mkRat (103571) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [24, 19, 133, 126, 3, 27], ⟨areaIndex (3, 4, 9), false, ((mkRat (178669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [24, 19, 133, 126, 38, 13], ⟨areaIndex (3, 7, 9), true, ((mkRat (301083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 135, 16, 127, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (6181) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 139, 128, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (61811) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [128, 140, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (145497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [142, 141, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (145499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [19, 132, 20, 133, 137], ⟨areaIndex (7, 8, 9), true, ((mkRat (106671) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [19, 20, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (292671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 145, 16, 142, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (247247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [27, 145, 16, 142, 27], ⟨areaIndex (3, 4, 8), false, ((mkRat (408499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 139, 143, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (247249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [143, 146, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (291) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [149, 148, 20, 3, 25], ⟨areaIndex (3, 4, 9), true, ((mkRat (145501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 145, 16, 149, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (989) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [27, 19, 139, 150, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (247251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [150, 151, 17, 3, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (145501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [27, 145, 16, 153, 3, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (247251) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 136 (3, 6, 7) false, [((mkRat (-311609) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 134 (4, 6, 7) true, [((mkRat (-292541) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 16 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 145 (4, 7, 8) false, [((mkRat (-292671) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 153 (3, 4, 8) false, [((mkRat (-1145501) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 139 (3, 7, 9) true, [((mkRat (-301083) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 19 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 150 (3, 4, 9) false, [((mkRat (-1145501) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 7 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 11 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 133 (0, 7, 9) true, [((mkRat (-292541) 1000000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.relation (.contact 0), [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (1243) 2500), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 154, (mkRat (247251) 1000000)⟩, ⟨.record 17, (mkRat (93) 1000)⟩, ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 3, (mkRat (237762994359) 250000000000)⟩, ⟨.record 23, (mkRat (85513195221) 100000000000)⟩, ⟨.record 152, (mkRat (247251) 1000000)⟩, ⟨.record 138, (mkRat (178669) 500000)⟩⟩, false, ⟨.record 137, (mkRat (103571) 200000)⟩⟩, [((mkRat (-401757012613) 500000000000), []), ((mkRat (401757012613) 500000000000), [2, 3]), ((mkRat (-660684512613) 500000000000), [2, 12]), ((mkRat (660684512613) 500000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (1243) 2500)), ⟨.record 17, (mkRat (93) 1000)⟩, ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 152, (mkRat (247251) 1000000)⟩, ⟨.record 154, (mkRat (247251) 1000000)⟩, ⟨.record 147, (mkRat (408499) 1000000)⟩, ⟨.record 3, (mkRat (237762994359) 250000000000)⟩, ⟨.record 25, (mkRat (85513195221) 100000000000)⟩⟩, false, ⟨.record 21, (mkRat (247038572439) 250000000000)⟩⟩, [((mkRat (-660684512613) 500000000000), []), ((mkRat (660684512613) 500000000000), [2, 3]), ((mkRat (-247038572439) 250000000000), [2, 10]), ((mkRat (-660684512613) 500000000000), [3, 11]), ((mkRat (660684512613) 500000000000), [10]), ((mkRat (247038572439) 250000000000), [11])]⟩],
    [⟨0, 1, true, ((mkRat (210177) 500000))⟩,
    ⟨0, 2, true, ((mkRat (109) 1000))⟩,
    ⟨1, 0, true, ((mkRat (210177) 500000))⟩,
    ⟨1, 3, true, ((mkRat (109) 1000))⟩,
    ⟨2, 2, false, ((mkRat (2211) 10000))⟩,
    ⟨2, 3, false, ((mkRat (2211) 10000))⟩,
    ⟨2, 8, true, ((mkRat (8879) 10000))⟩,
    ⟨2, 9, true, ((mkRat (8879) 10000))⟩,
    ⟨3, 6, false, ((mkRat (650271) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (83959) 125000))⟩,
    ⟨5, 10, false, ((mkRat (895623) 1000000))⟩,
    ⟨6, 11, false, ((mkRat (335763) 500000))⟩,
    ⟨7, 10, true, ((mkRat (300387) 500000))⟩,
    ⟨7, 11, true, ((mkRat (376677) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (132417) 200000))⟩,
    ⟨9, 13, false, ((mkRat (895623) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (376677) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (116991) 500000))⟩,
    ⟨12, 7, true, ((mkRat (310889) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (39187) 62500))⟩,
    ⟨14, 0, false, ((mkRat (852999) 1000000))⟩,
    ⟨15, 1, false, ((mkRat (852999) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (317247) 500000))⟩,
    ⟨17, 10, true, ((mkRat (608751) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (26289) 62500))⟩,
    ⟨0, 2, true, ((mkRat (109027) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (26289) 62500))⟩,
    ⟨1, 3, true, ((mkRat (109027) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (221077) 1000000))⟩,
    ⟨2, 3, false, ((mkRat (221077) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (17759) 20000))⟩,
    ⟨2, 9, true, ((mkRat (17759) 20000))⟩,
    ⟨3, 6, false, ((mkRat (32513) 50000))⟩,
    ⟨4, 7, false, ((mkRat (335831) 500000))⟩,
    ⟨6, 11, false, ((mkRat (167879) 250000))⟩,
    ⟨7, 11, true, ((mkRat (376709) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (331037) 500000))⟩,
    ⟨10, 12, true, ((mkRat (376709) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (234601) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (77751) 250000))⟩,
    ⟨14, 0, false, ((mkRat (170593) 200000))⟩,
    ⟨15, 1, false, ((mkRat (170593) 200000))⟩,
    ⟨16, 13, true, ((mkRat (317253) 500000))⟩,
    ⟨17, 10, true, ((mkRat (121757) 200000))⟩,
    ⟨0, 1, true, ((mkRat (420667) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (420667) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (4693) 20000))⟩,
    ⟨12, 7, true, ((mkRat (311019) 1000000))⟩],
    [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]⟩⟩

def mmpm_node_rmmpppStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmpppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpppStage0SignData1 : List SignStep := (mmpm_node_rmmpppStage0.signs.drop 0).take 8
def mmpm_node_rmmpppStage0Facts1 : List SFact := mmpm_node_rmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage0Facts0
theorem mmpm_node_rmmpppStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts0 mmpm_node_rmmpppStage0SignData1 = some mmpm_node_rmmpppStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmpppStage0SignData2 : List SignStep := (mmpm_node_rmmpppStage0.signs.drop 8).take 8
def mmpm_node_rmmpppStage0Facts2 : List SFact := mmpm_node_rmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage0Facts1
theorem mmpm_node_rmmpppStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts1 mmpm_node_rmmpppStage0SignData2 = some mmpm_node_rmmpppStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmpppStage0SignData3 : List SignStep := (mmpm_node_rmmpppStage0.signs.drop 16).take 8
def mmpm_node_rmmpppStage0Facts3 : List SFact := mmpm_node_rmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage0Facts2
theorem mmpm_node_rmmpppStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts2 mmpm_node_rmmpppStage0SignData3 = some mmpm_node_rmmpppStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmpppStage0SignData4 : List SignStep := (mmpm_node_rmmpppStage0.signs.drop 24).take 5
def mmpm_node_rmmpppStage0Facts4 : List SFact := mmpm_node_rmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage0Facts3
theorem mmpm_node_rmmpppStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts3 mmpm_node_rmmpppStage0SignData4 = some mmpm_node_rmmpppStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts0 mmpm_node_rmmpppStage0.signs = some mmpm_node_rmmpppStage0Facts4 := by
  let chunks := mmpm_node_rmmpppStage0SignData1 ++ (mmpm_node_rmmpppStage0SignData2 ++ (mmpm_node_rmmpppStage0SignData3 ++ (mmpm_node_rmmpppStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts0 steps = some mmpm_node_rmmpppStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppStage0Signs1_checked (replaySigns_compose mmpm_node_rmmpppStage0Signs2_checked (replaySigns_compose mmpm_node_rmmpppStage0Signs3_checked (mmpm_node_rmmpppStage0Signs4_checked))))

theorem mmpm_node_rmmpppStage0Seeds0_checked :
    (listSlice mmpm_node_rmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Seeds1_checked :
    (listSlice mmpm_node_rmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Seeds2_checked :
    (listSlice mmpm_node_rmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Seeds3_checked :
    (listSlice mmpm_node_rmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Seeds4_checked :
    (listSlice mmpm_node_rmmpppStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Seeds_checked : mmpm_node_rmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage0Seeds0_checked, mmpm_node_rmmpppStage0Seeds1_checked, mmpm_node_rmmpppStage0Seeds2_checked, mmpm_node_rmmpppStage0Seeds3_checked, mmpm_node_rmmpppStage0Seeds4_checked]

def mmpm_node_rmmpppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨49, false, ((mkRat (269683) 500000))⟩,
    ⟨36, true, ((mkRat (96857) 500000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨789, true, ((mkRat (24053) 250000))⟩,
    ⟨46, true, ((mkRat (82859) 500000))⟩,
    ⟨369, true, ((mkRat (108013) 1000000))⟩,
    ⟨679, true, ((mkRat (103961) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (221781) 1000000))⟩,
    ⟨79, true, ((mkRat (289961) 1000000))⟩,
    ⟨467, true, ((mkRat (289961) 1000000))⟩,
    ⟨478, true, ((mkRat (70553) 250000))⟩,
    ⟨689, true, ((mkRat (110477) 1000000))⟩,
    ⟨146, true, ((mkRat (113119) 1000000))⟩,
    ⟨36, true, ((mkRat (114821) 500000))⟩,
    ⟨367, true, ((mkRat (303333) 1000000))⟩,
    ⟨49, false, ((mkRat (105681) 200000))⟩,
    ⟨789, true, ((mkRat (99279) 1000000))⟩,
    ⟨26, true, ((mkRat (147753) 1000000))⟩,
    ⟨348, true, ((mkRat (134279) 1000000))⟩,
    ⟨349, true, ((mkRat (134427) 1000000))⟩,
    ⟨369, true, ((mkRat (3973) 31250))⟩,
    ⟨89, true, ((mkRat (296477) 1000000))⟩,
    ⟨134, true, ((mkRat (299119) 1000000))⟩,
    ⟨38, true, ((mkRat (230751) 1000000))⟩,
    ⟨348, true, ((mkRat (138643) 1000000))⟩,
    ⟨49, true, ((mkRat (46177) 200000))⟩,
    ⟨349, true, ((mkRat (34949) 250000))⟩,
    ⟨789, true, ((mkRat (103213) 1000000))⟩,
    ⟨46, true, ((mkRat (172593) 1000000))⟩,
    ⟨679, true, ((mkRat (21119) 200000))⟩,
    ⟨79, true, ((mkRat (58319) 200000))⟩,
    ⟨467, true, ((mkRat (58319) 200000))⟩,
    ⟨478, true, ((mkRat (289213) 1000000))⟩,
    ⟨689, true, ((mkRat (2803) 25000))⟩,
    ⟨146, true, ((mkRat (23059) 200000))⟩,
    ⟨36, true, ((mkRat (47031) 200000))⟩,
    ⟨367, true, ((mkRat (76161) 250000))⟩,
    ⟨49, false, ((mkRat (526771) 1000000))⟩,
    ⟨379, true, ((mkRat (296623) 1000000))⟩,
    ⟨38, true, ((mkRat (234701) 1000000))⟩,
    ⟨49, true, ((mkRat (47149) 200000))⟩,
    ⟨369, true, ((mkRat (127349) 1000000))⟩,
    ⟨89, true, ((mkRat (7453) 25000))⟩,
    ⟨134, true, ((mkRat (60259) 200000))⟩,
    ⟨348, true, ((mkRat (70363) 500000))⟩,
    ⟨349, true, ((mkRat (141151) 1000000))⟩,
    ⟨789, true, ((mkRat (6507) 62500))⟩,
    ⟨46, true, ((mkRat (173707) 1000000))⟩,
    ⟨679, true, ((mkRat (26469) 250000))⟩,
    ⟨79, true, ((mkRat (72969) 250000))⟩,
    ⟨467, true, ((mkRat (72969) 250000))⟩,
    ⟨478, true, ((mkRat (4533) 15625))⟩,
    ⟨689, true, ((mkRat (56137) 500000))⟩,
    ⟨146, true, ((mkRat (115531) 1000000))⟩,
    ⟨36, true, ((mkRat (14753) 62500))⟩,
    ⟨367, true, ((mkRat (304869) 1000000))⟩,
    ⟨49, false, ((mkRat (52649) 100000))⟩,
    ⟨379, true, ((mkRat (296837) 1000000))⟩,
    ⟨38, true, ((mkRat (236587) 1000000))⟩,
    ⟨49, true, ((mkRat (236971) 1000000))⟩,
    ⟨369, true, ((mkRat (25477) 200000))⟩,
    ⟨89, true, ((mkRat (149137) 500000))⟩,
    ⟨134, true, ((mkRat (301531) 1000000))⟩,
    ⟨348, true, ((mkRat (28281) 200000))⟩,
    ⟨349, true, ((mkRat (70769) 500000))⟩,
    ⟨789, true, ((mkRat (26061) 250000))⟩,
    ⟨46, true, ((mkRat (34783) 200000))⟩,
    ⟨679, true, ((mkRat (105939) 1000000))⟩,
    ⟨79, true, ((mkRat (291939) 1000000))⟩,
    ⟨478, false, ((mkRat (573009) 1000000))⟩,
    ⟨379, false, ((mkRat (143219) 250000))⟩,
    ⟨467, true, ((mkRat (291939) 1000000))⟩,
    ⟨478, true, ((mkRat (72561) 250000))⟩,
    ⟨689, true, ((mkRat (3509) 31250))⟩,
    ⟨146, true, ((mkRat (28889) 250000))⟩,
    ⟨36, true, ((mkRat (47243) 200000))⟩,
    ⟨367, true, ((mkRat (304919) 1000000))⟩,
    ⟨49, false, ((mkRat (526427) 1000000))⟩,
    ⟨379, true, ((mkRat (59377) 200000))⟩,
    ⟨38, true, ((mkRat (237201) 1000000))⟩,
    ⟨49, true, ((mkRat (118661) 500000))⟩,
    ⟨369, true, ((mkRat (63697) 500000))⟩,
    ⟨89, true, ((mkRat (18643) 62500))⟩,
    ⟨134, true, ((mkRat (75389) 250000))⟩,
    ⟨348, true, ((mkRat (141613) 1000000))⟩,
    ⟨349, true, ((mkRat (70827) 500000))⟩,
    ⟨789, true, ((mkRat (104271) 1000000))⟩,
    ⟨46, true, ((mkRat (34801) 200000))⟩,
    ⟨679, true, ((mkRat (26489) 250000))⟩,
    ⟨79, true, ((mkRat (72989) 250000))⟩,
    ⟨379, false, ((mkRat (14319) 25000))⟩,
    ⟨467, true, ((mkRat (72989) 250000))⟩,
    ⟨478, true, ((mkRat (290271) 1000000))⟩,
    ⟨689, true, ((mkRat (11229) 100000))⟩,
    ⟨146, true, ((mkRat (115559) 1000000))⟩,
    ⟨36, true, ((mkRat (236287) 1000000))⟩,
    ⟨49, false, ((mkRat (52641) 100000))⟩,
    ⟨379, true, ((mkRat (148449) 500000))⟩,
    ⟨38, true, ((mkRat (23739) 100000))⟩,
    ⟨49, true, ((mkRat (237427) 1000000))⟩,
    ⟨89, true, ((mkRat (29829) 100000))⟩,
    ⟨134, true, ((mkRat (301559) 1000000))⟩,
    ⟨348, true, ((mkRat (35419) 250000))⟩,
    ⟨349, true, ((mkRat (17711) 125000))⟩,
    ⟨789, true, ((mkRat (104277) 1000000))⟩,
    ⟨46, true, ((mkRat (87029) 500000))⟩,
    ⟨679, true, ((mkRat (105961) 1000000))⟩,
    ⟨13, false, ((mkRat (28027) 31250))⟩,
    ⟨79, true, ((mkRat (291961) 1000000))⟩,
    ⟨379, false, ((mkRat (286363) 500000))⟩,
    ⟨467, true, ((mkRat (291961) 1000000))⟩,
    ⟨478, true, ((mkRat (290277) 1000000))⟩,
    ⟨24, false, ((mkRat (28027) 31250))⟩,
    ⟨36, true, ((mkRat (23633) 100000))⟩,
    ⟨49, false, ((mkRat (105281) 200000))⟩,
    ⟨379, true, ((mkRat (296901) 1000000))⟩,
    ⟨38, true, ((mkRat (237447) 1000000))⟩,
    ⟨49, true, ((mkRat (237457) 1000000))⟩,
    ⟨348, true, ((mkRat (28339) 200000))⟩,
    ⟨349, true, ((mkRat (141699) 1000000))⟩,
    ⟨789, true, ((mkRat (104279) 1000000))⟩,
    ⟨46, true, ((mkRat (174077) 1000000))⟩,
    ⟨679, true, ((mkRat (52981) 500000))⟩,
    ⟨79, true, ((mkRat (145981) 500000))⟩,
    ⟨379, false, ((mkRat (114543) 200000))⟩,
    ⟨467, true, ((mkRat (145981) 500000))⟩,
    ⟨478, true, ((mkRat (290279) 1000000))⟩,
    ⟨36, true, ((mkRat (47269) 200000))⟩,
    ⟨49, false, ((mkRat (131601) 250000))⟩,
    ⟨349, false, ((mkRat (73921) 200000))⟩,
    ⟨379, true, ((mkRat (148451) 500000))⟩,
    ⟨38, true, ((mkRat (29683) 125000))⟩,
    ⟨49, true, ((mkRat (237467) 1000000))⟩,
    ⟨348, true, ((mkRat (141701) 1000000))⟩,
    ⟨349, true, ((mkRat (70851) 500000))⟩,
    ⟨789, true, ((mkRat (2607) 25000))⟩,
    ⟨46, true, ((mkRat (174083) 1000000))⟩,
    ⟨679, true, ((mkRat (105963) 1000000))⟩,
    ⟨79, true, ((mkRat (291963) 1000000))⟩,
    ⟨379, false, ((mkRat (71589) 125000))⟩,
    ⟨467, true, ((mkRat (291963) 1000000))⟩,
    ⟨478, true, ((mkRat (7257) 25000))⟩,
    ⟨36, true, ((mkRat (4727) 20000))⟩,
    ⟨367, true, ((mkRat (304939) 1000000))⟩,
    ⟨49, false, ((mkRat (526403) 1000000))⟩,
    ⟨379, true, ((mkRat (296903) 1000000))⟩,
    ⟨38, true, ((mkRat (237469) 1000000))⟩,
    ⟨348, false, ((mkRat (212067) 500000))⟩,
    ⟨49, true, ((mkRat (23747) 100000))⟩,
    ⟨348, true, ((mkRat (70851) 500000))⟩,
    ⟨349, true, ((mkRat (141703) 1000000))⟩,
    ⟨46, true, ((mkRat (34817) 200000))⟩,
    ⟨39, true, ((mkRat (563473) 1000000))⟩,
    ⟨379, false, ((mkRat (572711) 1000000))⟩,
    ⟨16, true, ((mkRat (5879) 62500))⟩,
    ⟨36, true, ((mkRat (236351) 1000000))⟩,
    ⟨38, true, ((mkRat (23747) 100000))⟩,
    ⟨49, true, ((mkRat (237471) 1000000))⟩,
    ⟨348, true, ((mkRat (141703) 1000000))⟩,
    ⟨46, true, ((mkRat (87043) 500000))⟩,
    ⟨38, true, ((mkRat (237471) 1000000))⟩]
theorem mmpm_node_rmmpppStage0Records_eq : mmpm_node_rmmpppStage0Records = mmpm_node_rmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppStage0Area0_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area1_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area2_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area3_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area4_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area5_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area6_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area7_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area8_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area9_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area10_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area11_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area12_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area13_checked :
    mmpm_node_rmmpppStage0.area.checkSlice .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records (156,8) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Area_checked :
    mmpm_node_rmmpppStage0.area.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 8)] mmpm_node_rmmpppStage0Records_eq (by decide +kernel) mmpm_node_rmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage0Area0_checked, mmpm_node_rmmpppStage0Area1_checked, mmpm_node_rmmpppStage0Area2_checked, mmpm_node_rmmpppStage0Area3_checked, mmpm_node_rmmpppStage0Area4_checked, mmpm_node_rmmpppStage0Area5_checked, mmpm_node_rmmpppStage0Area6_checked, mmpm_node_rmmpppStage0Area7_checked, mmpm_node_rmmpppStage0Area8_checked, mmpm_node_rmmpppStage0Area9_checked, mmpm_node_rmmpppStage0Area10_checked, mmpm_node_rmmpppStage0Area11_checked, mmpm_node_rmmpppStage0Area12_checked, mmpm_node_rmmpppStage0Area13_checked]

theorem mmpm_node_rmmpppStage0Factors0_checked :
    (listSlice mmpm_node_rmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Factors1_checked :
    (listSlice mmpm_node_rmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Factors2_checked :
    (listSlice mmpm_node_rmmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Factors3_checked :
    (listSlice mmpm_node_rmmpppStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Factors_checked : mmpm_node_rmmpppStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage0Factors0_checked, mmpm_node_rmmpppStage0Factors1_checked, mmpm_node_rmmpppStage0Factors2_checked, mmpm_node_rmmpppStage0Factors3_checked]

def mmpm_node_rmmpppStage0CutData1 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpppStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (28027) 31250)), ((mkRat (6383) 15625), (mkRat (28027) 31250)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (876039) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpppStage0Cut1_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0CutData1 = some mmpm_node_rmmpppStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData2 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpppStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (874413) 1000000)), ((mkRat (6383) 15625), (mkRat (28027) 31250)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (660637) 1000000)), ((mkRat (20593) 125000), (mkRat (674287) 1000000)), ((mkRat (876039) 1000000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpppStage0Cut2_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox1 mmpm_node_rmmpppStage0CutData2 = some mmpm_node_rmmpppStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData3 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpppStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (874413) 1000000)), ((mkRat (6383) 15625), (mkRat (28027) 31250)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (107573) 1000000), (mkRat (660637) 1000000)), ((mkRat (20593) 125000), (mkRat (674287) 1000000)), ((mkRat (876039) 1000000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (292221) 500000), (mkRat (448253) 500000)), ((mkRat (363289) 1000000), (mkRat (338069) 500000)), ((mkRat (36229) 100000), (mkRat (33479) 50000)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpppStage0Cut3_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox2 mmpm_node_rmmpppStage0CutData3 = some mmpm_node_rmmpppStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData4 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpppStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (874413) 1000000)), ((mkRat (6383) 15625), (mkRat (28027) 31250)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (11249) 62500), (mkRat (660637) 1000000)), ((mkRat (46801) 250000), (mkRat (674287) 1000000)), ((mkRat (876039) 1000000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (292221) 500000), (mkRat (448253) 500000)), ((mkRat (363289) 1000000), (mkRat (338069) 500000)), ((mkRat (91223) 250000), (mkRat (33479) 50000)), ((mkRat (295393) 500000), (mkRat (896241) 1000000))]
theorem mmpm_node_rmmpppStage0Cut4_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox3 mmpm_node_rmmpppStage0CutData4 = some mmpm_node_rmmpppStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData5 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpppStage0CutBox5 : Box := [((mkRat (6383) 15625), (mkRat (874413) 1000000)), ((mkRat (6383) 15625), (mkRat (874413) 1000000)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205053) 1000000), (mkRat (660637) 1000000)), ((mkRat (298647) 1000000), (mkRat (674287) 1000000)), ((mkRat (876039) 1000000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (292221) 500000), (mkRat (448253) 500000)), ((mkRat (363289) 1000000), (mkRat (338069) 500000)), ((mkRat (91223) 250000), (mkRat (33479) 50000)), ((mkRat (152877) 250000), (mkRat (896241) 1000000))]
theorem mmpm_node_rmmpppStage0Cut5_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox4 mmpm_node_rmmpppStage0CutData5 = some mmpm_node_rmmpppStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData6 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpppStage0CutBox6 : Box := [((mkRat (6383) 15625), (mkRat (431153) 500000)), ((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (50719) 500000), (mkRat (225711) 1000000)), ((mkRat (51847) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205053) 1000000), (mkRat (660637) 1000000)), ((mkRat (298647) 1000000), (mkRat (674287) 1000000)), ((mkRat (876039) 1000000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (73413) 125000), (mkRat (448253) 500000)), ((mkRat (363289) 1000000), (mkRat (338069) 500000)), ((mkRat (91223) 250000), (mkRat (33479) 50000)), ((mkRat (615911) 1000000), (mkRat (896241) 1000000))]
theorem mmpm_node_rmmpppStage0Cut6_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox5 mmpm_node_rmmpppStage0CutData6 = some mmpm_node_rmmpppStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData7 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpppStage0CutBox7 : Box := [((mkRat (6383) 15625), (mkRat (431153) 500000)), ((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205053) 1000000), (mkRat (660637) 1000000)), ((mkRat (298647) 1000000), (mkRat (674287) 1000000)), ((mkRat (442873) 500000), 1), ((mkRat (875727) 1000000), 1), ((mkRat (73413) 125000), (mkRat (448253) 500000)), ((mkRat (363289) 1000000), (mkRat (338069) 500000)), ((mkRat (91223) 250000), (mkRat (33479) 50000)), ((mkRat (615911) 1000000), (mkRat (896241) 1000000))]
theorem mmpm_node_rmmpppStage0Cut7_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox6 mmpm_node_rmmpppStage0CutData7 = some mmpm_node_rmmpppStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData8 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpppStage0CutBox8 : Box := [((mkRat (6383) 15625), (mkRat (431153) 500000)), ((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205053) 1000000), (mkRat (329099) 500000)), ((mkRat (298647) 1000000), (mkRat (672743) 1000000)), ((mkRat (442873) 500000), 1), ((mkRat (442873) 500000), 1), ((mkRat (73413) 125000), (mkRat (447879) 500000)), ((mkRat (363289) 1000000), (mkRat (674629) 1000000)), ((mkRat (91223) 250000), (mkRat (33479) 50000)), ((mkRat (615911) 1000000), (mkRat (896241) 1000000))]
theorem mmpm_node_rmmpppStage0Cut8_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox7 mmpm_node_rmmpppStage0CutData8 = some mmpm_node_rmmpppStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData9 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpppStage0CutBox9 : Box := [((mkRat (6383) 15625), (mkRat (431153) 500000)), ((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205053) 1000000), (mkRat (329099) 500000)), ((mkRat (298647) 1000000), (mkRat (672743) 1000000)), ((mkRat (442873) 500000), 1), ((mkRat (442873) 500000), 1), ((mkRat (296027) 500000), (mkRat (447879) 500000)), ((mkRat (14837) 40000), (mkRat (674629) 1000000)), ((mkRat (14837) 40000), (mkRat (333603) 500000)), ((mkRat (615911) 1000000), (mkRat (447879) 500000))]
theorem mmpm_node_rmmpppStage0Cut9_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox8 mmpm_node_rmmpppStage0CutData9 = some mmpm_node_rmmpppStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData10 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpppStage0CutBox10 : Box := [((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (412031) 1000000), (mkRat (431153) 500000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (227489) 1000000), (mkRat (327263) 500000)), ((mkRat (3809) 12500), (mkRat (672743) 1000000)), ((mkRat (442873) 500000), 1), ((mkRat (442873) 500000), 1), ((mkRat (296027) 500000), (mkRat (447879) 500000)), ((mkRat (14837) 40000), (mkRat (674629) 1000000)), ((mkRat (14837) 40000), (mkRat (333603) 500000)), ((mkRat (155127) 250000), (mkRat (447879) 500000))]
theorem mmpm_node_rmmpppStage0Cut10_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox9 mmpm_node_rmmpppStage0CutData10 = some mmpm_node_rmmpppStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData11 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpppStage0CutBox11 : Box := [((mkRat (412031) 1000000), (mkRat (427239) 500000)), ((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (54419) 500000), (mkRat (27763) 125000)), ((mkRat (2157) 20000), (mkRat (27763) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (227489) 1000000), (mkRat (327263) 500000)), ((mkRat (3809) 12500), (mkRat (672743) 1000000)), ((mkRat (442873) 500000), 1), ((mkRat (442873) 500000), 1), ((mkRat (29669) 50000), (mkRat (447879) 500000)), ((mkRat (14837) 40000), (mkRat (674629) 1000000)), ((mkRat (14837) 40000), (mkRat (333603) 500000)), ((mkRat (155127) 250000), (mkRat (447879) 500000))]
theorem mmpm_node_rmmpppStage0Cut11_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox10 mmpm_node_rmmpppStage0CutData11 = some mmpm_node_rmmpppStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData12 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmpppStage0CutBox12 : Box := [((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (227489) 1000000), (mkRat (327263) 500000)), ((mkRat (3809) 12500), (mkRat (672743) 1000000)), ((mkRat (221899) 250000), 1), ((mkRat (442873) 500000), 1), ((mkRat (29669) 50000), (mkRat (447879) 500000)), ((mkRat (14837) 40000), (mkRat (674629) 1000000)), ((mkRat (14837) 40000), (mkRat (333603) 500000)), ((mkRat (155127) 250000), (mkRat (447879) 500000))]
theorem mmpm_node_rmmpppStage0Cut12_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox11 mmpm_node_rmmpppStage0CutData12 = some mmpm_node_rmmpppStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData13 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmpppStage0CutBox13 : Box := [((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (227489) 1000000), (mkRat (327263) 500000)), ((mkRat (3809) 12500), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (593579) 1000000), (mkRat (447821) 500000)), ((mkRat (14837) 40000), (mkRat (168567) 250000)), ((mkRat (14837) 40000), (mkRat (333603) 500000)), ((mkRat (155127) 250000), (mkRat (447879) 500000))]
theorem mmpm_node_rmmpppStage0Cut13_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox12 mmpm_node_rmmpppStage0CutData13 = some mmpm_node_rmmpppStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData14 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmpppStage0CutBox14 : Box := [((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (209361) 500000), (mkRat (427239) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (227489) 1000000), (mkRat (40797) 62500)), ((mkRat (3809) 12500), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (593579) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (155127) 250000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage0Cut14_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox13 mmpm_node_rmmpppStage0CutData14 = some mmpm_node_rmmpppStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData15 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rmmpppStage0CutBox15 : Box := [((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (40797) 62500)), ((mkRat (77361) 250000), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (593579) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage0Cut15_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox14 mmpm_node_rmmpppStage0CutData15 = some mmpm_node_rmmpppStage0CutBox15 := by
  decide +kernel

def mmpm_node_rmmpppStage0CutData16 : List Cut := (mmpm_node_rmmpppStage0.coordinate.updates.drop 75).take 1
def mmpm_node_rmmpppStage0CutBox16 : Box := [((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (40797) 62500)), ((mkRat (77361) 250000), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (594623) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage0Cut16_checked : fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0CutBox15 mmpm_node_rmmpppStage0CutData16 = some mmpm_node_rmmpppStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rmmpppStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0.coordinate.updates = some mmpm_node_rmmpppStage0.coordinate.final := by
  let chunks := mmpm_node_rmmpppStage0CutData1 ++ (mmpm_node_rmmpppStage0CutData2 ++ (mmpm_node_rmmpppStage0CutData3 ++ (mmpm_node_rmmpppStage0CutData4 ++ (mmpm_node_rmmpppStage0CutData5 ++ (mmpm_node_rmmpppStage0CutData6 ++ (mmpm_node_rmmpppStage0CutData7 ++ (mmpm_node_rmmpppStage0CutData8 ++ (mmpm_node_rmmpppStage0CutData9 ++ (mmpm_node_rmmpppStage0CutData10 ++ (mmpm_node_rmmpppStage0CutData11 ++ (mmpm_node_rmmpppStage0CutData12 ++ (mmpm_node_rmmpppStage0CutData13 ++ (mmpm_node_rmmpppStage0CutData14 ++ (mmpm_node_rmmpppStage0CutData15 ++ (mmpm_node_rmmpppStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmpppStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpppStage0CutBox16 = mmpm_node_rmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0Input updates = some mmpm_node_rmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpppStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut14_checked (fastRefineBox_compose mmpm_node_rmmpppStage0Cut15_checked (mmpm_node_rmmpppStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rmmpppStage0Coordinate_checked :
    mmpm_node_rmmpppStage0.coordinate.check .mmpm mmpm_node_rmmpppStage0Input mmpm_node_rmmpppStage0Facts4 mmpm_node_rmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpppStage0Factors_checked mmpm_node_rmmpppStage0Cuts_checked

theorem mmpm_node_rmmpppStage0_checked : mmpm_node_rmmpppStage0.check .mmpm mmpm_node_rmmpppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpppStage0Signs_checked mmpm_node_rmmpppStage0Area_checked (mmpm_node_rmmpppStage0Records_eq ▸ mmpm_node_rmmpppStage0Coordinate_checked)

def mmpm_node_rmmpppStage1Input : Box := [((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (209361) 500000), (mkRat (106651) 125000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (54419) 500000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (40797) 62500)), ((mkRat (77361) 250000), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (594623) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]

def mmpm_node_rmmpppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpppStage1SignData1 : List SignStep := (mmpm_node_rmmpppStage1.signs.drop 0).take 8
def mmpm_node_rmmpppStage1Facts1 : List SFact := mmpm_node_rmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage1Facts0
theorem mmpm_node_rmmpppStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts0 mmpm_node_rmmpppStage1SignData1 = some mmpm_node_rmmpppStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmpppStage1SignData2 : List SignStep := (mmpm_node_rmmpppStage1.signs.drop 8).take 8
def mmpm_node_rmmpppStage1Facts2 : List SFact := mmpm_node_rmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage1Facts1
theorem mmpm_node_rmmpppStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts1 mmpm_node_rmmpppStage1SignData2 = some mmpm_node_rmmpppStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmpppStage1SignData3 : List SignStep := (mmpm_node_rmmpppStage1.signs.drop 16).take 8
def mmpm_node_rmmpppStage1Facts3 : List SFact := mmpm_node_rmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage1Facts2
theorem mmpm_node_rmmpppStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts2 mmpm_node_rmmpppStage1SignData3 = some mmpm_node_rmmpppStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmpppStage1SignData4 : List SignStep := (mmpm_node_rmmpppStage1.signs.drop 24).take 5
def mmpm_node_rmmpppStage1Facts4 : List SFact := mmpm_node_rmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpppStage1Facts3
theorem mmpm_node_rmmpppStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts3 mmpm_node_rmmpppStage1SignData4 = some mmpm_node_rmmpppStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts0 mmpm_node_rmmpppStage1.signs = some mmpm_node_rmmpppStage1Facts4 := by
  let chunks := mmpm_node_rmmpppStage1SignData1 ++ (mmpm_node_rmmpppStage1SignData2 ++ (mmpm_node_rmmpppStage1SignData3 ++ (mmpm_node_rmmpppStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts0 steps = some mmpm_node_rmmpppStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpppStage1Signs1_checked (replaySigns_compose mmpm_node_rmmpppStage1Signs2_checked (replaySigns_compose mmpm_node_rmmpppStage1Signs3_checked (mmpm_node_rmmpppStage1Signs4_checked))))

theorem mmpm_node_rmmpppStage1Seeds0_checked :
    (listSlice mmpm_node_rmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Seeds1_checked :
    (listSlice mmpm_node_rmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Seeds2_checked :
    (listSlice mmpm_node_rmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Seeds3_checked :
    (listSlice mmpm_node_rmmpppStage1.area.seeds (24,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Seeds_checked : mmpm_node_rmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage1Seeds0_checked, mmpm_node_rmmpppStage1Seeds1_checked, mmpm_node_rmmpppStage1Seeds2_checked, mmpm_node_rmmpppStage1Seeds3_checked]

def mmpm_node_rmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (209361) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (237762994359) 250000000000))⟩,
    ⟨37, true, ((mkRat (333177) 500000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247038572439) 250000000000))⟩,
    ⟨37, false, ((mkRat (112924478319) 125000000000))⟩,
    ⟨39, false, ((mkRat (85513195221) 100000000000))⟩,
    ⟨47, false, ((mkRat (112924478319) 125000000000))⟩,
    ⟨48, false, ((mkRat (85513195221) 100000000000))⟩,
    ⟨137, false, ((mkRat (445581) 500000))⟩,
    ⟨347, false, ((mkRat (198542427561) 250000000000))⟩,
    ⟨379, false, ((mkRat (55946704779) 100000000000))⟩,
    ⟨478, false, ((mkRat (55946704779) 100000000000))⟩,
    ⟨49, false, ((mkRat (132849) 250000))⟩,
    ⟨36, true, ((mkRat (20063) 100000))⟩,
    ⟨348, true, ((mkRat (65411) 500000))⟩,
    ⟨349, true, ((mkRat (137109) 1000000))⟩,
    ⟨789, true, ((mkRat (19531) 200000))⟩,
    ⟨46, true, ((mkRat (34301) 200000))⟩,
    ⟨679, true, ((mkRat (104477) 1000000))⟩,
    ⟨47, true, ((mkRat (92707) 125000))⟩,
    ⟨37, true, ((mkRat (92707) 125000))⟩,
    ⟨49, true, ((mkRat (233029) 1000000))⟩,
    ⟨79, true, ((mkRat (290477) 1000000))⟩,
    ⟨467, true, ((mkRat (290477) 1000000))⟩,
    ⟨478, true, ((mkRat (56731) 200000))⟩,
    ⟨689, true, ((mkRat (22101) 200000))⟩,
    ⟨36, true, ((mkRat (47741) 200000))⟩,
    ⟨49, false, ((mkRat (519919) 1000000))⟩,
    ⟨789, true, ((mkRat (5039) 50000))⟩,
    ⟨348, true, ((mkRat (69077) 500000))⟩,
    ⟨349, true, ((mkRat (17291) 125000))⟩,
    ⟨89, true, ((mkRat (59301) 200000))⟩,
    ⟨38, true, ((mkRat (24039) 100000))⟩,
    ⟨348, true, ((mkRat (142317) 1000000))⟩,
    ⟨49, true, ((mkRat (30069) 125000))⟩,
    ⟨349, true, ((mkRat (71733) 500000))⟩,
    ⟨789, true, ((mkRat (20999) 200000))⟩,
    ⟨46, true, ((mkRat (178891) 1000000))⟩,
    ⟨679, true, ((mkRat (26539) 250000))⟩,
    ⟨89, true, ((mkRat (74859) 250000))⟩,
    ⟨79, true, ((mkRat (73039) 250000))⟩,
    ⟨379, false, ((mkRat (69713) 125000))⟩,
    ⟨467, true, ((mkRat (73039) 250000))⟩,
    ⟨478, true, ((mkRat (58199) 200000))⟩,
    ⟨36, true, ((mkRat (244769) 1000000))⟩,
    ⟨49, false, ((mkRat (3239) 6250))⟩,
    ⟨379, true, ((mkRat (300787) 1000000))⟩,
    ⟨38, true, ((mkRat (244277) 1000000))⟩,
    ⟨49, true, ((mkRat (4907) 20000))⟩,
    ⟨348, true, ((mkRat (72207) 500000))⟩,
    ⟨349, true, ((mkRat (72433) 500000))⟩,
    ⟨789, true, ((mkRat (106163) 1000000))⟩,
    ⟨46, true, ((mkRat (180701) 1000000))⟩,
    ⟨679, true, ((mkRat (21289) 200000))⟩,
    ⟨89, true, ((mkRat (60167) 200000))⟩,
    ⟨79, true, ((mkRat (58489) 200000))⟩,
    ⟨379, false, ((mkRat (34769) 62500))⟩,
    ⟨467, true, ((mkRat (58489) 200000))⟩,
    ⟨478, true, ((mkRat (292163) 1000000))⟩,
    ⟨36, true, ((mkRat (49251) 200000))⟩,
    ⟨49, false, ((mkRat (517951) 1000000))⟩,
    ⟨379, true, ((mkRat (301009) 1000000))⟩,
    ⟨38, true, ((mkRat (61559) 250000))⟩,
    ⟨49, true, ((mkRat (123329) 500000))⟩,
    ⟨348, true, ((mkRat (72573) 500000))⟩,
    ⟨349, true, ((mkRat (72649) 500000))⟩,
    ⟨789, true, ((mkRat (4261) 40000))⟩,
    ⟨46, true, ((mkRat (181477) 1000000))⟩,
    ⟨679, true, ((mkRat (106513) 1000000))⟩,
    ⟨89, true, ((mkRat (301269) 1000000))⟩,
    ⟨79, true, ((mkRat (292513) 1000000))⟩,
    ⟨379, false, ((mkRat (17371) 31250))⟩,
    ⟨467, true, ((mkRat (292513) 1000000))⟩,
    ⟨478, true, ((mkRat (11701) 40000))⟩,
    ⟨36, true, ((mkRat (61723) 250000))⟩,
    ⟨49, false, ((mkRat (517883) 1000000))⟩,
    ⟨379, true, ((mkRat (301061) 1000000))⟩,
    ⟨38, true, ((mkRat (246919) 1000000))⟩,
    ⟨49, true, ((mkRat (247061) 1000000))⟩,
    ⟨348, true, ((mkRat (72693) 500000))⟩,
    ⟨349, true, ((mkRat (36359) 250000))⟩,
    ⟨789, true, ((mkRat (106629) 1000000))⟩,
    ⟨46, true, ((mkRat (181747) 1000000))⟩,
    ⟨679, true, ((mkRat (106533) 1000000))⟩,
    ⟨89, true, ((mkRat (301393) 1000000))⟩,
    ⟨79, true, ((mkRat (292533) 1000000))⟩,
    ⟨379, false, ((mkRat (277867) 500000))⟩,
    ⟨467, true, ((mkRat (292533) 1000000))⟩,
    ⟨478, true, ((mkRat (292629) 1000000))⟩,
    ⟨36, true, ((mkRat (247113) 1000000))⟩,
    ⟨49, false, ((mkRat (517863) 1000000))⟩,
    ⟨379, true, ((mkRat (301077) 1000000))⟩,
    ⟨38, true, ((mkRat (247143) 1000000))⟩,
    ⟨49, true, ((mkRat (24719) 100000))⟩,
    ⟨348, true, ((mkRat (18183) 125000))⟩,
    ⟨349, true, ((mkRat (3637) 25000))⟩,
    ⟨789, true, ((mkRat (106659) 1000000))⟩,
    ⟨46, true, ((mkRat (181837) 1000000))⟩,
    ⟨679, true, ((mkRat (106539) 1000000))⟩,
    ⟨89, true, ((mkRat (301429) 1000000))⟩,
    ⟨79, true, ((mkRat (292539) 1000000))⟩,
    ⟨379, false, ((mkRat (55569) 100000))⟩,
    ⟨467, true, ((mkRat (292539) 1000000))⟩,
    ⟨478, true, ((mkRat (292659) 1000000))⟩,
    ⟨36, true, ((mkRat (247187) 1000000))⟩,
    ⟨49, false, ((mkRat (517857) 1000000))⟩,
    ⟨379, true, ((mkRat (301081) 1000000))⟩,
    ⟨38, true, ((mkRat (15451) 62500))⟩,
    ⟨49, true, ((mkRat (247231) 1000000))⟩,
    ⟨348, true, ((mkRat (145489) 1000000))⟩,
    ⟨349, true, ((mkRat (72747) 500000))⟩,
    ⟨789, true, ((mkRat (26667) 250000))⟩,
    ⟨46, true, ((mkRat (90933) 500000))⟩,
    ⟨679, true, ((mkRat (106541) 1000000))⟩,
    ⟨89, true, ((mkRat (942) 3125))⟩,
    ⟨79, true, ((mkRat (292541) 1000000))⟩,
    ⟨467, true, ((mkRat (292541) 1000000))⟩,
    ⟨478, true, ((mkRat (73167) 250000))⟩,
    ⟨367, true, ((mkRat (311609) 1000000))⟩,
    ⟨49, false, ((mkRat (103571) 200000))⟩,
    ⟨349, false, ((mkRat (178669) 500000))⟩,
    ⟨379, true, ((mkRat (301083) 1000000))⟩,
    ⟨38, true, ((mkRat (6181) 25000))⟩,
    ⟨49, true, ((mkRat (61811) 250000))⟩,
    ⟨348, true, ((mkRat (145497) 1000000))⟩,
    ⟨349, true, ((mkRat (145499) 1000000))⟩,
    ⟨789, true, ((mkRat (106671) 1000000))⟩,
    ⟨478, true, ((mkRat (292671) 1000000))⟩,
    ⟨38, true, ((mkRat (247247) 1000000))⟩,
    ⟨348, false, ((mkRat (408499) 1000000))⟩,
    ⟨49, true, ((mkRat (247249) 1000000))⟩,
    ⟨348, true, ((mkRat (291) 2000))⟩,
    ⟨349, true, ((mkRat (145501) 1000000))⟩,
    ⟨38, true, ((mkRat (989) 4000))⟩,
    ⟨49, true, ((mkRat (247251) 1000000))⟩,
    ⟨348, true, ((mkRat (145501) 1000000))⟩,
    ⟨38, true, ((mkRat (247251) 1000000))⟩]
theorem mmpm_node_rmmpppStage1Records_eq : mmpm_node_rmmpppStage1Records = mmpm_node_rmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpppStage1Area0_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area1_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area2_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area3_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area4_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area5_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area6_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area7_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area8_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area9_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area10_checked :
    mmpm_node_rmmpppStage1.area.checkSlice .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records (120,5) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Area_checked :
    mmpm_node_rmmpppStage1.area.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 5)] mmpm_node_rmmpppStage1Records_eq (by decide +kernel) mmpm_node_rmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage1Area0_checked, mmpm_node_rmmpppStage1Area1_checked, mmpm_node_rmmpppStage1Area2_checked, mmpm_node_rmmpppStage1Area3_checked, mmpm_node_rmmpppStage1Area4_checked, mmpm_node_rmmpppStage1Area5_checked, mmpm_node_rmmpppStage1Area6_checked, mmpm_node_rmmpppStage1Area7_checked, mmpm_node_rmmpppStage1Area8_checked, mmpm_node_rmmpppStage1Area9_checked, mmpm_node_rmmpppStage1Area10_checked]

theorem mmpm_node_rmmpppStage1Factors0_checked :
    (listSlice mmpm_node_rmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Factors1_checked :
    (listSlice mmpm_node_rmmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Factors2_checked :
    (listSlice mmpm_node_rmmpppStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Factors_checked : mmpm_node_rmmpppStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpppStage1Factors0_checked, mmpm_node_rmmpppStage1Factors1_checked, mmpm_node_rmmpppStage1Factors2_checked]

def mmpm_node_rmmpppStage1CutData1 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpppStage1CutBox1 : Box := [((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (109) 1000), (mkRat (110621) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (40797) 62500)), ((mkRat (77361) 250000), (mkRat (33619) 50000)), ((mkRat (221899) 250000), 1), ((mkRat (221899) 250000), 1), ((mkRat (594623) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage1Cut1_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1CutData1 = some mmpm_node_rmmpppStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData2 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpppStage1CutBox2 : Box := [((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (650271) 1000000)), ((mkRat (77361) 250000), (mkRat (83959) 125000)), ((mkRat (8879) 10000), 1), ((mkRat (8879) 10000), 1), ((mkRat (594623) 1000000), (mkRat (447821) 500000)), ((mkRat (74441) 200000), (mkRat (168567) 250000)), ((mkRat (74441) 200000), (mkRat (666837) 1000000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage1Cut2_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox1 mmpm_node_rmmpppStage1CutData2 = some mmpm_node_rmmpppStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData3 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpppStage1CutBox3 : Box := [((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (230469) 1000000), (mkRat (650271) 1000000)), ((mkRat (77361) 250000), (mkRat (83959) 125000)), ((mkRat (8879) 10000), 1), ((mkRat (8879) 10000), 1), ((mkRat (300387) 500000), (mkRat (895623) 1000000)), ((mkRat (376677) 1000000), (mkRat (335763) 500000)), ((mkRat (74441) 200000), (mkRat (132417) 200000)), ((mkRat (62233) 100000), (mkRat (447821) 500000))]
theorem mmpm_node_rmmpppStage1Cut3_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox2 mmpm_node_rmmpppStage1CutData3 = some mmpm_node_rmmpppStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData4 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpppStage1CutBox4 : Box := [((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (210177) 500000), (mkRat (106651) 125000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116991) 500000), (mkRat (650271) 1000000)), ((mkRat (310889) 1000000), (mkRat (83959) 125000)), ((mkRat (8879) 10000), 1), ((mkRat (8879) 10000), 1), ((mkRat (300387) 500000), (mkRat (895623) 1000000)), ((mkRat (376677) 1000000), (mkRat (335763) 500000)), ((mkRat (376677) 1000000), (mkRat (132417) 200000)), ((mkRat (39187) 62500), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut4_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox3 mmpm_node_rmmpppStage1CutData4 = some mmpm_node_rmmpppStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData5 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpppStage1CutBox5 : Box := [((mkRat (210177) 500000), (mkRat (852999) 1000000)), ((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (109) 1000), (mkRat (2211) 10000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116991) 500000), (mkRat (650271) 1000000)), ((mkRat (310889) 1000000), (mkRat (83959) 125000)), ((mkRat (8879) 10000), 1), ((mkRat (8879) 10000), 1), ((mkRat (608751) 1000000), (mkRat (895623) 1000000)), ((mkRat (376677) 1000000), (mkRat (335763) 500000)), ((mkRat (376677) 1000000), (mkRat (132417) 200000)), ((mkRat (317247) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut5_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox4 mmpm_node_rmmpppStage1CutData5 = some mmpm_node_rmmpppStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData6 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpppStage1CutBox6 : Box := [((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116991) 500000), (mkRat (650271) 1000000)), ((mkRat (310889) 1000000), (mkRat (83959) 125000)), ((mkRat (8879) 10000), 1), ((mkRat (8879) 10000), 1), ((mkRat (608751) 1000000), (mkRat (895623) 1000000)), ((mkRat (376677) 1000000), (mkRat (335763) 500000)), ((mkRat (376677) 1000000), (mkRat (132417) 200000)), ((mkRat (317247) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut6_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox5 mmpm_node_rmmpppStage1CutData6 = some mmpm_node_rmmpppStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData7 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpppStage1CutBox7 : Box := [((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116991) 500000), (mkRat (32513) 50000)), ((mkRat (310889) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (608751) 1000000), (mkRat (895623) 1000000)), ((mkRat (376677) 1000000), (mkRat (167879) 250000)), ((mkRat (376677) 1000000), (mkRat (132417) 200000)), ((mkRat (317247) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut7_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox6 mmpm_node_rmmpppStage1CutData7 = some mmpm_node_rmmpppStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData8 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpppStage1CutBox8 : Box := [((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (26289) 62500), (mkRat (852999) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (234601) 1000000), (mkRat (32513) 50000)), ((mkRat (77751) 250000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (608751) 1000000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317247) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut8_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox7 mmpm_node_rmmpppStage1CutData8 = some mmpm_node_rmmpppStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData9 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpppStage1CutBox9 : Box := [((mkRat (26289) 62500), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (234601) 1000000), (mkRat (32513) 50000)), ((mkRat (77751) 250000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut9_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox8 mmpm_node_rmmpppStage1CutData9 = some mmpm_node_rmmpppStage1CutBox9 := by
  decide +kernel

def mmpm_node_rmmpppStage1CutData10 : List Cut := (mmpm_node_rmmpppStage1.coordinate.updates.drop 45).take 3
def mmpm_node_rmmpppStage1CutBox10 : Box := [((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (420667) 1000000), (mkRat (170593) 200000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (109027) 1000000), (mkRat (221077) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (4693) 20000), (mkRat (32513) 50000)), ((mkRat (311019) 1000000), (mkRat (335831) 500000)), ((mkRat (17759) 20000), 1), ((mkRat (17759) 20000), 1), ((mkRat (121757) 200000), (mkRat (895623) 1000000)), ((mkRat (376709) 1000000), (mkRat (167879) 250000)), ((mkRat (376709) 1000000), (mkRat (331037) 500000)), ((mkRat (317253) 500000), (mkRat (895623) 1000000))]
theorem mmpm_node_rmmpppStage1Cut10_checked : fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1CutBox9 mmpm_node_rmmpppStage1CutData10 = some mmpm_node_rmmpppStage1CutBox10 := by
  decide +kernel

theorem mmpm_node_rmmpppStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1.coordinate.updates = some mmpm_node_rmmpppStage1.coordinate.final := by
  let chunks := mmpm_node_rmmpppStage1CutData1 ++ (mmpm_node_rmmpppStage1CutData2 ++ (mmpm_node_rmmpppStage1CutData3 ++ (mmpm_node_rmmpppStage1CutData4 ++ (mmpm_node_rmmpppStage1CutData5 ++ (mmpm_node_rmmpppStage1CutData6 ++ (mmpm_node_rmmpppStage1CutData7 ++ (mmpm_node_rmmpppStage1CutData8 ++ (mmpm_node_rmmpppStage1CutData9 ++ (mmpm_node_rmmpppStage1CutData10)))))))))
  have hUpdates : chunks = mmpm_node_rmmpppStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpppStage1CutBox10 = mmpm_node_rmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1Input updates = some mmpm_node_rmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpppStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut8_checked (fastRefineBox_compose mmpm_node_rmmpppStage1Cut9_checked (mmpm_node_rmmpppStage1Cut10_checked)))))))))))

theorem mmpm_node_rmmpppStage1Coordinate_checked :
    mmpm_node_rmmpppStage1.coordinate.check .mmpm mmpm_node_rmmpppStage1Input mmpm_node_rmmpppStage1Facts4 mmpm_node_rmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpppStage1Factors_checked mmpm_node_rmmpppStage1Cuts_checked

theorem mmpm_node_rmmpppStage1_checked : mmpm_node_rmmpppStage1.check .mmpm mmpm_node_rmmpppStage1Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpppStage1Signs_checked mmpm_node_rmmpppStage1Area_checked (mmpm_node_rmmpppStage1Records_eq ▸ mmpm_node_rmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
