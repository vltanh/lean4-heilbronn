module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmpmpStage0 : Stage :=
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
    .support ⟨(0, 1, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 7, 4, 1), [6, 9], 8, ((0, 7, 8), false), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.floor (0, 3, 9) true, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (34946707593) 62500000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (57994315693) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [35, 28, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [7, 12, 8, 10, 37], ⟨areaIndex (0, 3, 6), true, ((mkRat (170739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [24, 27, 25, 26, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 1, 20, 6, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (361087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [24, 29, 44, 28, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (33341) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 15, 29, 14, 42], ⟨areaIndex (7, 8, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 43, 46, 10, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (161989) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [16, 10, 18, 5, 17, 7, 31], ⟨areaIndex (2, 3, 6), true, ((mkRat (26011) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 19, 7, 18, 9, 31], ⟨areaIndex (3, 4, 6), true, ((mkRat (43143) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 2, 9, 18, 7, 19, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (9557) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 46, 14, 50, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (15799) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [45, 32, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [20, 35, 30], ⟨areaIndex (0, 1, 7), false, ((mkRat (420539) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [51, 2, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (18857) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 6, 33], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 6, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [46, 6, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (221781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (39049) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [49, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (63211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [26, 27, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.relation (.contact 0), [53], ⟨areaIndex (0, 2, 4), false, ((mkRat (104667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 18, 43, 2, 6, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (89469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 18, 43, 2, 56, 20, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (375273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [53, 18, 43, 2, 59, 22, 61], ⟨areaIndex (6, 7, 9), true, ((mkRat (69191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 64, 48, 43, 15, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (31657) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 65, 10, 48, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (56663) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 59, 58, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (252987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [35, 28, 59, 58, 5, 23], ⟨areaIndex (2, 7, 9), true, ((mkRat (45617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 59, 58, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (15623) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [35, 28, 59, 58, 13, 62], ⟨areaIndex (7, 8, 9), true, ((mkRat (4249) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [37, 66, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (122827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [38, 49, 18, 17, 20, 23, 24], ⟨areaIndex (4, 6, 7), true, ((mkRat (76153) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [38, 49, 18, 17, 22, 70, 71], ⟨areaIndex (6, 7, 9), true, ((mkRat (144903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 71, 46, 0, 1, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (88137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 71, 46, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (285841) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [40, 72, 27, 26, 24, 46], ⟨areaIndex (3, 4, 8), true, ((mkRat (134279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [41, 72, 29, 28, 24, 78], ⟨areaIndex (3, 4, 9), true, ((mkRat (134427) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [18, 68, 2], ⟨areaIndex (0, 1, 3), true, ((mkRat (103163) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 12, 75], ⟨areaIndex (0, 7, 9), true, ((mkRat (330903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 67], ⟨areaIndex (0, 8, 9), true, ((mkRat (78157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 56, 4, 57, 32], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [78, 57, 26, 6, 39], ⟨areaIndex (0, 3, 8), true, ((mkRat (230751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [79, 84, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [79, 56, 28, 6, 39], ⟨areaIndex (0, 4, 9), true, ((mkRat (46177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [85, 86, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (34949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [24, 10, 74, 57, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (376147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 82, 29, 81, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (118283) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 68, 87, 10, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (172107) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [60, 10, 18, 83, 17, 57, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (156701) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 73, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (227457) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 2, 56, 18, 57, 73, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (11229) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 87, 81, 92, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (154397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [93, 2, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (20529) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 94], ⟨areaIndex (0, 7, 9), true, ((mkRat (340397) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [91, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (342701) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 89], ⟨areaIndex (4, 7, 8), true, ((mkRat (304283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 92, 90, 68, 82, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (5739) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 90, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (46953) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 96, 86, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (477969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 96, 86, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (66757) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [77, 94, 12, 10, 95, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (23867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [77, 94, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (61629) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 98, 26, 85, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (234701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 102, 87, 80, 1, 95], ⟨areaIndex (0, 1, 9), true, ((mkRat (46201) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 102, 87, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (47149) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 102, 87, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (282211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [93, 103, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (51631) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 99], ⟨areaIndex (0, 8, 9), true, ((mkRat (13179) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [109, 12, 106, 10, 108], ⟨areaIndex (0, 1, 6), true, ((mkRat (24627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [87, 105, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (70363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [112, 107, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 110, 29, 96, 101], ⟨areaIndex (7, 8, 9), true, ((mkRat (130339) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 100, 113, 10, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (43411) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [97, 10, 18, 83, 17, 57, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (159647) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 104, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (227831) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 111, 56, 18, 57, 104, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (228761) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 113, 96, 117, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (31367) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 100, 111], ⟨areaIndex (0, 1, 3), true, ((mkRat (426273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [118, 111, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (420269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 119], ⟨areaIndex (0, 7, 9), true, ((mkRat (68567) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [116, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (345647) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 114], ⟨areaIndex (4, 7, 8), true, ((mkRat (316339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 117, 115, 100, 110, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (36859) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 115, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (117999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 122, 107, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (475531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 122, 107, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (167821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [108, 119, 12, 10, 121, 106], ⟨areaIndex (0, 1, 6), true, ((mkRat (49849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [108, 119, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (123647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 124, 26, 112, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (236587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 128, 113, 120, 1, 121], ⟨areaIndex (0, 1, 9), true, ((mkRat (188599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 128, 113, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (236971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 128, 113, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (140723) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [118, 129, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (421459) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 125], ⟨areaIndex (0, 8, 9), true, ((mkRat (83359) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [135, 12, 132, 10, 134], ⟨areaIndex (0, 1, 6), true, ((mkRat (12599) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [113, 131, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (28281) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [138, 133, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 136, 29, 122, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 126, 139, 10, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (173907) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [123, 10, 18, 83, 17, 57, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (159973) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 130, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (228169) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 137, 56, 18, 57, 130, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (4613) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 139, 122, 143, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (3151) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 126, 137], ⟨areaIndex (0, 1, 3), true, ((mkRat (42979) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [144, 137, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (212221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 145], ⟨areaIndex (0, 7, 9), true, ((mkRat (6871) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [142, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (345973) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 139, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (143219) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 140], ⟨areaIndex (4, 7, 8), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 143, 141, 126, 136, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (14843) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 141, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (236209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 148, 133, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (7419) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 148, 133, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (168093) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [134, 145, 12, 10, 147, 132], ⟨areaIndex (0, 1, 6), true, ((mkRat (20257) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [134, 145, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (12373) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 151, 26, 138, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (237201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 155, 139, 146, 1, 147], ⟨areaIndex (0, 1, 9), true, ((mkRat (189893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 155, 139, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (118661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 155, 139, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (112491) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [144, 156, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (84987) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 152], ⟨areaIndex (0, 8, 9), true, ((mkRat (33443) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [162, 12, 159, 10, 161], ⟨areaIndex (0, 1, 6), true, ((mkRat (101659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [139, 158, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [165, 160, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 163, 29, 148, 154], ⟨areaIndex (7, 8, 9), true, ((mkRat (16599) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 153, 166, 10, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (43501) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [149, 10, 18, 83, 17, 57, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (160009) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 157, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (228241) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 164, 56, 18, 57, 157, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (231319) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 166, 148, 170, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (157751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 153, 164], ⟨areaIndex (0, 1, 3), true, ((mkRat (107717) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [171, 164, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (212989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 172], ⟨areaIndex (0, 7, 9), true, ((mkRat (343751) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [169, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (346009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 166, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (14319) 25000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 167], ⟨areaIndex (4, 7, 8), true, ((mkRat (39849) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 170, 168, 153, 163, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (148677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 168, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (118143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 175, 160, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (94923) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 175, 160, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (336339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [161, 172, 12, 10, 174, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (12729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [161, 172, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (61877) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 178, 26, 165, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (23739) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 182, 166, 173, 1, 174], ⟨areaIndex (0, 1, 9), true, ((mkRat (95167) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 182, 166, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (237427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 182, 166, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (22493) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [171, 183, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (426151) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 179], ⟨areaIndex (0, 8, 9), true, ((mkRat (334677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [189, 12, 186, 10, 188], ⟨areaIndex (0, 1, 6), true, ((mkRat (101957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [166, 185, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (35419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [192, 187, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (17711) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 190, 29, 175, 181], ⟨areaIndex (7, 8, 9), true, ((mkRat (16617) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 180, 193, 10, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (87029) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [176, 10, 18, 83, 17, 57, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (160013) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 184, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (114131) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 191, 56, 18, 57, 184, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (115773) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 193, 175, 197, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (9863) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 180, 191], ⟨areaIndex (0, 1, 3), true, ((mkRat (431243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [198, 191, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (426503) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 199], ⟨areaIndex (0, 7, 9), true, ((mkRat (5372) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [196, 17, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (346013) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 193, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (286363) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 194], ⟨areaIndex (4, 7, 8), true, ((mkRat (39867) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 197, 195, 180, 190, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (148739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 195, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (23633) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 202, 187, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (237279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 202, 187, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (336383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [188, 199, 12, 10, 201, 186], ⟨areaIndex (0, 1, 6), true, ((mkRat (20403) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [188, 199, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (123761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 205, 26, 192, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (237447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 209, 193, 200, 1, 201], ⟨areaIndex (0, 1, 9), true, ((mkRat (47621) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 209, 193, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (237457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 209, 193, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (281143) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [198, 210, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (426561) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 206], ⟨areaIndex (0, 8, 9), true, ((mkRat (334739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [216, 12, 213, 10, 215], ⟨areaIndex (0, 1, 6), true, ((mkRat (12757) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [193, 212, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (28339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [219, 214, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 217, 29, 202, 208], ⟨areaIndex (7, 8, 9), true, ((mkRat (8311) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 207, 220, 10, 204], ⟨areaIndex (0, 4, 6), true, ((mkRat (174077) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 211, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (57067) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 218, 56, 18, 57, 211, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (11581) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 220, 202, 223, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (2466) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 207, 218], ⟨areaIndex (0, 1, 3), true, ((mkRat (215693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [224, 218, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (106669) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 225], ⟨areaIndex (0, 7, 9), true, ((mkRat (21489) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 220, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (114543) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 221], ⟨areaIndex (4, 7, 8), true, ((mkRat (4984) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 223, 222, 207, 217, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (74377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 222, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (47269) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 228, 214, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (237271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 228, 214, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (67279) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [215, 225, 12, 10, 227, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (4083) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [215, 225, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (123763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 230, 26, 219, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (29683) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 234, 220, 226, 1, 227], ⟨areaIndex (0, 1, 9), true, ((mkRat (38107) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 234, 220, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (237467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 234, 220, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (281137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [224, 235, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (85339) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 231], ⟨areaIndex (0, 8, 9), true, ((mkRat (167377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [241, 12, 238, 10, 240], ⟨areaIndex (0, 1, 6), true, ((mkRat (102089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [220, 237, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [244, 239, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 242, 29, 228, 233], ⟨areaIndex (7, 8, 9), true, ((mkRat (66493) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 232, 245, 10, 229], ⟨areaIndex (0, 4, 6), true, ((mkRat (174083) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 236, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (22827) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 243, 56, 18, 57, 236, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (46329) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 245, 228, 248, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (39457) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 232, 243], ⟨areaIndex (0, 1, 3), true, ((mkRat (215717) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [249, 243, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (213367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 250], ⟨areaIndex (0, 7, 9), true, ((mkRat (85957) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 245, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (71589) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 246], ⟨areaIndex (4, 7, 8), true, ((mkRat (159493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 248, 247, 232, 242, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (74379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 247, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (4727) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 253, 239, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (237269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 253, 239, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (168199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [240, 250, 12, 10, 252, 238], ⟨areaIndex (0, 1, 6), true, ((mkRat (6381) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [240, 250, 12, 10, 1, 20, 21], ⟨areaIndex (1, 4, 6), true, ((mkRat (30941) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 255, 26, 244, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (237469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 259, 245, 251, 1, 252], ⟨areaIndex (0, 1, 9), true, ((mkRat (23819) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [39, 28, 259, 245, 6, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 259, 245, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (56227) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [249, 260, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (426741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 256], ⟨areaIndex (0, 8, 9), true, ((mkRat (167379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [266, 12, 263, 10, 265], ⟨areaIndex (0, 1, 6), true, ((mkRat (1021) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [245, 262, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (70851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [269, 264, 29, 6, 36], ⟨areaIndex (3, 4, 9), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 267, 29, 253, 258], ⟨areaIndex (7, 8, 9), true, ((mkRat (132989) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 257, 270, 10, 254], ⟨areaIndex (0, 4, 6), true, ((mkRat (34817) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [45, 10, 261, 57, 18, 56, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (228271) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 268, 56, 18, 57, 261, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (231653) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 270, 253, 273, 12, 24, 32], ⟨areaIndex (6, 7, 9), true, ((mkRat (15783) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 257, 268], ⟨areaIndex (0, 1, 3), true, ((mkRat (8629) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [274, 268, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (426753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 275], ⟨areaIndex (0, 7, 9), true, ((mkRat (34383) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 270, 28], ⟨areaIndex (3, 7, 9), false, ((mkRat (572711) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 271], ⟨areaIndex (4, 7, 8), true, ((mkRat (318989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [32, 273, 272, 257, 267, 27, 29], ⟨areaIndex (6, 8, 9), true, ((mkRat (3719) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 272, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (236351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [35, 28, 278, 264, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (59317) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [35, 28, 278, 264, 57, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (336399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [265, 275, 12, 10, 277, 263], ⟨areaIndex (0, 1, 6), true, ((mkRat (51051) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [39, 280, 26, 269, 6, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (23747) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [39, 28, 284, 270, 276, 1, 277], ⟨areaIndex (0, 1, 9), true, ((mkRat (190557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [39, 28, 284, 270, 57, 35], ⟨areaIndex (0, 7, 9), false, ((mkRat (562269) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [274, 285, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (85351) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 281], ⟨areaIndex (0, 8, 9), true, ((mkRat (8369) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 7, 9⟩), [289, 12, 287, 10, 288], ⟨areaIndex (0, 1, 6), true, ((mkRat (12763) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [3, 272, 4, 282, 32], ⟨areaIndex (0, 2, 6), true, ((mkRat (56957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [270, 286, 27, 6, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (141703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 290, 29, 278, 283], ⟨areaIndex (7, 8, 9), true, ((mkRat (13299) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [24, 12, 28, 282, 270, 10, 279], ⟨areaIndex (0, 4, 6), true, ((mkRat (87043) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [24, 291, 56, 18, 57, 261, 32], ⟨areaIndex (1, 6, 7), true, ((mkRat (28957) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 282, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (86291) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [296, 291, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (10669) 25000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 294], ⟨areaIndex (4, 7, 8), true, ((mkRat (31899) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 74, 10, 295, 6, 57], ⟨areaIndex (0, 3, 6), true, ((mkRat (3693) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 1, true⟩, [288, 275, 12, 10, 298, 287], ⟨areaIndex (0, 1, 6), true, ((mkRat (20421) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 63 (0, 2, 4) true, [((mkRat (104667) 125000), []), (-1, [1])]⟩,
    ⟨.endpoint 297 (0, 1, 3) false, [((mkRat (-86291) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 53 (0, 1, 3) false, [((mkRat (104667) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 203 (1, 2, 3) true, [((mkRat (-346013) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 45 (1, 3, 4) true, [((mkRat (638913) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 20 (1, 4, 7) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 273 (3, 4, 6) true, [((mkRat (771729) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 292 (0, 2, 6) true, [((mkRat (-56957) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 88 (3, 6, 7) false, [((mkRat (-376147) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 74 (4, 6, 7) true, [((mkRat (-76153) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 301 (0, 1, 6) false, [((mkRat (-20421) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 299 (4, 7, 8) false, [((mkRat (-31899) 100000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 293 (3, 4, 8) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 284 (3, 7, 9) true, [((mkRat (-336399) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 270 (3, 4, 9) false, [((mkRat (-1141703) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 22 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 300 (0, 3, 6) true, [((mkRat (-3693) 15625), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 295 (0, 4, 6) false, [((mkRat (-87043) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 278 (0, 7, 9) true, [((mkRat (-34383) 100000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, false, ((mkRat (104667) 125000))⟩,
    ⟨1, 0, true, ((mkRat (86291) 200000))⟩,
    ⟨2, 0, false, ((mkRat (104667) 125000))⟩,
    ⟨3, 3, true, ((mkRat (55533) 500000))⟩,
    ⟨4, 1, false, ((mkRat (805869) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (21929) 100000))⟩,
    ⟨5, 8, true, ((mkRat (883411) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (220537) 250000))⟩,
    ⟨6, 0, false, ((mkRat (797339) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (350433) 500000))⟩,
    ⟨8, 6, false, ((mkRat (839461) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (212223) 250000))⟩,
    ⟨9, 7, true, ((mkRat (28271) 200000))⟩,
    ⟨10, 6, false, ((mkRat (581391) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (114533) 200000))⟩,
    ⟨12, 6, true, ((mkRat (36421) 250000))⟩,
    ⟨13, 11, false, ((mkRat (128231) 200000))⟩,
    ⟨14, 10, true, ((mkRat (124753) 200000))⟩,
    ⟨14, 11, true, ((mkRat (18273) 50000))⟩,
    ⟨15, 12, false, ((mkRat (312813) 500000))⟩,
    ⟨16, 13, false, ((mkRat (895381) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (372263) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (319637) 500000))⟩,
    ⟨18, 6, false, ((mkRat (543747) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (110757) 500000))⟩,
    ⟨19, 6, true, ((mkRat (97981) 500000))⟩,
    ⟨20, 7, false, ((mkRat (64187) 125000))⟩,
    ⟨21, 13, true, ((mkRat (692231) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (256229) 1000000))⟩,
    ⟨23, 6, true, ((mkRat (12659) 62500))⟩,
    ⟨24, 12, false, ((mkRat (625237) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (350433) 500000))⟩,
    ⟨26, 1, true, ((mkRat (84819) 200000))⟩,
    ⟨26, 2, true, ((mkRat (33173) 250000))⟩,
    ⟨3, 3, true, ((mkRat (33173) 250000))⟩,
    ⟨4, 0, true, ((mkRat (439331) 1000000))⟩,
    ⟨5, 2, false, ((mkRat (199823) 1000000))⟩,
    ⟨5, 3, false, ((mkRat (199823) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (932869) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (932869) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (344293) 500000))⟩,
    ⟨27, 10, false, ((mkRat (223193) 250000))⟩,
    ⟨13, 11, false, ((mkRat (632207) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (663867) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (201651) 500000))⟩,
    ⟨15, 12, false, ((mkRat (122427) 200000))⟩,
    ⟨16, 13, false, ((mkRat (223193) 250000))⟩,
    ⟨17, 12, true, ((mkRat (201651) 500000))⟩,
    ⟨18, 6, false, ((mkRat (112689) 250000))⟩,
    ⟨18, 7, true, ((mkRat (281947) 1000000))⟩,
    ⟨19, 6, true, ((mkRat (231537) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (24121) 50000))⟩,
    ⟨21, 13, true, ((mkRat (5851) 8000))⟩,
    ⟨24, 12, false, ((mkRat (117689) 200000))⟩,
    ⟨25, 1, false, ((mkRat (344293) 500000))⟩,
    ⟨26, 1, true, ((mkRat (465411) 1000000))⟩,
    ⟨26, 2, true, ((mkRat (135059) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (465411) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (135059) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (94657) 200000))⟩,
    ⟨5, 2, false, ((mkRat (98817) 500000))⟩,
    ⟨5, 3, false, ((mkRat (98817) 500000))⟩,
    ⟨5, 8, true, ((mkRat (37497) 40000))⟩,
    ⟨5, 9, true, ((mkRat (37497) 40000))⟩,
    ⟨7, 0, false, ((mkRat (343603) 500000))⟩,
    ⟨27, 10, false, ((mkRat (892479) 1000000))⟩,
    ⟨13, 11, false, ((mkRat (631201) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (667687) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (406409) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (892479) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (406409) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (83083) 200000))⟩,
    ⟨18, 7, true, ((mkRat (9689) 31250))⟩,
    ⟨19, 6, true, ((mkRat (24539) 100000))⟩,
    ⟨20, 7, false, ((mkRat (47407) 100000))⟩,
    ⟨21, 13, true, ((mkRat (150983) 200000))⟩,
    ⟨24, 12, false, ((mkRat (585273) 1000000))⟩,
    ⟨25, 1, false, ((mkRat (343603) 500000))⟩],
    [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]⟩⟩

def mmpm_node_rmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-22794787189) 100000000000)),
    .box (0, 3, 8) true ((mkRat (-115012402657) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-319622577959) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-7584882481) 50000000000)),
    .box (0, 4, 8) false ((mkRat (-271470110783) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-115012402657) 500000000000)),
    .box (0, 7, 8) false ((mkRat (211780561) 40000000000)),
    .box (0, 7, 9) true ((mkRat (-979225551) 8000000000)),
    .box (0, 8, 9) true ((mkRat (-33655507183) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-13293656467) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-310799216653) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-11520964991) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-66668866737) 250000000000)),
    .box (1, 6, 7) true ((mkRat (-565551573) 5000000000)),
    .box (1, 6, 8) true ((mkRat (5696377911) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-13729949279) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-7599212209) 50000000000)),
    .box (1, 8, 9) true ((mkRat (-8496169391) 125000000000)),
    .box (2, 4, 8) false ((mkRat (-44861866737) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-4439412319) 50000000000)),
    .box (2, 6, 7) false ((mkRat (-48303624243) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-20758523403) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-48858261) 5000000000)),
    .box (2, 7, 9) true ((mkRat (-23646844881) 100000000000)),
    .box (2, 8, 9) true ((mkRat (-6001547749) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-30183456907) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-161124641259) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-28427061411) 250000000000)),
    .box (4, 6, 9) true ((mkRat (-11285235873) 200000000000)),
    .box (6, 7, 8) false ((mkRat (29471575961) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (-3119980677) 200000000000)),
    .box (6, 8, 9) true ((mkRat (-22079686221) 500000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (465411) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (17451516267) 40000000000))),
    (.floor (0, 3, 4) true, ((mkRat (240235200511) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (739791) 1000000))),
    (.floor (0, 3, 9) true, ((mkRat (319622577959) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (739791) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (271470110783) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (115012402657) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 7) true, ((mkRat (7091560321) 10000000000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 6) true, ((mkRat (133688974781) 1000000000000))),
    (.floor (2, 4, 7) false, ((mkRat (7091560321) 10000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (343603) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (343603) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (33953817651) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (981759066519) 1000000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (44092787199) 100000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (34935692677) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (837589806869) 1000000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (20460041727) 40000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (114838451477) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (864941) 1000000))),
    (.cap (1, 4, 6) false .box, ((mkRat (251066492983) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (23201435787) 50000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (18746180849) 31250000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (864941) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (748122933481) 1000000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (296409226113) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (513421193131) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (42396812997) 200000000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [18, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (39961) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [37, 13, 14], ⟨areaIndex (2, 3, 6), false, ((mkRat (136677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [5, 11, 6, 10, 36], ⟨areaIndex (0, 3, 6), true, ((mkRat (250733) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [5, 11, 6, 10, 31], ⟨areaIndex (0, 7, 9), true, ((mkRat (18179) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [20, 23, 21, 22, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (28511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 16, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (5951) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [52, 9, 25, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (29169) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [24, 8, 25, 7, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (232351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [54, 16, 24, 53, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (12717) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [20, 25, 52, 24, 46], ⟨areaIndex (3, 4, 9), true, ((mkRat (151531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 51, 24, 5, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (61979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [58, 25, 23, 24, 44], ⟨areaIndex (7, 8, 9), true, ((mkRat (12641) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 6), [14, 2, 13, 4, 49, 27, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (41591) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [15, 55, 58, 0, 17, 4, 34], ⟨areaIndex (1, 3, 9), true, ((mkRat (323979) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [48, 10, 14, 3, 13, 5, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (202423) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [10, 61, 51, 14, 11, 15, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (179177) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 39, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (82143) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 4, 32], ⟨areaIndex (0, 4, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [20, 4, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (195387) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [57, 4, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (274881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 67], ⟨areaIndex (0, 7, 9), false, ((mkRat (63189) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 11, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (365177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [62, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (388423) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 56, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (35967) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 57, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (62949) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [22, 23, 59], ⟨areaIndex (3, 7, 9), true, ((mkRat (31241) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (31241) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 50, 64, 65, 71, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (225843) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [26, 14, 50, 64, 69, 17, 73], ⟨areaIndex (6, 7, 9), true, ((mkRat (91143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 75, 10, 60, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (288409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 75, 10, 60, 27, 40], ⟨areaIndex (1, 4, 6), false, ((mkRat (244879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 7, false⟩, [34, 24, 69, 67, 3, 19], ⟨areaIndex (2, 7, 9), true, ((mkRat (85741) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [34, 24, 69, 67, 4, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (12667) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [34, 24, 69, 67, 66, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (37339) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 7, 8, true⟩, [34, 24, 69, 67, 12, 74], ⟨areaIndex (7, 8, 9), true, ((mkRat (5621) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [68, 76, 11, 10, 0, 71, 56], ⟨areaIndex (1, 4, 6), true, ((mkRat (130433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 62, 14, 13, 17, 79, 81], ⟨areaIndex (6, 7, 9), true, ((mkRat (100187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 81, 57, 53, 71], ⟨areaIndex (1, 4, 9), true, ((mkRat (52813) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [72, 82, 23, 22, 20, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (156147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [72, 82, 23, 22, 43, 47], ⟨areaIndex (4, 7, 8), false, ((mkRat (102191) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [87, 82, 25, 24, 20, 86], ⟨areaIndex (3, 4, 9), true, ((mkRat (154737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 77, 64], ⟨areaIndex (0, 1, 3), true, ((mkRat (109139) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (193187) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 85, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (145813) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [43, 88, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (250193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 65, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (444533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [70, 66, 38, 29, 26], ⟨areaIndex (2, 3, 7), true, ((mkRat (54161) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [86, 66, 22, 4, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (282579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [88, 95, 23, 4, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (158899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [94, 53, 20, 70, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (215451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 91, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (98689) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [88, 65, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (140553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [96, 99, 25, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (20003) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [100, 91, 24, 98, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (111451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 90, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (195117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [102, 25, 23, 24, 80], ⟨areaIndex (7, 8, 9), true, ((mkRat (177393) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 77, 100, 10, 92], ⟨areaIndex (0, 4, 6), true, ((mkRat (26541) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [70, 10, 14, 93, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (218491) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [70, 10, 14, 93, 13, 66, 49], ⟨areaIndex (0, 1, 7), true, ((mkRat (549283) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [98, 10, 83, 66, 14, 65, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (307529) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 78, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (165687) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 100, 90, 107, 11, 20, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (25241) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 97, 90, 2, 102, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (181693) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 89, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (14297) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [34, 27, 106], ⟨areaIndex (1, 4, 7), false, ((mkRat (18397) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [100, 4, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (141687) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 11, 109], ⟨areaIndex (0, 7, 9), true, ((mkRat (48491) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [105, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (404491) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 101, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (297451) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [43, 96, 22], ⟨areaIndex (4, 7, 8), false, ((mkRat (15507) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 100, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (495099) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 103], ⟨areaIndex (4, 7, 8), true, ((mkRat (363393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 77, 108, 65, 116, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (458573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 120, 10, 104, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (146161) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 120, 10, 104, 27, 112], ⟨areaIndex (1, 4, 6), false, ((mkRat (240779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [34, 24, 114, 113, 4, 43], ⟨areaIndex (3, 4, 9), false, ((mkRat (58463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 7, false⟩, [34, 24, 114, 113, 66, 20], ⟨areaIndex (3, 7, 9), true, ((mkRat (97867) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 105, 14, 13, 17, 110, 124], ⟨areaIndex (6, 7, 9), true, ((mkRat (208169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 119, 22, 96, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (836699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 124, 100, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (104567) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 124, 100, 98, 116], ⟨areaIndex (1, 4, 9), true, ((mkRat (112697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [118, 103, 23, 22, 20, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (8021) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [117, 103, 25, 24, 20, 129], ⟨areaIndex (3, 4, 9), true, ((mkRat (160131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 121, 108], ⟨areaIndex (0, 1, 3), true, ((mkRat (551009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 125], ⟨areaIndex (0, 7, 9), true, ((mkRat (394169) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 128, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (298697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [43, 130, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (30937) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [115, 66, 38, 29, 26], ⟨areaIndex (2, 3, 7), true, ((mkRat (289079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [129, 66, 22, 4, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (143521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [130, 136, 23, 4, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (10111) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [135, 98, 20, 115, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (114121) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 133, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (50317) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [111, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (452613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [130, 65, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (286741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 141, 25, 4, 126], ⟨areaIndex (3, 4, 9), true, ((mkRat (162251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [142, 133, 24, 139, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (5741) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 132, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (99107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [144, 25, 23, 24, 123], ⟨areaIndex (7, 8, 9), true, ((mkRat (194639) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 121, 142, 10, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (43159) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [115, 10, 14, 93, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (110333) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 122, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (20827) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 138, 132, 2, 144, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (190007) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 145, 65, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (444317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 131, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (283283) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 132], ⟨areaIndex (0, 4, 9), false, ((mkRat (24139) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [147, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (203333) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 143, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (15041) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 142, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (61609) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 145], ⟨areaIndex (4, 7, 8), true, ((mkRat (380639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 121, 148, 65, 154, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (92241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 157, 10, 146, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (4616) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 157, 10, 146, 27, 140], ⟨areaIndex (1, 4, 6), false, ((mkRat (23713) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [37, 147, 14, 13, 154, 19, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (463093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 147, 14, 13, 17, 149, 144], ⟨areaIndex (6, 7, 9), true, ((mkRat (212539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 156, 22, 137, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (288459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 156, 22, 137, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (418141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 144, 142, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (418107) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 144, 142, 4, 65], ⟨areaIndex (0, 4, 9), true, ((mkRat (57791) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 144, 142, 139, 154], ⟨areaIndex (1, 4, 9), true, ((mkRat (1441) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 158, 148], ⟨areaIndex (0, 1, 3), true, ((mkRat (3469) 6250))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 161], ⟨areaIndex (0, 7, 9), true, ((mkRat (398539) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 166, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (1883) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [153, 66, 38, 29, 26], ⟨areaIndex (2, 3, 7), true, ((mkRat (9111) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [142, 162, 23, 4, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (162841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [170, 139, 20, 153, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (461981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 169, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (202689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [151, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (447783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [171, 165, 25, 4, 163], ⟨areaIndex (3, 4, 9), true, ((mkRat (20391) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [175, 169, 24, 173, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (116087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 168, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (3999) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 150, 25, 168, 152], ⟨areaIndex (7, 8, 9), true, ((mkRat (202953) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 158, 175, 10, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (108737) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [153, 10, 14, 93, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (1381) 6250))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 159, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (83721) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 172, 168, 2, 177, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (385923) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 178, 65, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (454997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 167, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (112507) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 168], ⟨areaIndex (0, 4, 9), false, ((mkRat (190927) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [180, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (5087) 12500))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 176, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (302087) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 175, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (98399) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 178], ⟨areaIndex (4, 7, 8), true, ((mkRat (388953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 160, 10, 179, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (296927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 160, 10, 179, 27, 174], ⟨areaIndex (1, 4, 6), false, ((mkRat (23469) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [37, 180, 14, 13, 187, 19, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (463847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 180, 14, 13, 17, 182, 177], ⟨areaIndex (6, 7, 9), true, ((mkRat (214439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 189, 22, 171, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (72393) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 189, 22, 171, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (26129) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 177, 175, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (836087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 177, 175, 4, 65], ⟨areaIndex (0, 4, 9), true, ((mkRat (289871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 177, 175, 173, 187], ⟨areaIndex (1, 4, 9), true, ((mkRat (58131) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 190, 181], ⟨areaIndex (0, 1, 3), true, ((mkRat (557369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 193], ⟨areaIndex (0, 7, 9), true, ((mkRat (400439) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 198, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (151131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [186, 66, 38, 29, 26], ⟨areaIndex (2, 3, 7), true, ((mkRat (291887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [175, 194, 23, 4, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (32677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [202, 173, 20, 186, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (463331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 201, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (203229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [184, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (444119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [203, 197, 25, 4, 195], ⟨areaIndex (3, 4, 9), true, ((mkRat (6541) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [207, 201, 24, 205, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (23319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 200, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (40141) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 183, 25, 200, 185], ⟨areaIndex (7, 8, 9), true, ((mkRat (10417) 50000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 190, 207, 10, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (218221) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [186, 10, 14, 93, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (221) 1000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 191, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (83997) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 204, 200, 2, 209, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (97021) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 210, 65, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (115479) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 199, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (280103) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 197, 200], ⟨areaIndex (0, 4, 7), true, ((mkRat (78331) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 200], ⟨areaIndex (0, 4, 9), false, ((mkRat (189977) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [212, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (407) 1000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 208, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (60519) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [204, 42, 20], ⟨areaIndex (2, 3, 7), true, ((mkRat (29239) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 207, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (245799) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 210], ⟨areaIndex (4, 7, 8), true, ((mkRat (19717) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 192, 10, 211, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (59519) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 192, 10, 211, 27, 206], ⟨areaIndex (1, 4, 6), false, ((mkRat (233093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [37, 212, 14, 13, 220, 19, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (464149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 212, 14, 13, 17, 214, 209], ⟨areaIndex (6, 7, 9), true, ((mkRat (107591) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 223, 22, 203, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (14507) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 223, 22, 203, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (836049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 209, 207, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (836029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 209, 207, 4, 217], ⟨areaIndex (0, 4, 9), true, ((mkRat (290671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 209, 207, 205, 220], ⟨areaIndex (1, 4, 9), true, ((mkRat (29167) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 224, 213], ⟨areaIndex (0, 1, 3), true, ((mkRat (558589) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [24, 231, 200], ⟨areaIndex (0, 4, 7), true, ((mkRat (78411) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 227], ⟨areaIndex (0, 7, 9), true, ((mkRat (200591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 232, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (75667) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 234, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (55597) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [207, 228, 23, 4, 230], ⟨areaIndex (3, 4, 8), true, ((mkRat (32729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [221, 205, 20, 219, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (115991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 236, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (81381) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [216, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (221001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [207, 234, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (145423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [238, 242, 25, 4, 229], ⟨areaIndex (3, 4, 9), true, ((mkRat (163821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [243, 236, 24, 240, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (116859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 235, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (201) 500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 215, 25, 235, 218], ⟨areaIndex (7, 8, 9), true, ((mkRat (211257) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 224, 243, 10, 222], ⟨areaIndex (0, 4, 6), true, ((mkRat (10929) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [219, 10, 14, 237, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (110519) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 225, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (42089) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 239, 235, 2, 245, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (388973) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 246, 234, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (465981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 233, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (279493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [243, 4, 218], ⟨areaIndex (0, 3, 9), true, ((mkRat (744807) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 242, 235], ⟨areaIndex (0, 4, 7), true, ((mkRat (196257) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 235], ⟨areaIndex (0, 4, 9), false, ((mkRat (379211) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [248, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (203519) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 244, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (302859) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [239, 42, 20], ⟨areaIndex (2, 3, 7), true, ((mkRat (293023) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 243, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (245651) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 246], ⟨areaIndex (4, 7, 8), true, ((mkRat (397257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 226, 10, 247, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (74479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 226, 10, 247, 27, 241], ⟨areaIndex (1, 4, 6), false, ((mkRat (11611) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 7, true⟩, [37, 248, 14, 13, 257, 19, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (232153) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 248, 14, 13, 17, 250, 245], ⟨areaIndex (6, 7, 9), true, ((mkRat (215481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 260, 22, 238, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (72603) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 260, 22, 238, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (209003) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 245, 243, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (417993) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 245, 243, 4, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (291357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [43, 24, 245, 243, 66, 34], ⟨areaIndex (0, 7, 9), false, ((mkRat (476413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 245, 243, 240, 257], ⟨areaIndex (1, 4, 9), true, ((mkRat (116901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 261, 249], ⟨areaIndex (0, 1, 3), true, ((mkRat (69909) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [24, 268, 235], ⟨areaIndex (0, 4, 7), true, ((mkRat (785539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 264], ⟨areaIndex (0, 7, 9), true, ((mkRat (401481) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 270, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (302901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 272, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (444911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 11, 253, 10, 269], ⟨areaIndex (0, 3, 6), true, ((mkRat (297957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [243, 265, 23, 4, 267], ⟨areaIndex (3, 4, 8), true, ((mkRat (16381) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [258, 240, 20, 256, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (116111) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 274, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (407161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [252, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (220447) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [243, 272, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (291469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [277, 281, 25, 4, 266], ⟨areaIndex (3, 4, 9), true, ((mkRat (20501) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [282, 274, 24, 279, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (58509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 273, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (201119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 251, 25, 273, 255], ⟨areaIndex (7, 8, 9), true, ((mkRat (212741) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 276, 282, 10, 259], ⟨areaIndex (0, 4, 6), true, ((mkRat (3419) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [256, 10, 14, 275, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (110531) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 262, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (168553) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 278, 273, 2, 284, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (389423) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 285, 272, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (93613) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 271, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (558303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [282, 4, 255], ⟨areaIndex (0, 3, 9), true, ((mkRat (745737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 281, 273], ⟨areaIndex (0, 4, 7), true, ((mkRat (15719) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 273], ⟨areaIndex (0, 4, 9), false, ((mkRat (11841) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [287, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (203531) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 283, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (151509) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [278, 42, 20], ⟨areaIndex (2, 3, 7), true, ((mkRat (293503) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 282, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (98223) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 285], ⟨areaIndex (4, 7, 8), true, ((mkRat (398741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 263, 10, 286, 27, 280], ⟨areaIndex (1, 4, 6), false, ((mkRat (57941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [269, 264, 11, 10, 66, 292], ⟨areaIndex (0, 3, 6), true, ((mkRat (298139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 287, 14, 13, 17, 289, 284], ⟨areaIndex (6, 7, 9), true, ((mkRat (215621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 299, 22, 277, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (36323) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 299, 22, 277, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (208997) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 284, 282, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (835959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 284, 282, 4, 293], ⟨areaIndex (0, 4, 9), true, ((mkRat (72939) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [43, 24, 284, 282, 66, 34], ⟨areaIndex (0, 7, 9), false, ((mkRat (95239) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 284, 282, 279, 296], ⟨areaIndex (1, 4, 9), true, ((mkRat (29261) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [14, 301, 288], ⟨areaIndex (0, 1, 3), true, ((mkRat (139923) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [24, 306, 273], ⟨areaIndex (0, 4, 7), true, ((mkRat (786237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 302], ⟨areaIndex (0, 7, 9), true, ((mkRat (401621) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 308, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (75761) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 310, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (444977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 11, 292, 10, 307], ⟨areaIndex (0, 3, 6), true, ((mkRat (11931) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [282, 303, 23, 4, 305], ⟨areaIndex (3, 4, 8), true, ((mkRat (81957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [297, 279, 20, 295, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (58097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 312, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (407319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [291, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (440273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [282, 310, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (291819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [315, 319, 25, 4, 304], ⟨areaIndex (3, 4, 9), true, ((mkRat (82059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [320, 312, 24, 317, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (117113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 311, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (402349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 290, 25, 311, 294], ⟨areaIndex (7, 8, 9), true, ((mkRat (42691) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 314, 320, 10, 298], ⟨areaIndex (0, 4, 6), true, ((mkRat (10949) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [295, 10, 14, 313, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (110537) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 300, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (168657) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 316, 311, 2, 322, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (194839) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 323, 310, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (469069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [30, 309, 27], ⟨areaIndex (1, 3, 4), false, ((mkRat (557883) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [320, 4, 294], ⟨areaIndex (0, 3, 9), true, ((mkRat (373073) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 319, 311], ⟨areaIndex (0, 4, 7), true, ((mkRat (19661) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 311], ⟨areaIndex (0, 4, 9), false, ((mkRat (94693) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [325, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (203537) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 321, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (303113) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [316, 42, 20], ⟨areaIndex (2, 3, 7), true, ((mkRat (58767) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 320, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (98201) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 323], ⟨areaIndex (4, 7, 8), true, ((mkRat (79891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 314, 326, 331, 334, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (92891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 338, 10, 324, 27, 318], ⟨areaIndex (1, 4, 6), false, ((mkRat (231487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 325, 14, 13, 17, 327, 322], ⟨areaIndex (6, 7, 9), true, ((mkRat (43139) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 337, 22, 315, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (290693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 337, 22, 315, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (835973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 322, 320, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (835943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 322, 320, 4, 331], ⟨areaIndex (0, 4, 9), true, ((mkRat (291979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [43, 24, 322, 320, 66, 34], ⟨areaIndex (0, 7, 9), false, ((mkRat (476067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 322, 320, 317, 334], ⟨areaIndex (1, 4, 9), true, ((mkRat (117129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [24, 344, 311], ⟨areaIndex (0, 4, 7), true, ((mkRat (3933) 5000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 340], ⟨areaIndex (0, 7, 9), true, ((mkRat (80339) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 346, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (303129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 347, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (111253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 11, 330, 10, 345], ⟨areaIndex (0, 3, 6), true, ((mkRat (74609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [320, 341, 23, 4, 343], ⟨areaIndex (3, 4, 8), true, ((mkRat (163977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [335, 317, 20, 333, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (92999) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 349, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (101853) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [329, 34, 20, 0, 4], ⟨areaIndex (1, 4, 7), false, ((mkRat (439891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [320, 347, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (146007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [352, 356, 25, 4, 342], ⟨areaIndex (3, 4, 9), true, ((mkRat (164181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [357, 349, 24, 354, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (117169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 348, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (50301) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 328, 25, 348, 332], ⟨areaIndex (7, 8, 9), true, ((mkRat (106899) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [20, 11, 24, 351, 357, 10, 336], ⟨areaIndex (0, 4, 6), true, ((mkRat (219071) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [333, 10, 14, 350, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (5527) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 339, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (168719) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [1, 24, 353, 348, 2, 359, 30], ⟨areaIndex (2, 7, 9), true, ((mkRat (389831) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 360, 347, 23, 66, 25, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (93911) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [357, 4, 332], ⟨areaIndex (0, 3, 9), true, ((mkRat (746349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 356, 348], ⟨areaIndex (0, 4, 7), true, ((mkRat (786709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 34, 348], ⟨areaIndex (0, 4, 9), false, ((mkRat (189349) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [362, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (10177) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 358, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (303169) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 7)), [353, 42, 20], ⟨areaIndex (2, 3, 7), true, ((mkRat (147027) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 360], ⟨areaIndex (4, 7, 8), true, ((mkRat (199899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 351, 363, 367, 370, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (464561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 4, false⟩, [34, 373, 10, 361, 27, 355], ⟨areaIndex (1, 4, 6), false, ((mkRat (14457) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [345, 340, 11, 10, 0, 370, 358], ⟨areaIndex (1, 4, 6), true, ((mkRat (69389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [37, 362, 14, 13, 17, 364, 359], ⟨areaIndex (6, 7, 9), true, ((mkRat (107869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [43, 372, 22, 352, 4, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (145379) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 372, 22, 352, 30, 34], ⟨areaIndex (0, 4, 8), false, ((mkRat (208991) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [43, 24, 359, 357, 30, 32], ⟨areaIndex (0, 3, 9), false, ((mkRat (417967) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [43, 24, 359, 357, 4, 367], ⟨areaIndex (0, 4, 9), true, ((mkRat (36513) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 7, true⟩, [43, 24, 359, 357, 66, 34], ⟨areaIndex (0, 7, 9), false, ((mkRat (475993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 4, true⟩, [43, 24, 359, 357, 354, 370], ⟨areaIndex (1, 4, 9), true, ((mkRat (58589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [24, 380, 348], ⟨areaIndex (0, 4, 7), true, ((mkRat (786799) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [10, 11, 376], ⟨areaIndex (0, 7, 9), true, ((mkRat (200869) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [24, 382, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (151589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 383, 2, 66, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (445031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [66, 11, 366, 10, 381], ⟨areaIndex (0, 3, 6), true, ((mkRat (149261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [357, 377, 23, 4, 379], ⟨areaIndex (3, 4, 8), true, ((mkRat (164013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [371, 354, 20, 369, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (93027) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [20, 0, 385, 4, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (203733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [357, 383, 24, 4, 43], ⟨areaIndex (0, 4, 9), true, ((mkRat (73031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [43, 368, 357, 383, 4], ⟨areaIndex (4, 7, 9), false, ((mkRat (160401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [388, 391, 25, 4, 378], ⟨areaIndex (3, 4, 9), true, ((mkRat (164217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [393, 385, 24, 390, 43], ⟨areaIndex (1, 4, 9), true, ((mkRat (117201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [20, 384, 24, 66, 34], ⟨areaIndex (3, 7, 9), true, ((mkRat (201221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [24, 365, 25, 384, 368], ⟨areaIndex (7, 8, 9), true, ((mkRat (21397) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [369, 10, 14, 386, 13, 66, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (55271) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 13, 2, 14, 29, 374, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (168759) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [20, 398, 383, 14, 66, 375, 30], ⟨areaIndex (1, 6, 7), true, ((mkRat (304303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [14, 387, 398], ⟨areaIndex (0, 1, 3), true, ((mkRat (560281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [399, 398, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (283031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [389, 29, 30], ⟨areaIndex (0, 2, 4), false, ((mkRat (16311) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [24, 391, 384], ⟨areaIndex (0, 4, 7), true, ((mkRat (393431) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [397, 13, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (101771) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [24, 394, 17], ⟨areaIndex (1, 4, 7), true, ((mkRat (303201) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 393, 24], ⟨areaIndex (3, 7, 9), false, ((mkRat (245453) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [406, 23, 396], ⟨areaIndex (3, 7, 8), false, ((mkRat (2874) 15625))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [24, 25, 396], ⟨areaIndex (4, 7, 8), true, ((mkRat (39997) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [26, 14, 387, 398, 403, 405, 20], ⟨areaIndex (4, 6, 7), true, ((mkRat (29039) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 402 (0, 2, 4) true, [((mkRat (16311) 25000), []), (-1, [1])]⟩,
    ⟨.endpoint 400 (0, 1, 3) false, [((mkRat (-560281) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 401 (0, 1, 7) false, [((mkRat (-283031) 500000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 389 (2, 3, 4) true, [((mkRat (106973) 200000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 404 (1, 2, 3) true, [((mkRat (-101771) 250000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 20 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 405 (1, 4, 7) false, [((mkRat (-303201) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 13 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 397 (2, 3, 6) true, [((mkRat (-55271) 250000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 409 (4, 6, 7) true, [((mkRat (-29039) 62500), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 398 (0, 1, 6) false, [((mkRat (-168759) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 407 (3, 7, 8) true, [((mkRat (2874) 15625), []), (1, [2, 8]), (-1, [2, 10]), (-1, [8, 11]), (-1, [9]), (1, [9, 10]), (1, [11])]⟩,
    ⟨.endpoint 408 (4, 7, 8) false, [((mkRat (-39997) 100000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 388 (3, 4, 8) false, [((mkRat (-1164013) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 395 (3, 7, 9) true, [((mkRat (-201221) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 24 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 392 (4, 7, 9) false, [((mkRat (160401) 1000000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 393 (3, 4, 9) false, [((mkRat (-1164217) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 25 (4, 8, 9) true, [((mkRat (-93) 1000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 23 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 14 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 17 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 384 (0, 7, 9) true, [((mkRat (-200869) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩],
    [⟨0, 1, true, ((mkRat (235283) 500000))⟩,
    ⟨0, 2, true, ((mkRat (13533) 100000))⟩,
    ⟨1, 1, false, ((mkRat (16311) 25000))⟩,
    ⟨2, 0, true, ((mkRat (560281) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (283031) 500000))⟩,
    ⟨4, 3, true, ((mkRat (13533) 100000))⟩,
    ⟨5, 1, false, ((mkRat (633277) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (118649) 200000))⟩,
    ⟨6, 1, false, ((mkRat (286089) 500000))⟩,
    ⟨7, 2, false, ((mkRat (98691) 500000))⟩,
    ⟨7, 3, false, ((mkRat (98691) 500000))⟩,
    ⟨7, 8, true, ((mkRat (234487) 250000))⟩,
    ⟨7, 9, true, ((mkRat (234487) 250000))⟩,
    ⟨8, 0, false, ((mkRat (659057) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (50259) 200000))⟩,
    ⟨10, 7, true, ((mkRat (335837) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (231329) 500000))⟩,
    ⟨12, 6, true, ((mkRat (256061) 1000000))⟩,
    ⟨13, 10, false, ((mkRat (178489) 200000))⟩,
    ⟨14, 10, true, ((mkRat (357639) 500000))⟩,
    ⟨15, 11, false, ((mkRat (537431) 1000000))⟩,
    ⟨16, 10, true, ((mkRat (787581) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (432567) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (133643) 250000))⟩,
    ⟨18, 13, false, ((mkRat (178489) 200000))⟩,
    ⟨19, 13, true, ((mkRat (377577) 500000))⟩,
    ⟨20, 12, true, ((mkRat (432803) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (197669) 250000))⟩,
    ⟨21, 13, true, ((mkRat (397629) 500000))⟩,
    ⟨22, 10, true, ((mkRat (31813) 40000))⟩,
    ⟨23, 6, false, ((mkRat (197057) 500000))⟩,
    ⟨24, 6, true, ((mkRat (66769) 250000))⟩,
    ⟨25, 7, false, ((mkRat (88551) 200000))⟩,
    ⟨26, 13, true, ((mkRat (835433) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (523171) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (471167) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (20317) 125000))⟩,
    ⟨4, 3, true, ((mkRat (14111) 100000))⟩,
    ⟨6, 0, true, ((mkRat (593919) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (545781) 1000000))⟩,
    ⟨7, 2, false, ((mkRat (191981) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (42827) 250000))⟩,
    ⟨7, 8, true, ((mkRat (484901) 500000))⟩,
    ⟨7, 9, true, ((mkRat (194111) 200000))⟩,
    ⟨8, 0, false, ((mkRat (651823) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (69127) 250000))⟩,
    ⟨10, 7, true, ((mkRat (347393) 1000000))⟩,
    ⟨13, 10, false, ((mkRat (888951) 1000000))⟩,
    ⟨15, 11, false, ((mkRat (267159) 500000))⟩,
    ⟨16, 10, true, ((mkRat (814551) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (230887) 500000))⟩,
    ⟨17, 12, false, ((mkRat (129863) 250000))⟩,
    ⟨18, 13, false, ((mkRat (891721) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (448247) 1000000))⟩,
    ⟨21, 12, true, ((mkRat (449381) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (835719) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (104257) 125000))⟩,
    ⟨22, 11, true, ((mkRat (116801) 250000))⟩,
    ⟨23, 6, false, ((mkRat (180183) 500000))⟩,
    ⟨23, 7, true, ((mkRat (180683) 500000))⟩,
    ⟨24, 6, true, ((mkRat (143201) 500000))⟩,
    ⟨25, 7, false, ((mkRat (106781) 250000))⟩,
    ⟨26, 13, true, ((mkRat (214043) 250000))⟩,
    ⟨27, 12, false, ((mkRat (504849) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (242211) 500000))⟩,
    ⟨0, 2, true, ((mkRat (85199) 500000))⟩,
    ⟨4, 3, true, ((mkRat (35669) 250000))⟩,
    ⟨6, 0, true, ((mkRat (152297) 250000))⟩,
    ⟨6, 1, false, ((mkRat (21289) 40000))⟩,
    ⟨7, 2, false, ((mkRat (38101) 200000))⟩,
    ⟨7, 3, false, ((mkRat (32691) 200000))⟩,
    ⟨7, 8, true, ((mkRat (979221) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (979893) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (649687) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (148719) 500000))⟩,
    ⟨13, 10, false, ((mkRat (887899) 1000000))⟩,
    ⟨15, 11, false, ((mkRat (533467) 1000000))⟩,
    ⟨16, 11, true, ((mkRat (235091) 500000))⟩,
    ⟨18, 13, false, ((mkRat (891523) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (113181) 250000))⟩,
    ⟨21, 12, true, ((mkRat (459763) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (856973) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (849771) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (485011) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (340981) 1000000))⟩,
    ⟨23, 7, true, ((mkRat (384457) 1000000))⟩,
    ⟨24, 6, true, ((mkRat (151291) 500000))⟩,
    ⟨25, 7, false, ((mkRat (417747) 1000000))⟩,
    ⟨26, 0, false, ((mkRat (64417) 100000))⟩,
    ⟨26, 13, true, ((mkRat (54539) 62500))⟩,
    ⟨27, 12, false, ((mkRat (124959) 250000))⟩],
    [((mkRat (152297) 250000), (mkRat (64417) 100000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (151291) 500000), (mkRat (340981) 1000000)), ((mkRat (384457) 1000000), (mkRat (417747) 1000000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (849771) 1000000), (mkRat (887899) 1000000)), ((mkRat (485011) 1000000), (mkRat (533467) 1000000)), ((mkRat (459763) 1000000), (mkRat (124959) 250000)), ((mkRat (54539) 62500), (mkRat (891523) 1000000))]⟩⟩

def mmpm_node_rmmpmpEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-63899682919) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-63172360201) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-38870137141) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-46859832823) 200000000000)),
    .box (0, 4, 8) false ((mkRat (-152514630303) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-62807821607) 200000000000)),
    .box (0, 7, 8) false ((mkRat (-299217654503) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-22165984119) 62500000000)),
    .box (0, 8, 9) true ((mkRat (-118721139423) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-451580192123) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-203416837649) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-45270472143) 200000000000)),
    .box (1, 3, 9) true ((mkRat (-87406476279) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-299631707771) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-60169506187) 500000000000)),
    .box (1, 6, 9) true ((mkRat (-33545696047) 200000000000)),
    .box (1, 7, 8) false ((mkRat (-48645243987) 125000000000)),
    .box (1, 8, 9) true ((mkRat (-245030727423) 1000000000000))],
   .unsigned (2, 4, 6) ((mkRat (8786679211) 100000000000)) ((mkRat (-338816869) 500000000000))⟩

def mmpm_node_rmmpmpStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rmmpmpStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpmpStage0SignData1 : List SignStep := (mmpm_node_rmmpmpStage0.signs.drop 0).take 8
def mmpm_node_rmmpmpStage0Facts1 : List SFact := mmpm_node_rmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage0Facts0
theorem mmpm_node_rmmpmpStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts0 mmpm_node_rmmpmpStage0SignData1 = some mmpm_node_rmmpmpStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmpmpStage0SignData2 : List SignStep := (mmpm_node_rmmpmpStage0.signs.drop 8).take 8
def mmpm_node_rmmpmpStage0Facts2 : List SFact := mmpm_node_rmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage0Facts1
theorem mmpm_node_rmmpmpStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts1 mmpm_node_rmmpmpStage0SignData2 = some mmpm_node_rmmpmpStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmpmpStage0SignData3 : List SignStep := (mmpm_node_rmmpmpStage0.signs.drop 16).take 8
def mmpm_node_rmmpmpStage0Facts3 : List SFact := mmpm_node_rmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage0Facts2
theorem mmpm_node_rmmpmpStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts2 mmpm_node_rmmpmpStage0SignData3 = some mmpm_node_rmmpmpStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmpmpStage0SignData4 : List SignStep := (mmpm_node_rmmpmpStage0.signs.drop 24).take 7
def mmpm_node_rmmpmpStage0Facts4 : List SFact := mmpm_node_rmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage0Facts3
theorem mmpm_node_rmmpmpStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts3 mmpm_node_rmmpmpStage0SignData4 = some mmpm_node_rmmpmpStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts0 mmpm_node_rmmpmpStage0.signs = some mmpm_node_rmmpmpStage0Facts4 := by
  let chunks := mmpm_node_rmmpmpStage0SignData1 ++ (mmpm_node_rmmpmpStage0SignData2 ++ (mmpm_node_rmmpmpStage0SignData3 ++ (mmpm_node_rmmpmpStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts0 steps = some mmpm_node_rmmpmpStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmpStage0Signs1_checked (replaySigns_compose mmpm_node_rmmpmpStage0Signs2_checked (replaySigns_compose mmpm_node_rmmpmpStage0Signs3_checked (mmpm_node_rmmpmpStage0Signs4_checked))))

theorem mmpm_node_rmmpmpStage0Seeds0_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds1_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds2_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds3_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds4_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds5_checked :
    (listSlice mmpm_node_rmmpmpStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Seeds_checked : mmpm_node_rmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage0Seeds0_checked, mmpm_node_rmmpmpStage0Seeds1_checked, mmpm_node_rmmpmpStage0Seeds2_checked, mmpm_node_rmmpmpStage0Seeds3_checked, mmpm_node_rmmpmpStage0Seeds4_checked, mmpm_node_rmmpmpStage0Seeds5_checked]

def mmpm_node_rmmpmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨39, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (34946707593) 62500000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨79, false, ((mkRat (57994315693) 100000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨49, false, ((mkRat (269683) 500000))⟩,
    ⟨36, true, ((mkRat (170739) 1000000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (361087) 1000000))⟩,
    ⟨349, true, ((mkRat (33341) 250000))⟩,
    ⟨789, true, ((mkRat (24053) 250000))⟩,
    ⟨46, true, ((mkRat (161989) 1000000))⟩,
    ⟨236, true, ((mkRat (26011) 200000))⟩,
    ⟨346, true, ((mkRat (43143) 250000))⟩,
    ⟨167, true, ((mkRat (9557) 50000))⟩,
    ⟨679, true, ((mkRat (15799) 125000))⟩,
    ⟨13, false, ((mkRat (104667) 125000))⟩,
    ⟨17, false, ((mkRat (420539) 500000))⟩,
    ⟨17, true, ((mkRat (18857) 50000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨49, true, ((mkRat (221781) 1000000))⟩,
    ⟨79, true, ((mkRat (39049) 125000))⟩,
    ⟨123, true, ((mkRat (63211) 200000))⟩,
    ⟨379, true, ((mkRat (70553) 250000))⟩,
    ⟨478, true, ((mkRat (70553) 250000))⟩,
    ⟨24, false, ((mkRat (104667) 125000))⟩,
    ⟨346, true, ((mkRat (89469) 500000))⟩,
    ⟨467, true, ((mkRat (375273) 1000000))⟩,
    ⟨679, true, ((mkRat (69191) 500000))⟩,
    ⟨689, true, ((mkRat (31657) 250000))⟩,
    ⟨36, true, ((mkRat (56663) 250000))⟩,
    ⟨49, false, ((mkRat (252987) 500000))⟩,
    ⟨279, true, ((mkRat (45617) 200000))⟩,
    ⟨379, true, ((mkRat (15623) 50000))⟩,
    ⟨789, true, ((mkRat (4249) 40000))⟩,
    ⟨146, true, ((mkRat (122827) 1000000))⟩,
    ⟨467, true, ((mkRat (76153) 200000))⟩,
    ⟨679, true, ((mkRat (144903) 1000000))⟩,
    ⟨19, true, ((mkRat (88137) 500000))⟩,
    ⟨79, false, ((mkRat (285841) 500000))⟩,
    ⟨348, true, ((mkRat (134279) 1000000))⟩,
    ⟨349, true, ((mkRat (134427) 1000000))⟩,
    ⟨13, true, ((mkRat (103163) 250000))⟩,
    ⟨79, true, ((mkRat (330903) 1000000))⟩,
    ⟨89, true, ((mkRat (78157) 250000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨38, true, ((mkRat (230751) 1000000))⟩,
    ⟨348, true, ((mkRat (138643) 1000000))⟩,
    ⟨49, true, ((mkRat (46177) 200000))⟩,
    ⟨349, true, ((mkRat (34949) 250000))⟩,
    ⟨367, true, ((mkRat (376147) 1000000))⟩,
    ⟨789, true, ((mkRat (118283) 1000000))⟩,
    ⟨46, true, ((mkRat (172107) 1000000))⟩,
    ⟨236, true, ((mkRat (156701) 1000000))⟩,
    ⟨346, true, ((mkRat (227457) 1000000))⟩,
    ⟨167, true, ((mkRat (11229) 50000))⟩,
    ⟨679, true, ((mkRat (154397) 1000000))⟩,
    ⟨17, true, ((mkRat (20529) 50000))⟩,
    ⟨79, true, ((mkRat (340397) 1000000))⟩,
    ⟨123, true, ((mkRat (342701) 1000000))⟩,
    ⟨478, true, ((mkRat (304283) 1000000))⟩,
    ⟨689, true, ((mkRat (5739) 40000))⟩,
    ⟨36, true, ((mkRat (46953) 200000))⟩,
    ⟨49, false, ((mkRat (477969) 1000000))⟩,
    ⟨379, true, ((mkRat (66757) 200000))⟩,
    ⟨16, true, ((mkRat (23867) 250000))⟩,
    ⟨146, true, ((mkRat (61629) 500000))⟩,
    ⟨38, true, ((mkRat (234701) 1000000))⟩,
    ⟨19, true, ((mkRat (46201) 250000))⟩,
    ⟨49, true, ((mkRat (47149) 200000))⟩,
    ⟨79, false, ((mkRat (282211) 500000))⟩,
    ⟨17, true, ((mkRat (51631) 125000))⟩,
    ⟨89, true, ((mkRat (13179) 40000))⟩,
    ⟨16, true, ((mkRat (24627) 250000))⟩,
    ⟨348, true, ((mkRat (70363) 500000))⟩,
    ⟨349, true, ((mkRat (141151) 1000000))⟩,
    ⟨789, true, ((mkRat (130339) 1000000))⟩,
    ⟨46, true, ((mkRat (43411) 250000))⟩,
    ⟨236, true, ((mkRat (159647) 1000000))⟩,
    ⟨346, true, ((mkRat (227831) 1000000))⟩,
    ⟨167, true, ((mkRat (228761) 1000000))⟩,
    ⟨679, true, ((mkRat (31367) 200000))⟩,
    ⟨13, true, ((mkRat (426273) 1000000))⟩,
    ⟨17, true, ((mkRat (420269) 1000000))⟩,
    ⟨79, true, ((mkRat (68567) 200000))⟩,
    ⟨123, true, ((mkRat (345647) 1000000))⟩,
    ⟨478, true, ((mkRat (316339) 1000000))⟩,
    ⟨689, true, ((mkRat (36859) 250000))⟩,
    ⟨36, true, ((mkRat (117999) 500000))⟩,
    ⟨49, false, ((mkRat (475531) 1000000))⟩,
    ⟨379, true, ((mkRat (167821) 500000))⟩,
    ⟨16, true, ((mkRat (49849) 500000))⟩,
    ⟨146, true, ((mkRat (123647) 1000000))⟩,
    ⟨38, true, ((mkRat (236587) 1000000))⟩,
    ⟨19, true, ((mkRat (188599) 1000000))⟩,
    ⟨49, true, ((mkRat (236971) 1000000))⟩,
    ⟨79, false, ((mkRat (140723) 250000))⟩,
    ⟨17, true, ((mkRat (421459) 1000000))⟩,
    ⟨89, true, ((mkRat (83359) 250000))⟩,
    ⟨16, true, ((mkRat (12599) 125000))⟩,
    ⟨348, true, ((mkRat (28281) 200000))⟩,
    ⟨349, true, ((mkRat (70769) 500000))⟩,
    ⟨789, true, ((mkRat (66129) 500000))⟩,
    ⟨46, true, ((mkRat (173907) 1000000))⟩,
    ⟨236, true, ((mkRat (159973) 1000000))⟩,
    ⟨346, true, ((mkRat (228169) 1000000))⟩,
    ⟨167, true, ((mkRat (4613) 20000))⟩,
    ⟨679, true, ((mkRat (3151) 20000))⟩,
    ⟨13, true, ((mkRat (42979) 100000))⟩,
    ⟨17, true, ((mkRat (212221) 500000))⟩,
    ⟨79, true, ((mkRat (6871) 20000))⟩,
    ⟨123, true, ((mkRat (345973) 1000000))⟩,
    ⟨379, false, ((mkRat (143219) 250000))⟩,
    ⟨478, true, ((mkRat (159129) 500000))⟩,
    ⟨689, true, ((mkRat (14843) 100000))⟩,
    ⟨36, true, ((mkRat (236209) 1000000))⟩,
    ⟨49, false, ((mkRat (7419) 15625))⟩,
    ⟨379, true, ((mkRat (168093) 500000))⟩,
    ⟨16, true, ((mkRat (20257) 200000))⟩,
    ⟨146, true, ((mkRat (12373) 100000))⟩,
    ⟨38, true, ((mkRat (237201) 1000000))⟩,
    ⟨19, true, ((mkRat (189893) 1000000))⟩,
    ⟨49, true, ((mkRat (118661) 500000))⟩,
    ⟨79, false, ((mkRat (112491) 200000))⟩,
    ⟨17, true, ((mkRat (84987) 200000))⟩,
    ⟨89, true, ((mkRat (33443) 100000))⟩,
    ⟨16, true, ((mkRat (101659) 1000000))⟩,
    ⟨348, true, ((mkRat (141613) 1000000))⟩,
    ⟨349, true, ((mkRat (70827) 500000))⟩,
    ⟨789, true, ((mkRat (16599) 125000))⟩,
    ⟨46, true, ((mkRat (43501) 250000))⟩,
    ⟨236, true, ((mkRat (160009) 1000000))⟩,
    ⟨346, true, ((mkRat (228241) 1000000))⟩,
    ⟨167, true, ((mkRat (231319) 1000000))⟩,
    ⟨679, true, ((mkRat (157751) 1000000))⟩,
    ⟨13, true, ((mkRat (107717) 250000))⟩,
    ⟨17, true, ((mkRat (212989) 500000))⟩,
    ⟨79, true, ((mkRat (343751) 1000000))⟩,
    ⟨123, true, ((mkRat (346009) 1000000))⟩,
    ⟨379, false, ((mkRat (14319) 25000))⟩,
    ⟨478, true, ((mkRat (39849) 125000))⟩,
    ⟨689, true, ((mkRat (148677) 1000000))⟩,
    ⟨36, true, ((mkRat (118143) 500000))⟩,
    ⟨49, false, ((mkRat (94923) 200000))⟩,
    ⟨379, true, ((mkRat (336339) 1000000))⟩,
    ⟨16, true, ((mkRat (12729) 125000))⟩,
    ⟨146, true, ((mkRat (61877) 500000))⟩,
    ⟨38, true, ((mkRat (23739) 100000))⟩,
    ⟨19, true, ((mkRat (95167) 500000))⟩,
    ⟨49, true, ((mkRat (237427) 1000000))⟩,
    ⟨79, false, ((mkRat (22493) 40000))⟩,
    ⟨17, true, ((mkRat (426151) 1000000))⟩,
    ⟨89, true, ((mkRat (334677) 1000000))⟩,
    ⟨16, true, ((mkRat (101957) 1000000))⟩,
    ⟨348, true, ((mkRat (35419) 250000))⟩,
    ⟨349, true, ((mkRat (17711) 125000))⟩,
    ⟨789, true, ((mkRat (16617) 125000))⟩,
    ⟨46, true, ((mkRat (87029) 500000))⟩,
    ⟨236, true, ((mkRat (160013) 1000000))⟩,
    ⟨346, true, ((mkRat (114131) 500000))⟩,
    ⟨167, true, ((mkRat (115773) 500000))⟩,
    ⟨679, true, ((mkRat (9863) 62500))⟩,
    ⟨13, true, ((mkRat (431243) 1000000))⟩,
    ⟨17, true, ((mkRat (426503) 1000000))⟩,
    ⟨79, true, ((mkRat (5372) 15625))⟩,
    ⟨123, true, ((mkRat (346013) 1000000))⟩,
    ⟨379, false, ((mkRat (286363) 500000))⟩,
    ⟨478, true, ((mkRat (39867) 125000))⟩,
    ⟨689, true, ((mkRat (148739) 1000000))⟩,
    ⟨36, true, ((mkRat (23633) 100000))⟩,
    ⟨49, false, ((mkRat (237279) 500000))⟩,
    ⟨379, true, ((mkRat (336383) 1000000))⟩,
    ⟨16, true, ((mkRat (20403) 200000))⟩,
    ⟨146, true, ((mkRat (123761) 1000000))⟩,
    ⟨38, true, ((mkRat (237447) 1000000))⟩,
    ⟨19, true, ((mkRat (47621) 250000))⟩,
    ⟨49, true, ((mkRat (237457) 1000000))⟩,
    ⟨79, false, ((mkRat (281143) 500000))⟩,
    ⟨17, true, ((mkRat (426561) 1000000))⟩,
    ⟨89, true, ((mkRat (334739) 1000000))⟩,
    ⟨16, true, ((mkRat (12757) 125000))⟩,
    ⟨348, true, ((mkRat (28339) 200000))⟩,
    ⟨349, true, ((mkRat (141699) 1000000))⟩,
    ⟨789, true, ((mkRat (8311) 62500))⟩,
    ⟨46, true, ((mkRat (174077) 1000000))⟩,
    ⟨346, true, ((mkRat (57067) 250000))⟩,
    ⟨167, true, ((mkRat (11581) 50000))⟩,
    ⟨679, true, ((mkRat (2466) 15625))⟩,
    ⟨13, true, ((mkRat (215693) 500000))⟩,
    ⟨17, true, ((mkRat (106669) 250000))⟩,
    ⟨79, true, ((mkRat (21489) 62500))⟩,
    ⟨379, false, ((mkRat (114543) 200000))⟩,
    ⟨478, true, ((mkRat (4984) 15625))⟩,
    ⟨689, true, ((mkRat (74377) 500000))⟩,
    ⟨36, true, ((mkRat (47269) 200000))⟩,
    ⟨49, false, ((mkRat (237271) 500000))⟩,
    ⟨379, true, ((mkRat (67279) 200000))⟩,
    ⟨16, true, ((mkRat (4083) 40000))⟩,
    ⟨146, true, ((mkRat (123763) 1000000))⟩,
    ⟨38, true, ((mkRat (29683) 125000))⟩,
    ⟨19, true, ((mkRat (38107) 200000))⟩,
    ⟨49, true, ((mkRat (237467) 1000000))⟩,
    ⟨79, false, ((mkRat (281137) 500000))⟩,
    ⟨17, true, ((mkRat (85339) 200000))⟩,
    ⟨89, true, ((mkRat (167377) 500000))⟩,
    ⟨16, true, ((mkRat (102089) 1000000))⟩,
    ⟨348, true, ((mkRat (141701) 1000000))⟩,
    ⟨349, true, ((mkRat (70851) 500000))⟩,
    ⟨789, true, ((mkRat (66493) 500000))⟩,
    ⟨46, true, ((mkRat (174083) 1000000))⟩,
    ⟨346, true, ((mkRat (22827) 100000))⟩,
    ⟨167, true, ((mkRat (46329) 200000))⟩,
    ⟨679, true, ((mkRat (39457) 250000))⟩,
    ⟨13, true, ((mkRat (215717) 500000))⟩,
    ⟨17, true, ((mkRat (213367) 500000))⟩,
    ⟨79, true, ((mkRat (85957) 250000))⟩,
    ⟨379, false, ((mkRat (71589) 125000))⟩,
    ⟨478, true, ((mkRat (159493) 500000))⟩,
    ⟨689, true, ((mkRat (74379) 500000))⟩,
    ⟨36, true, ((mkRat (4727) 20000))⟩,
    ⟨49, false, ((mkRat (237269) 500000))⟩,
    ⟨379, true, ((mkRat (168199) 500000))⟩,
    ⟨16, true, ((mkRat (6381) 62500))⟩,
    ⟨146, true, ((mkRat (30941) 250000))⟩,
    ⟨38, true, ((mkRat (237469) 1000000))⟩,
    ⟨19, true, ((mkRat (23819) 125000))⟩,
    ⟨49, true, ((mkRat (23747) 100000))⟩,
    ⟨79, false, ((mkRat (56227) 100000))⟩,
    ⟨17, true, ((mkRat (426741) 1000000))⟩,
    ⟨89, true, ((mkRat (167379) 500000))⟩,
    ⟨16, true, ((mkRat (1021) 10000))⟩,
    ⟨348, true, ((mkRat (70851) 500000))⟩,
    ⟨349, true, ((mkRat (141703) 1000000))⟩,
    ⟨789, true, ((mkRat (132989) 1000000))⟩,
    ⟨46, true, ((mkRat (34817) 200000))⟩,
    ⟨346, true, ((mkRat (228271) 1000000))⟩,
    ⟨167, true, ((mkRat (231653) 1000000))⟩,
    ⟨679, true, ((mkRat (15783) 100000))⟩,
    ⟨13, true, ((mkRat (8629) 20000))⟩,
    ⟨17, true, ((mkRat (426753) 1000000))⟩,
    ⟨79, true, ((mkRat (34383) 100000))⟩,
    ⟨379, false, ((mkRat (572711) 1000000))⟩,
    ⟨478, true, ((mkRat (318989) 1000000))⟩,
    ⟨689, true, ((mkRat (3719) 25000))⟩,
    ⟨36, true, ((mkRat (236351) 1000000))⟩,
    ⟨49, false, ((mkRat (59317) 125000))⟩,
    ⟨379, true, ((mkRat (336399) 1000000))⟩,
    ⟨16, true, ((mkRat (51051) 500000))⟩,
    ⟨38, true, ((mkRat (23747) 100000))⟩,
    ⟨19, true, ((mkRat (190557) 1000000))⟩,
    ⟨79, false, ((mkRat (562269) 1000000))⟩,
    ⟨17, true, ((mkRat (85351) 200000))⟩,
    ⟨89, true, ((mkRat (8369) 25000))⟩,
    ⟨16, true, ((mkRat (12763) 125000))⟩,
    ⟨26, true, ((mkRat (56957) 500000))⟩,
    ⟨348, true, ((mkRat (141703) 1000000))⟩,
    ⟨789, true, ((mkRat (13299) 100000))⟩,
    ⟨46, true, ((mkRat (87043) 500000))⟩,
    ⟨167, true, ((mkRat (28957) 125000))⟩,
    ⟨13, true, ((mkRat (86291) 200000))⟩,
    ⟨17, true, ((mkRat (10669) 25000))⟩,
    ⟨478, true, ((mkRat (31899) 100000))⟩,
    ⟨36, true, ((mkRat (3693) 15625))⟩,
    ⟨16, true, ((mkRat (20421) 200000))⟩]
theorem mmpm_node_rmmpmpStage0Records_eq : mmpm_node_rmmpmpStage0Records = mmpm_node_rmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmpStage0Area0_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area1_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area2_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area3_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area4_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area5_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area6_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area7_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area8_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area9_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area10_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area11_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area12_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area13_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area14_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area15_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area16_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area17_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area18_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area19_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area20_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area21_checked :
    mmpm_node_rmmpmpStage0.area.checkSlice .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records (252,8) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Area_checked :
    mmpm_node_rmmpmpStage0.area.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 8)] mmpm_node_rmmpmpStage0Records_eq (by decide +kernel) mmpm_node_rmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage0Area0_checked, mmpm_node_rmmpmpStage0Area1_checked, mmpm_node_rmmpmpStage0Area2_checked, mmpm_node_rmmpmpStage0Area3_checked, mmpm_node_rmmpmpStage0Area4_checked, mmpm_node_rmmpmpStage0Area5_checked, mmpm_node_rmmpmpStage0Area6_checked, mmpm_node_rmmpmpStage0Area7_checked, mmpm_node_rmmpmpStage0Area8_checked, mmpm_node_rmmpmpStage0Area9_checked, mmpm_node_rmmpmpStage0Area10_checked, mmpm_node_rmmpmpStage0Area11_checked, mmpm_node_rmmpmpStage0Area12_checked, mmpm_node_rmmpmpStage0Area13_checked, mmpm_node_rmmpmpStage0Area14_checked, mmpm_node_rmmpmpStage0Area15_checked, mmpm_node_rmmpmpStage0Area16_checked, mmpm_node_rmmpmpStage0Area17_checked, mmpm_node_rmmpmpStage0Area18_checked, mmpm_node_rmmpmpStage0Area19_checked, mmpm_node_rmmpmpStage0Area20_checked, mmpm_node_rmmpmpStage0Area21_checked]

theorem mmpm_node_rmmpmpStage0Factors0_checked :
    (listSlice mmpm_node_rmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Factors1_checked :
    (listSlice mmpm_node_rmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Factors2_checked :
    (listSlice mmpm_node_rmmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Factors3_checked :
    (listSlice mmpm_node_rmmpmpStage0.coordinate.factors (24,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Factors_checked : mmpm_node_rmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage0Factors0_checked, mmpm_node_rmmpmpStage0Factors1_checked, mmpm_node_rmmpmpStage0Factors2_checked, mmpm_node_rmmpmpStage0Factors3_checked]

def mmpm_node_rmmpmpStage0CutData1 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpmpStage0CutBox1 : Box := [((mkRat (86291) 200000), (mkRat (104667) 125000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmpStage0Cut1_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0CutData1 = some mmpm_node_rmmpmpStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData2 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpmpStage0CutBox2 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmpStage0Cut2_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox1 mmpm_node_rmmpmpStage0CutData2 = some mmpm_node_rmmpmpStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData3 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpmpStage0CutBox3 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (581391) 1000000)), ((mkRat (28271) 200000), (mkRat (114533) 200000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmpStage0Cut3_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox2 mmpm_node_rmmpmpStage0CutData3 = some mmpm_node_rmmpmpStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData4 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpmpStage0CutBox4 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36421) 250000), (mkRat (581391) 1000000)), ((mkRat (28271) 200000), (mkRat (114533) 200000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (124753) 200000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (128231) 200000)), ((mkRat (36229) 100000), (mkRat (312813) 500000)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmpmpStage0Cut4_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox3 mmpm_node_rmmpmpStage0CutData4 = some mmpm_node_rmmpmpStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData5 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpmpStage0CutBox5 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36421) 250000), (mkRat (543747) 1000000)), ((mkRat (110757) 500000), (mkRat (114533) 200000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (124753) 200000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (128231) 200000)), ((mkRat (372263) 1000000), (mkRat (312813) 500000)), ((mkRat (319637) 500000), (mkRat (895381) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut5_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox4 mmpm_node_rmmpmpStage0CutData5 = some mmpm_node_rmmpmpStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData6 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpmpStage0CutBox6 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (6383) 15625), (mkRat (805869) 1000000)), ((mkRat (50719) 500000), (mkRat (21929) 100000)), ((mkRat (55533) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12659) 62500), (mkRat (543747) 1000000)), ((mkRat (256229) 1000000), (mkRat (64187) 125000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (124753) 200000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (128231) 200000)), ((mkRat (372263) 1000000), (mkRat (312813) 500000)), ((mkRat (692231) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut6_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox5 mmpm_node_rmmpmpStage0CutData6 = some mmpm_node_rmmpmpStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData7 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpmpStage0CutBox7 : Box := [((mkRat (86291) 200000), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (21929) 100000)), ((mkRat (33173) 250000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12659) 62500), (mkRat (543747) 1000000)), ((mkRat (256229) 1000000), (mkRat (64187) 125000)), ((mkRat (883411) 1000000), 1), ((mkRat (220537) 250000), 1), ((mkRat (124753) 200000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (128231) 200000)), ((mkRat (372263) 1000000), (mkRat (625237) 1000000)), ((mkRat (692231) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut7_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox6 mmpm_node_rmmpmpStage0CutData7 = some mmpm_node_rmmpmpStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData8 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpmpStage0CutBox8 : Box := [((mkRat (439331) 1000000), (mkRat (350433) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12659) 62500), (mkRat (543747) 1000000)), ((mkRat (256229) 1000000), (mkRat (64187) 125000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (124753) 200000), (mkRat (448253) 500000)), ((mkRat (18273) 50000), (mkRat (128231) 200000)), ((mkRat (372263) 1000000), (mkRat (625237) 1000000)), ((mkRat (692231) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut8_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox7 mmpm_node_rmmpmpStage0CutData8 = some mmpm_node_rmmpmpStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData9 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpmpStage0CutBox9 : Box := [((mkRat (439331) 1000000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12659) 62500), (mkRat (543747) 1000000)), ((mkRat (256229) 1000000), (mkRat (64187) 125000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (663867) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (632207) 1000000)), ((mkRat (372263) 1000000), (mkRat (625237) 1000000)), ((mkRat (692231) 1000000), (mkRat (895381) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut9_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox8 mmpm_node_rmmpmpStage0CutData9 = some mmpm_node_rmmpmpStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData10 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpmpStage0CutBox10 : Box := [((mkRat (439331) 1000000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (350433) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12659) 62500), (mkRat (112689) 250000)), ((mkRat (281947) 1000000), (mkRat (64187) 125000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (663867) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (632207) 1000000)), ((mkRat (201651) 500000), (mkRat (122427) 200000)), ((mkRat (692231) 1000000), (mkRat (223193) 250000))]
theorem mmpm_node_rmmpmpStage0Cut10_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox9 mmpm_node_rmmpmpStage0CutData10 = some mmpm_node_rmmpmpStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData11 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpmpStage0CutBox11 : Box := [((mkRat (439331) 1000000), (mkRat (344293) 500000)), ((mkRat (84819) 200000), (mkRat (344293) 500000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (33173) 250000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (112689) 250000)), ((mkRat (281947) 1000000), (mkRat (24121) 50000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (663867) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (632207) 1000000)), ((mkRat (201651) 500000), (mkRat (117689) 200000)), ((mkRat (5851) 8000), (mkRat (223193) 250000))]
theorem mmpm_node_rmmpmpStage0Cut11_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox10 mmpm_node_rmmpmpStage0CutData11 = some mmpm_node_rmmpmpStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData12 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmpmpStage0CutBox12 : Box := [((mkRat (94657) 200000), (mkRat (344293) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (135059) 1000000), (mkRat (199823) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (112689) 250000)), ((mkRat (281947) 1000000), (mkRat (24121) 50000)), ((mkRat (932869) 1000000), 1), ((mkRat (932869) 1000000), 1), ((mkRat (663867) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (632207) 1000000)), ((mkRat (201651) 500000), (mkRat (117689) 200000)), ((mkRat (5851) 8000), (mkRat (223193) 250000))]
theorem mmpm_node_rmmpmpStage0Cut12_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox11 mmpm_node_rmmpmpStage0CutData12 = some mmpm_node_rmmpmpStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData13 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmpmpStage0CutBox13 : Box := [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (112689) 250000)), ((mkRat (281947) 1000000), (mkRat (24121) 50000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (663867) 1000000), (mkRat (223193) 250000)), ((mkRat (201651) 500000), (mkRat (632207) 1000000)), ((mkRat (201651) 500000), (mkRat (117689) 200000)), ((mkRat (5851) 8000), (mkRat (223193) 250000))]
theorem mmpm_node_rmmpmpStage0Cut13_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox12 mmpm_node_rmmpmpStage0CutData13 = some mmpm_node_rmmpmpStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData14 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmpmpStage0CutBox14 : Box := [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (231537) 1000000), (mkRat (112689) 250000)), ((mkRat (281947) 1000000), (mkRat (24121) 50000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (201651) 500000), (mkRat (117689) 200000)), ((mkRat (5851) 8000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut14_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox13 mmpm_node_rmmpmpStage0CutData14 = some mmpm_node_rmmpmpStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData15 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rmmpmpStage0CutBox15 : Box := [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (344293) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (117689) 200000)), ((mkRat (5851) 8000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut15_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox14 mmpm_node_rmmpmpStage0CutData15 = some mmpm_node_rmmpmpStage0CutBox15 := by
  decide +kernel

def mmpm_node_rmmpmpStage0CutData16 : List Cut := (mmpm_node_rmmpmpStage0.coordinate.updates.drop 75).take 3
def mmpm_node_rmmpmpStage0CutBox16 : Box := [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage0Cut16_checked : fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0CutBox15 mmpm_node_rmmpmpStage0CutData16 = some mmpm_node_rmmpmpStage0CutBox16 := by
  decide +kernel

theorem mmpm_node_rmmpmpStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0.coordinate.updates = some mmpm_node_rmmpmpStage0.coordinate.final := by
  let chunks := mmpm_node_rmmpmpStage0CutData1 ++ (mmpm_node_rmmpmpStage0CutData2 ++ (mmpm_node_rmmpmpStage0CutData3 ++ (mmpm_node_rmmpmpStage0CutData4 ++ (mmpm_node_rmmpmpStage0CutData5 ++ (mmpm_node_rmmpmpStage0CutData6 ++ (mmpm_node_rmmpmpStage0CutData7 ++ (mmpm_node_rmmpmpStage0CutData8 ++ (mmpm_node_rmmpmpStage0CutData9 ++ (mmpm_node_rmmpmpStage0CutData10 ++ (mmpm_node_rmmpmpStage0CutData11 ++ (mmpm_node_rmmpmpStage0CutData12 ++ (mmpm_node_rmmpmpStage0CutData13 ++ (mmpm_node_rmmpmpStage0CutData14 ++ (mmpm_node_rmmpmpStage0CutData15 ++ (mmpm_node_rmmpmpStage0CutData16)))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmpmpStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpmpStage0CutBox16 = mmpm_node_rmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0Input updates = some mmpm_node_rmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut14_checked (fastRefineBox_compose mmpm_node_rmmpmpStage0Cut15_checked (mmpm_node_rmmpmpStage0Cut16_checked)))))))))))))))))

theorem mmpm_node_rmmpmpStage0Coordinate_checked :
    mmpm_node_rmmpmpStage0.coordinate.check .mmpm mmpm_node_rmmpmpStage0Input mmpm_node_rmmpmpStage0Facts4 mmpm_node_rmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpmpStage0Factors_checked mmpm_node_rmmpmpStage0Cuts_checked

theorem mmpm_node_rmmpmpStage0_checked : mmpm_node_rmmpmpStage0.check .mmpm mmpm_node_rmmpmpStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpmpStage0Signs_checked mmpm_node_rmmpmpStage0Area_checked (mmpm_node_rmmpmpStage0Records_eq ▸ mmpm_node_rmmpmpStage0Coordinate_checked)

def mmpm_node_rmmpmpStage1Input : Box := [((mkRat (94657) 200000), (mkRat (343603) 500000)), ((mkRat (465411) 1000000), (mkRat (343603) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]

def mmpm_node_rmmpmpStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpmpStage1SignData1 : List SignStep := (mmpm_node_rmmpmpStage1.signs.drop 0).take 8
def mmpm_node_rmmpmpStage1Facts1 : List SFact := mmpm_node_rmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage1Facts0
theorem mmpm_node_rmmpmpStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts0 mmpm_node_rmmpmpStage1SignData1 = some mmpm_node_rmmpmpStage1Facts1 := by
  decide +kernel

def mmpm_node_rmmpmpStage1SignData2 : List SignStep := (mmpm_node_rmmpmpStage1.signs.drop 8).take 8
def mmpm_node_rmmpmpStage1Facts2 : List SFact := mmpm_node_rmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage1Facts1
theorem mmpm_node_rmmpmpStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts1 mmpm_node_rmmpmpStage1SignData2 = some mmpm_node_rmmpmpStage1Facts2 := by
  decide +kernel

def mmpm_node_rmmpmpStage1SignData3 : List SignStep := (mmpm_node_rmmpmpStage1.signs.drop 16).take 8
def mmpm_node_rmmpmpStage1Facts3 : List SFact := mmpm_node_rmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage1Facts2
theorem mmpm_node_rmmpmpStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts2 mmpm_node_rmmpmpStage1SignData3 = some mmpm_node_rmmpmpStage1Facts3 := by
  decide +kernel

def mmpm_node_rmmpmpStage1SignData4 : List SignStep := (mmpm_node_rmmpmpStage1.signs.drop 24).take 8
def mmpm_node_rmmpmpStage1Facts4 : List SFact := mmpm_node_rmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpStage1Facts3
theorem mmpm_node_rmmpmpStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts3 mmpm_node_rmmpmpStage1SignData4 = some mmpm_node_rmmpmpStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts0 mmpm_node_rmmpmpStage1.signs = some mmpm_node_rmmpmpStage1Facts4 := by
  let chunks := mmpm_node_rmmpmpStage1SignData1 ++ (mmpm_node_rmmpmpStage1SignData2 ++ (mmpm_node_rmmpmpStage1SignData3 ++ (mmpm_node_rmmpmpStage1SignData4)))
  have hSteps : chunks = mmpm_node_rmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts0 steps = some mmpm_node_rmmpmpStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmpmpStage1Signs1_checked (replaySigns_compose mmpm_node_rmmpmpStage1Signs2_checked (replaySigns_compose mmpm_node_rmmpmpStage1Signs3_checked (mmpm_node_rmmpmpStage1Signs4_checked))))

theorem mmpm_node_rmmpmpStage1Seeds0_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds1_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds2_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds3_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds4_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds5_checked :
    (listSlice mmpm_node_rmmpmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Seeds_checked : mmpm_node_rmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage1Seeds0_checked, mmpm_node_rmmpmpStage1Seeds1_checked, mmpm_node_rmmpmpStage1Seeds2_checked, mmpm_node_rmmpmpStage1Seeds3_checked, mmpm_node_rmmpmpStage1Seeds4_checked, mmpm_node_rmmpmpStage1Seeds5_checked]

def mmpm_node_rmmpmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (465411) 1000000))⟩,
    ⟨27, true, ((mkRat (17451516267) 40000000000))⟩,
    ⟨34, true, ((mkRat (240235200511) 250000000000))⟩,
    ⟨37, true, ((mkRat (739791) 1000000))⟩,
    ⟨39, true, ((mkRat (319622577959) 500000000000))⟩,
    ⟨47, true, ((mkRat (739791) 1000000))⟩,
    ⟨48, true, ((mkRat (271470110783) 500000000000))⟩,
    ⟨49, true, ((mkRat (115012402657) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (133688974781) 1000000000000))⟩,
    ⟨247, true, ((mkRat (7091560321) 10000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (343603) 500000))⟩,
    ⟨14, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨17, false, ((mkRat (343603) 500000))⟩,
    ⟨23, false, ((mkRat (33953817651) 250000000000))⟩,
    ⟨34, false, ((mkRat (981759066519) 1000000000000))⟩,
    ⟨36, false, ((mkRat (44092787199) 100000000000))⟩,
    ⟨37, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨39, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨47, false, ((mkRat (34935692677) 40000000000))⟩,
    ⟨48, false, ((mkRat (837589806869) 1000000000000))⟩,
    ⟨79, false, ((mkRat (20460041727) 40000000000))⟩,
    ⟨123, false, ((mkRat (114838451477) 250000000000))⟩,
    ⟨137, false, ((mkRat (864941) 1000000))⟩,
    ⟨146, false, ((mkRat (251066492983) 1000000000000))⟩,
    ⟨147, false, ((mkRat (23201435787) 50000000000))⟩,
    ⟨234, false, ((mkRat (18746180849) 31250000000))⟩,
    ⟨247, false, ((mkRat (864941) 1000000))⟩,
    ⟨347, false, ((mkRat (748122933481) 1000000000000))⟩,
    ⟨349, false, ((mkRat (296409226113) 1000000000000))⟩,
    ⟨379, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨478, false, ((mkRat (513421193131) 1000000000000))⟩,
    ⟨479, false, ((mkRat (42396812997) 200000000000))⟩,
    ⟨123, true, ((mkRat (39961) 125000))⟩,
    ⟨236, false, ((mkRat (136677) 500000))⟩,
    ⟨36, true, ((mkRat (250733) 1000000))⟩,
    ⟨79, true, ((mkRat (18179) 62500))⟩,
    ⟨348, true, ((mkRat (28511) 200000))⟩,
    ⟨134, true, ((mkRat (5951) 15625))⟩,
    ⟨349, true, ((mkRat (29169) 200000))⟩,
    ⟨49, true, ((mkRat (232351) 1000000))⟩,
    ⟨149, true, ((mkRat (12717) 125000))⟩,
    ⟨349, true, ((mkRat (151531) 1000000))⟩,
    ⟨379, true, ((mkRat (61979) 200000))⟩,
    ⟨789, true, ((mkRat (12641) 100000))⟩,
    ⟨46, true, ((mkRat (41591) 200000))⟩,
    ⟨139, true, ((mkRat (323979) 1000000))⟩,
    ⟨236, true, ((mkRat (202423) 1000000))⟩,
    ⟨679, true, ((mkRat (179177) 1000000))⟩,
    ⟨16, true, ((mkRat (82143) 500000))⟩,
    ⟨47, true, ((mkRat (195387) 250000))⟩,
    ⟨37, true, ((mkRat (195387) 250000))⟩,
    ⟨49, true, ((mkRat (274881) 1000000))⟩,
    ⟨79, false, ((mkRat (63189) 125000))⟩,
    ⟨79, true, ((mkRat (365177) 1000000))⟩,
    ⟨123, true, ((mkRat (388423) 1000000))⟩,
    ⟨147, true, ((mkRat (35967) 125000))⟩,
    ⟨379, false, ((mkRat (62949) 125000))⟩,
    ⟨379, true, ((mkRat (31241) 100000))⟩,
    ⟨478, true, ((mkRat (31241) 100000))⟩,
    ⟨467, true, ((mkRat (225843) 500000))⟩,
    ⟨679, true, ((mkRat (91143) 500000))⟩,
    ⟨36, true, ((mkRat (288409) 1000000))⟩,
    ⟨146, false, ((mkRat (244879) 1000000))⟩,
    ⟨279, true, ((mkRat (85741) 250000))⟩,
    ⟨349, false, ((mkRat (12667) 50000))⟩,
    ⟨379, true, ((mkRat (37339) 100000))⟩,
    ⟨789, true, ((mkRat (5621) 40000))⟩,
    ⟨146, true, ((mkRat (130433) 1000000))⟩,
    ⟨679, true, ((mkRat (100187) 500000))⟩,
    ⟨149, true, ((mkRat (52813) 500000))⟩,
    ⟨348, true, ((mkRat (156147) 1000000))⟩,
    ⟨478, false, ((mkRat (102191) 200000))⟩,
    ⟨349, true, ((mkRat (154737) 1000000))⟩,
    ⟨13, true, ((mkRat (109139) 200000))⟩,
    ⟨79, true, ((mkRat (193187) 500000))⟩,
    ⟨147, true, ((mkRat (145813) 500000))⟩,
    ⟨379, false, ((mkRat (250193) 500000))⟩,
    ⟨27, true, ((mkRat (444533) 1000000))⟩,
    ⟨237, true, ((mkRat (54161) 200000))⟩,
    ⟨38, true, ((mkRat (282579) 1000000))⟩,
    ⟨348, true, ((mkRat (158899) 1000000))⟩,
    ⟨234, true, ((mkRat (215451) 500000))⟩,
    ⟨134, true, ((mkRat (98689) 250000))⟩,
    ⟨49, true, ((mkRat (140553) 500000))⟩,
    ⟨349, true, ((mkRat (20003) 125000))⟩,
    ⟨149, true, ((mkRat (111451) 1000000))⟩,
    ⟨379, true, ((mkRat (195117) 500000))⟩,
    ⟨789, true, ((mkRat (177393) 1000000))⟩,
    ⟨46, true, ((mkRat (26541) 125000))⟩,
    ⟨236, true, ((mkRat (218491) 1000000))⟩,
    ⟨17, true, ((mkRat (549283) 1000000))⟩,
    ⟨346, true, ((mkRat (307529) 1000000))⟩,
    ⟨16, true, ((mkRat (165687) 1000000))⟩,
    ⟨679, true, ((mkRat (25241) 125000))⟩,
    ⟨279, true, ((mkRat (181693) 500000))⟩,
    ⟨134, false, ((mkRat (14297) 25000))⟩,
    ⟨147, false, ((mkRat (18397) 40000))⟩,
    ⟨49, true, ((mkRat (141687) 500000))⟩,
    ⟨79, true, ((mkRat (48491) 125000))⟩,
    ⟨123, true, ((mkRat (404491) 1000000))⟩,
    ⟨147, true, ((mkRat (297451) 1000000))⟩,
    ⟨478, false, ((mkRat (15507) 31250))⟩,
    ⟨379, false, ((mkRat (495099) 1000000))⟩,
    ⟨478, true, ((mkRat (363393) 1000000))⟩,
    ⟨467, true, ((mkRat (458573) 1000000))⟩,
    ⟨36, true, ((mkRat (146161) 500000))⟩,
    ⟨146, false, ((mkRat (240779) 1000000))⟩,
    ⟨349, false, ((mkRat (58463) 250000))⟩,
    ⟨379, true, ((mkRat (97867) 250000))⟩,
    ⟨679, true, ((mkRat (208169) 1000000))⟩,
    ⟨48, false, ((mkRat (836699) 1000000))⟩,
    ⟨39, false, ((mkRat (104567) 125000))⟩,
    ⟨149, true, ((mkRat (112697) 1000000))⟩,
    ⟨348, true, ((mkRat (8021) 50000))⟩,
    ⟨349, true, ((mkRat (160131) 1000000))⟩,
    ⟨13, true, ((mkRat (551009) 1000000))⟩,
    ⟨79, true, ((mkRat (394169) 1000000))⟩,
    ⟨147, true, ((mkRat (298697) 1000000))⟩,
    ⟨379, false, ((mkRat (30937) 62500))⟩,
    ⟨237, true, ((mkRat (289079) 1000000))⟩,
    ⟨38, true, ((mkRat (143521) 500000))⟩,
    ⟨348, true, ((mkRat (10111) 62500))⟩,
    ⟨234, true, ((mkRat (114121) 250000))⟩,
    ⟨134, true, ((mkRat (50317) 125000))⟩,
    ⟨147, false, ((mkRat (452613) 1000000))⟩,
    ⟨49, true, ((mkRat (286741) 1000000))⟩,
    ⟨349, true, ((mkRat (162251) 1000000))⟩,
    ⟨149, true, ((mkRat (5741) 50000))⟩,
    ⟨379, true, ((mkRat (99107) 250000))⟩,
    ⟨789, true, ((mkRat (194639) 1000000))⟩,
    ⟨46, true, ((mkRat (43159) 200000))⟩,
    ⟨236, true, ((mkRat (110333) 500000))⟩,
    ⟨16, true, ((mkRat (20827) 125000))⟩,
    ⟨279, true, ((mkRat (190007) 500000))⟩,
    ⟨89, true, ((mkRat (444317) 1000000))⟩,
    ⟨134, false, ((mkRat (283283) 500000))⟩,
    ⟨49, false, ((mkRat (24139) 62500))⟩,
    ⟨123, true, ((mkRat (203333) 500000))⟩,
    ⟨147, true, ((mkRat (15041) 50000))⟩,
    ⟨379, false, ((mkRat (61609) 125000))⟩,
    ⟨478, true, ((mkRat (380639) 1000000))⟩,
    ⟨467, true, ((mkRat (92241) 200000))⟩,
    ⟨36, true, ((mkRat (4616) 15625))⟩,
    ⟨146, false, ((mkRat (23713) 100000))⟩,
    ⟨467, true, ((mkRat (463093) 1000000))⟩,
    ⟨679, true, ((mkRat (212539) 1000000))⟩,
    ⟨38, true, ((mkRat (288459) 1000000))⟩,
    ⟨48, false, ((mkRat (418141) 500000))⟩,
    ⟨39, false, ((mkRat (418107) 500000))⟩,
    ⟨49, true, ((mkRat (57791) 200000))⟩,
    ⟨149, true, ((mkRat (1441) 12500))⟩,
    ⟨13, true, ((mkRat (3469) 6250))⟩,
    ⟨79, true, ((mkRat (398539) 1000000))⟩,
    ⟨147, true, ((mkRat (1883) 6250))⟩,
    ⟨237, true, ((mkRat (9111) 31250))⟩,
    ⟨348, true, ((mkRat (162841) 1000000))⟩,
    ⟨234, true, ((mkRat (461981) 1000000))⟩,
    ⟨134, true, ((mkRat (202689) 500000))⟩,
    ⟨147, false, ((mkRat (447783) 1000000))⟩,
    ⟨349, true, ((mkRat (20391) 125000))⟩,
    ⟨149, true, ((mkRat (116087) 1000000))⟩,
    ⟨379, true, ((mkRat (3999) 10000))⟩,
    ⟨789, true, ((mkRat (202953) 1000000))⟩,
    ⟨46, true, ((mkRat (108737) 500000))⟩,
    ⟨236, true, ((mkRat (1381) 6250))⟩,
    ⟨16, true, ((mkRat (83721) 500000))⟩,
    ⟨279, true, ((mkRat (385923) 1000000))⟩,
    ⟨89, true, ((mkRat (454997) 1000000))⟩,
    ⟨134, false, ((mkRat (112507) 200000))⟩,
    ⟨49, false, ((mkRat (190927) 500000))⟩,
    ⟨123, true, ((mkRat (5087) 12500))⟩,
    ⟨147, true, ((mkRat (302087) 1000000))⟩,
    ⟨379, false, ((mkRat (98399) 200000))⟩,
    ⟨478, true, ((mkRat (388953) 1000000))⟩,
    ⟨36, true, ((mkRat (296927) 1000000))⟩,
    ⟨146, false, ((mkRat (23469) 100000))⟩,
    ⟨467, true, ((mkRat (463847) 1000000))⟩,
    ⟨679, true, ((mkRat (214439) 1000000))⟩,
    ⟨38, true, ((mkRat (72393) 250000))⟩,
    ⟨48, false, ((mkRat (26129) 31250))⟩,
    ⟨39, false, ((mkRat (836087) 1000000))⟩,
    ⟨49, true, ((mkRat (289871) 1000000))⟩,
    ⟨149, true, ((mkRat (58131) 500000))⟩,
    ⟨13, true, ((mkRat (557369) 1000000))⟩,
    ⟨79, true, ((mkRat (400439) 1000000))⟩,
    ⟨147, true, ((mkRat (151131) 500000))⟩,
    ⟨237, true, ((mkRat (291887) 1000000))⟩,
    ⟨348, true, ((mkRat (32677) 200000))⟩,
    ⟨234, true, ((mkRat (463331) 1000000))⟩,
    ⟨134, true, ((mkRat (203229) 500000))⟩,
    ⟨147, false, ((mkRat (444119) 1000000))⟩,
    ⟨349, true, ((mkRat (6541) 40000))⟩,
    ⟨149, true, ((mkRat (23319) 200000))⟩,
    ⟨379, true, ((mkRat (40141) 100000))⟩,
    ⟨789, true, ((mkRat (10417) 50000))⟩,
    ⟨46, true, ((mkRat (218221) 1000000))⟩,
    ⟨236, true, ((mkRat (221) 1000))⟩,
    ⟨16, true, ((mkRat (83997) 500000))⟩,
    ⟨279, true, ((mkRat (97021) 250000))⟩,
    ⟨89, true, ((mkRat (115479) 250000))⟩,
    ⟨134, false, ((mkRat (280103) 500000))⟩,
    ⟨47, true, ((mkRat (78331) 100000))⟩,
    ⟨49, false, ((mkRat (189977) 500000))⟩,
    ⟨123, true, ((mkRat (407) 1000))⟩,
    ⟨147, true, ((mkRat (60519) 200000))⟩,
    ⟨237, true, ((mkRat (29239) 100000))⟩,
    ⟨379, false, ((mkRat (245799) 500000))⟩,
    ⟨478, true, ((mkRat (19717) 50000))⟩,
    ⟨36, true, ((mkRat (59519) 200000))⟩,
    ⟨146, false, ((mkRat (233093) 1000000))⟩,
    ⟨467, true, ((mkRat (464149) 1000000))⟩,
    ⟨679, true, ((mkRat (107591) 500000))⟩,
    ⟨38, true, ((mkRat (14507) 50000))⟩,
    ⟨48, false, ((mkRat (836049) 1000000))⟩,
    ⟨39, false, ((mkRat (836029) 1000000))⟩,
    ⟨49, true, ((mkRat (290671) 1000000))⟩,
    ⟨149, true, ((mkRat (29167) 250000))⟩,
    ⟨13, true, ((mkRat (558589) 1000000))⟩,
    ⟨47, true, ((mkRat (78411) 100000))⟩,
    ⟨79, true, ((mkRat (200591) 500000))⟩,
    ⟨147, true, ((mkRat (75667) 250000))⟩,
    ⟨27, true, ((mkRat (55597) 125000))⟩,
    ⟨348, true, ((mkRat (32729) 200000))⟩,
    ⟨234, true, ((mkRat (115991) 250000))⟩,
    ⟨134, true, ((mkRat (81381) 200000))⟩,
    ⟨147, false, ((mkRat (221001) 500000))⟩,
    ⟨49, true, ((mkRat (145423) 500000))⟩,
    ⟨349, true, ((mkRat (163821) 1000000))⟩,
    ⟨149, true, ((mkRat (116859) 1000000))⟩,
    ⟨379, true, ((mkRat (201) 500))⟩,
    ⟨789, true, ((mkRat (211257) 1000000))⟩,
    ⟨46, true, ((mkRat (10929) 50000))⟩,
    ⟨236, true, ((mkRat (110519) 500000))⟩,
    ⟨16, true, ((mkRat (42089) 250000))⟩,
    ⟨279, true, ((mkRat (388973) 1000000))⟩,
    ⟨89, true, ((mkRat (465981) 1000000))⟩,
    ⟨134, false, ((mkRat (279493) 500000))⟩,
    ⟨39, true, ((mkRat (744807) 1000000))⟩,
    ⟨47, true, ((mkRat (196257) 250000))⟩,
    ⟨49, false, ((mkRat (379211) 1000000))⟩,
    ⟨123, true, ((mkRat (203519) 500000))⟩,
    ⟨147, true, ((mkRat (302859) 1000000))⟩,
    ⟨237, true, ((mkRat (293023) 1000000))⟩,
    ⟨379, false, ((mkRat (245651) 500000))⟩,
    ⟨478, true, ((mkRat (397257) 1000000))⟩,
    ⟨36, true, ((mkRat (74479) 250000))⟩,
    ⟨146, false, ((mkRat (11611) 50000))⟩,
    ⟨467, true, ((mkRat (232153) 500000))⟩,
    ⟨679, true, ((mkRat (215481) 1000000))⟩,
    ⟨38, true, ((mkRat (72603) 250000))⟩,
    ⟨48, false, ((mkRat (209003) 250000))⟩,
    ⟨39, false, ((mkRat (417993) 500000))⟩,
    ⟨49, true, ((mkRat (291357) 1000000))⟩,
    ⟨79, false, ((mkRat (476413) 1000000))⟩,
    ⟨149, true, ((mkRat (116901) 1000000))⟩,
    ⟨13, true, ((mkRat (69909) 125000))⟩,
    ⟨47, true, ((mkRat (785539) 1000000))⟩,
    ⟨79, true, ((mkRat (401481) 1000000))⟩,
    ⟨147, true, ((mkRat (302901) 1000000))⟩,
    ⟨27, true, ((mkRat (444911) 1000000))⟩,
    ⟨36, true, ((mkRat (297957) 1000000))⟩,
    ⟨348, true, ((mkRat (16381) 100000))⟩,
    ⟨234, true, ((mkRat (116111) 250000))⟩,
    ⟨134, true, ((mkRat (407161) 1000000))⟩,
    ⟨147, false, ((mkRat (220447) 500000))⟩,
    ⟨49, true, ((mkRat (291469) 1000000))⟩,
    ⟨349, true, ((mkRat (20501) 125000))⟩,
    ⟨149, true, ((mkRat (58509) 500000))⟩,
    ⟨379, true, ((mkRat (201119) 500000))⟩,
    ⟨789, true, ((mkRat (212741) 1000000))⟩,
    ⟨46, true, ((mkRat (3419) 15625))⟩,
    ⟨236, true, ((mkRat (110531) 500000))⟩,
    ⟨16, true, ((mkRat (168553) 1000000))⟩,
    ⟨279, true, ((mkRat (389423) 1000000))⟩,
    ⟨89, true, ((mkRat (93613) 200000))⟩,
    ⟨134, false, ((mkRat (558303) 1000000))⟩,
    ⟨39, true, ((mkRat (745737) 1000000))⟩,
    ⟨47, true, ((mkRat (15719) 20000))⟩,
    ⟨49, false, ((mkRat (11841) 31250))⟩,
    ⟨123, true, ((mkRat (203531) 500000))⟩,
    ⟨147, true, ((mkRat (151509) 500000))⟩,
    ⟨237, true, ((mkRat (293503) 1000000))⟩,
    ⟨379, false, ((mkRat (98223) 200000))⟩,
    ⟨478, true, ((mkRat (398741) 1000000))⟩,
    ⟨146, false, ((mkRat (57941) 250000))⟩,
    ⟨36, true, ((mkRat (298139) 1000000))⟩,
    ⟨679, true, ((mkRat (215621) 1000000))⟩,
    ⟨38, true, ((mkRat (36323) 125000))⟩,
    ⟨48, false, ((mkRat (208997) 250000))⟩,
    ⟨39, false, ((mkRat (835959) 1000000))⟩,
    ⟨49, true, ((mkRat (72939) 250000))⟩,
    ⟨79, false, ((mkRat (95239) 200000))⟩,
    ⟨149, true, ((mkRat (29261) 250000))⟩,
    ⟨13, true, ((mkRat (139923) 250000))⟩,
    ⟨47, true, ((mkRat (786237) 1000000))⟩,
    ⟨79, true, ((mkRat (401621) 1000000))⟩,
    ⟨147, true, ((mkRat (75761) 250000))⟩,
    ⟨27, true, ((mkRat (444977) 1000000))⟩,
    ⟨36, true, ((mkRat (11931) 40000))⟩,
    ⟨348, true, ((mkRat (81957) 500000))⟩,
    ⟨234, true, ((mkRat (58097) 125000))⟩,
    ⟨134, true, ((mkRat (407319) 1000000))⟩,
    ⟨147, false, ((mkRat (440273) 1000000))⟩,
    ⟨49, true, ((mkRat (291819) 1000000))⟩,
    ⟨349, true, ((mkRat (82059) 500000))⟩,
    ⟨149, true, ((mkRat (117113) 1000000))⟩,
    ⟨379, true, ((mkRat (402349) 1000000))⟩,
    ⟨789, true, ((mkRat (42691) 200000))⟩,
    ⟨46, true, ((mkRat (10949) 50000))⟩,
    ⟨236, true, ((mkRat (110537) 500000))⟩,
    ⟨16, true, ((mkRat (168657) 1000000))⟩,
    ⟨279, true, ((mkRat (194839) 500000))⟩,
    ⟨89, true, ((mkRat (469069) 1000000))⟩,
    ⟨134, false, ((mkRat (557883) 1000000))⟩,
    ⟨39, true, ((mkRat (373073) 500000))⟩,
    ⟨47, true, ((mkRat (19661) 25000))⟩,
    ⟨49, false, ((mkRat (94693) 250000))⟩,
    ⟨123, true, ((mkRat (203537) 500000))⟩,
    ⟨147, true, ((mkRat (303113) 1000000))⟩,
    ⟨237, true, ((mkRat (58767) 200000))⟩,
    ⟨379, false, ((mkRat (98201) 200000))⟩,
    ⟨478, true, ((mkRat (79891) 200000))⟩,
    ⟨467, true, ((mkRat (92891) 200000))⟩,
    ⟨146, false, ((mkRat (231487) 1000000))⟩,
    ⟨679, true, ((mkRat (43139) 200000))⟩,
    ⟨38, true, ((mkRat (290693) 1000000))⟩,
    ⟨48, false, ((mkRat (835973) 1000000))⟩,
    ⟨39, false, ((mkRat (835943) 1000000))⟩,
    ⟨49, true, ((mkRat (291979) 1000000))⟩,
    ⟨79, false, ((mkRat (476067) 1000000))⟩,
    ⟨149, true, ((mkRat (117129) 1000000))⟩,
    ⟨47, true, ((mkRat (3933) 5000))⟩,
    ⟨79, true, ((mkRat (80339) 200000))⟩,
    ⟨147, true, ((mkRat (303129) 1000000))⟩,
    ⟨27, true, ((mkRat (111253) 250000))⟩,
    ⟨36, true, ((mkRat (74609) 250000))⟩,
    ⟨348, true, ((mkRat (163977) 1000000))⟩,
    ⟨234, true, ((mkRat (92999) 200000))⟩,
    ⟨134, true, ((mkRat (101853) 250000))⟩,
    ⟨147, false, ((mkRat (439891) 1000000))⟩,
    ⟨49, true, ((mkRat (146007) 500000))⟩,
    ⟨349, true, ((mkRat (164181) 1000000))⟩,
    ⟨149, true, ((mkRat (117169) 1000000))⟩,
    ⟨379, true, ((mkRat (50301) 125000))⟩,
    ⟨789, true, ((mkRat (106899) 500000))⟩,
    ⟨46, true, ((mkRat (219071) 1000000))⟩,
    ⟨236, true, ((mkRat (5527) 25000))⟩,
    ⟨16, true, ((mkRat (168719) 1000000))⟩,
    ⟨279, true, ((mkRat (389831) 1000000))⟩,
    ⟨89, true, ((mkRat (93911) 200000))⟩,
    ⟨39, true, ((mkRat (746349) 1000000))⟩,
    ⟨47, true, ((mkRat (786709) 1000000))⟩,
    ⟨49, false, ((mkRat (189349) 500000))⟩,
    ⟨123, true, ((mkRat (10177) 25000))⟩,
    ⟨147, true, ((mkRat (303169) 1000000))⟩,
    ⟨237, true, ((mkRat (147027) 500000))⟩,
    ⟨478, true, ((mkRat (199899) 500000))⟩,
    ⟨467, true, ((mkRat (464561) 1000000))⟩,
    ⟨146, false, ((mkRat (14457) 62500))⟩,
    ⟨146, true, ((mkRat (69389) 500000))⟩,
    ⟨679, true, ((mkRat (107869) 500000))⟩,
    ⟨38, true, ((mkRat (145379) 500000))⟩,
    ⟨48, false, ((mkRat (208991) 250000))⟩,
    ⟨39, false, ((mkRat (417967) 500000))⟩,
    ⟨49, true, ((mkRat (36513) 125000))⟩,
    ⟨79, false, ((mkRat (475993) 1000000))⟩,
    ⟨149, true, ((mkRat (58589) 500000))⟩,
    ⟨47, true, ((mkRat (786799) 1000000))⟩,
    ⟨79, true, ((mkRat (200869) 500000))⟩,
    ⟨147, true, ((mkRat (151589) 500000))⟩,
    ⟨27, true, ((mkRat (445031) 1000000))⟩,
    ⟨36, true, ((mkRat (149261) 500000))⟩,
    ⟨348, true, ((mkRat (164013) 1000000))⟩,
    ⟨234, true, ((mkRat (93027) 200000))⟩,
    ⟨134, true, ((mkRat (203733) 500000))⟩,
    ⟨49, true, ((mkRat (73031) 250000))⟩,
    ⟨479, false, ((mkRat (160401) 1000000))⟩,
    ⟨349, true, ((mkRat (164217) 1000000))⟩,
    ⟨149, true, ((mkRat (117201) 1000000))⟩,
    ⟨379, true, ((mkRat (201221) 500000))⟩,
    ⟨789, true, ((mkRat (21397) 100000))⟩,
    ⟨236, true, ((mkRat (55271) 250000))⟩,
    ⟨16, true, ((mkRat (168759) 1000000))⟩,
    ⟨167, true, ((mkRat (304303) 1000000))⟩,
    ⟨13, true, ((mkRat (560281) 1000000))⟩,
    ⟨17, true, ((mkRat (283031) 500000))⟩,
    ⟨24, false, ((mkRat (16311) 25000))⟩,
    ⟨47, true, ((mkRat (393431) 500000))⟩,
    ⟨123, true, ((mkRat (101771) 250000))⟩,
    ⟨147, true, ((mkRat (303201) 1000000))⟩,
    ⟨379, false, ((mkRat (245453) 500000))⟩,
    ⟨378, false, ((mkRat (2874) 15625))⟩,
    ⟨478, true, ((mkRat (39997) 100000))⟩,
    ⟨467, true, ((mkRat (29039) 62500))⟩]
theorem mmpm_node_rmmpmpStage1Records_eq : mmpm_node_rmmpmpStage1Records = mmpm_node_rmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmpmpStage1Area0_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area1_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area2_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area3_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area4_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area5_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area6_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area7_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area8_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area9_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area10_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area11_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area12_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area13_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area14_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area15_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area16_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area17_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area18_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area19_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area20_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area21_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area22_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area23_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area24_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area25_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area26_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area27_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area28_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area29_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area30_checked :
    mmpm_node_rmmpmpStage1.area.checkSlice .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records (360,2) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Area_checked :
    mmpm_node_rmmpmpStage1.area.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 2)] mmpm_node_rmmpmpStage1Records_eq (by decide +kernel) mmpm_node_rmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage1Area0_checked, mmpm_node_rmmpmpStage1Area1_checked, mmpm_node_rmmpmpStage1Area2_checked, mmpm_node_rmmpmpStage1Area3_checked, mmpm_node_rmmpmpStage1Area4_checked, mmpm_node_rmmpmpStage1Area5_checked, mmpm_node_rmmpmpStage1Area6_checked, mmpm_node_rmmpmpStage1Area7_checked, mmpm_node_rmmpmpStage1Area8_checked, mmpm_node_rmmpmpStage1Area9_checked, mmpm_node_rmmpmpStage1Area10_checked, mmpm_node_rmmpmpStage1Area11_checked, mmpm_node_rmmpmpStage1Area12_checked, mmpm_node_rmmpmpStage1Area13_checked, mmpm_node_rmmpmpStage1Area14_checked, mmpm_node_rmmpmpStage1Area15_checked, mmpm_node_rmmpmpStage1Area16_checked, mmpm_node_rmmpmpStage1Area17_checked, mmpm_node_rmmpmpStage1Area18_checked, mmpm_node_rmmpmpStage1Area19_checked, mmpm_node_rmmpmpStage1Area20_checked, mmpm_node_rmmpmpStage1Area21_checked, mmpm_node_rmmpmpStage1Area22_checked, mmpm_node_rmmpmpStage1Area23_checked, mmpm_node_rmmpmpStage1Area24_checked, mmpm_node_rmmpmpStage1Area25_checked, mmpm_node_rmmpmpStage1Area26_checked, mmpm_node_rmmpmpStage1Area27_checked, mmpm_node_rmmpmpStage1Area28_checked, mmpm_node_rmmpmpStage1Area29_checked, mmpm_node_rmmpmpStage1Area30_checked]

theorem mmpm_node_rmmpmpStage1Factors0_checked :
    (listSlice mmpm_node_rmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Factors1_checked :
    (listSlice mmpm_node_rmmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Factors2_checked :
    (listSlice mmpm_node_rmmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Factors3_checked :
    (listSlice mmpm_node_rmmpmpStage1.coordinate.factors (24,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Factors_checked : mmpm_node_rmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmpmpStage1Factors0_checked, mmpm_node_rmmpmpStage1Factors1_checked, mmpm_node_rmmpmpStage1Factors2_checked, mmpm_node_rmmpmpStage1Factors3_checked]

def mmpm_node_rmmpmpStage1CutData1 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rmmpmpStage1CutBox1 : Box := [((mkRat (283031) 500000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (16311) 25000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (135059) 1000000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut1_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1CutData1 = some mmpm_node_rmmpmpStage1CutBox1 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData2 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rmmpmpStage1CutBox2 : Box := [((mkRat (118649) 200000), (mkRat (343603) 500000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98817) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24539) 100000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (37497) 40000), 1), ((mkRat (37497) 40000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut2_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox1 mmpm_node_rmmpmpStage1CutData2 = some mmpm_node_rmmpmpStage1CutBox2 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData3 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rmmpmpStage1CutBox3 : Box := [((mkRat (118649) 200000), (mkRat (659057) 1000000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (50259) 200000), (mkRat (83083) 200000)), ((mkRat (9689) 31250), (mkRat (47407) 100000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (667687) 1000000), (mkRat (892479) 1000000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut3_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox2 mmpm_node_rmmpmpStage1CutData3 = some mmpm_node_rmmpmpStage1CutBox3 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData4 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rmmpmpStage1CutBox4 : Box := [((mkRat (118649) 200000), (mkRat (659057) 1000000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (256061) 1000000), (mkRat (83083) 200000)), ((mkRat (335837) 1000000), (mkRat (231329) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (357639) 500000), (mkRat (178489) 200000)), ((mkRat (406409) 1000000), (mkRat (631201) 1000000)), ((mkRat (406409) 1000000), (mkRat (585273) 1000000)), ((mkRat (150983) 200000), (mkRat (892479) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut4_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox3 mmpm_node_rmmpmpStage1CutData4 = some mmpm_node_rmmpmpStage1CutBox4 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData5 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rmmpmpStage1CutBox5 : Box := [((mkRat (118649) 200000), (mkRat (659057) 1000000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (256061) 1000000), (mkRat (83083) 200000)), ((mkRat (335837) 1000000), (mkRat (231329) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (787581) 1000000), (mkRat (178489) 200000)), ((mkRat (432567) 1000000), (mkRat (537431) 1000000)), ((mkRat (406409) 1000000), (mkRat (133643) 250000)), ((mkRat (150983) 200000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut5_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox4 mmpm_node_rmmpmpStage1CutData5 = some mmpm_node_rmmpmpStage1CutBox5 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData6 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rmmpmpStage1CutBox6 : Box := [((mkRat (118649) 200000), (mkRat (659057) 1000000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (256061) 1000000), (mkRat (83083) 200000)), ((mkRat (335837) 1000000), (mkRat (231329) 500000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (31813) 40000), (mkRat (178489) 200000)), ((mkRat (432567) 1000000), (mkRat (537431) 1000000)), ((mkRat (432803) 1000000), (mkRat (133643) 250000)), ((mkRat (397629) 500000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut6_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox5 mmpm_node_rmmpmpStage1CutData6 = some mmpm_node_rmmpmpStage1CutBox6 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData7 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rmmpmpStage1CutBox7 : Box := [((mkRat (118649) 200000), (mkRat (659057) 1000000)), ((mkRat (235283) 500000), (mkRat (286089) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (13533) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66769) 250000), (mkRat (197057) 500000)), ((mkRat (335837) 1000000), (mkRat (88551) 200000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (31813) 40000), (mkRat (178489) 200000)), ((mkRat (432567) 1000000), (mkRat (537431) 1000000)), ((mkRat (432803) 1000000), (mkRat (523171) 1000000)), ((mkRat (835433) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut7_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox6 mmpm_node_rmmpmpStage1CutData7 = some mmpm_node_rmmpmpStage1CutBox7 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData8 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rmmpmpStage1CutBox8 : Box := [((mkRat (593919) 1000000), (mkRat (659057) 1000000)), ((mkRat (471167) 1000000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (98691) 500000)), ((mkRat (14111) 100000), (mkRat (98691) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66769) 250000), (mkRat (197057) 500000)), ((mkRat (335837) 1000000), (mkRat (88551) 200000)), ((mkRat (234487) 250000), 1), ((mkRat (234487) 250000), 1), ((mkRat (31813) 40000), (mkRat (178489) 200000)), ((mkRat (432567) 1000000), (mkRat (537431) 1000000)), ((mkRat (432803) 1000000), (mkRat (523171) 1000000)), ((mkRat (835433) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut8_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox7 mmpm_node_rmmpmpStage1CutData8 = some mmpm_node_rmmpmpStage1CutBox8 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData9 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rmmpmpStage1CutBox9 : Box := [((mkRat (593919) 1000000), (mkRat (651823) 1000000)), ((mkRat (471167) 1000000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (191981) 1000000)), ((mkRat (14111) 100000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (66769) 250000), (mkRat (197057) 500000)), ((mkRat (335837) 1000000), (mkRat (88551) 200000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (31813) 40000), (mkRat (178489) 200000)), ((mkRat (432567) 1000000), (mkRat (537431) 1000000)), ((mkRat (432803) 1000000), (mkRat (523171) 1000000)), ((mkRat (835433) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut9_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox8 mmpm_node_rmmpmpStage1CutData9 = some mmpm_node_rmmpmpStage1CutBox9 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData10 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 45).take 5
def mmpm_node_rmmpmpStage1CutBox10 : Box := [((mkRat (593919) 1000000), (mkRat (651823) 1000000)), ((mkRat (471167) 1000000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (191981) 1000000)), ((mkRat (14111) 100000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (69127) 250000), (mkRat (197057) 500000)), ((mkRat (347393) 1000000), (mkRat (88551) 200000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (814551) 1000000), (mkRat (888951) 1000000)), ((mkRat (432567) 1000000), (mkRat (267159) 500000)), ((mkRat (432803) 1000000), (mkRat (523171) 1000000)), ((mkRat (835433) 1000000), (mkRat (178489) 200000))]
theorem mmpm_node_rmmpmpStage1Cut10_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox9 mmpm_node_rmmpmpStage1CutData10 = some mmpm_node_rmmpmpStage1CutBox10 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData11 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 50).take 5
def mmpm_node_rmmpmpStage1CutBox11 : Box := [((mkRat (593919) 1000000), (mkRat (651823) 1000000)), ((mkRat (471167) 1000000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (191981) 1000000)), ((mkRat (14111) 100000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (69127) 250000), (mkRat (197057) 500000)), ((mkRat (347393) 1000000), (mkRat (88551) 200000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (814551) 1000000), (mkRat (888951) 1000000)), ((mkRat (230887) 500000), (mkRat (267159) 500000)), ((mkRat (449381) 1000000), (mkRat (129863) 250000)), ((mkRat (835433) 1000000), (mkRat (891721) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut11_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox10 mmpm_node_rmmpmpStage1CutData11 = some mmpm_node_rmmpmpStage1CutBox11 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData12 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 55).take 5
def mmpm_node_rmmpmpStage1CutBox12 : Box := [((mkRat (593919) 1000000), (mkRat (651823) 1000000)), ((mkRat (471167) 1000000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (191981) 1000000)), ((mkRat (14111) 100000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (69127) 250000), (mkRat (180183) 500000)), ((mkRat (180683) 500000), (mkRat (88551) 200000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (104257) 125000), (mkRat (888951) 1000000)), ((mkRat (116801) 250000), (mkRat (267159) 500000)), ((mkRat (449381) 1000000), (mkRat (129863) 250000)), ((mkRat (835719) 1000000), (mkRat (891721) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut12_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox11 mmpm_node_rmmpmpStage1CutData12 = some mmpm_node_rmmpmpStage1CutBox12 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData13 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 60).take 5
def mmpm_node_rmmpmpStage1CutBox13 : Box := [((mkRat (593919) 1000000), (mkRat (651823) 1000000)), ((mkRat (242211) 500000), (mkRat (545781) 1000000)), ((mkRat (20317) 125000), (mkRat (191981) 1000000)), ((mkRat (14111) 100000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143201) 500000), (mkRat (180183) 500000)), ((mkRat (180683) 500000), (mkRat (106781) 250000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (104257) 125000), (mkRat (888951) 1000000)), ((mkRat (116801) 250000), (mkRat (267159) 500000)), ((mkRat (449381) 1000000), (mkRat (504849) 1000000)), ((mkRat (214043) 250000), (mkRat (891721) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut13_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox12 mmpm_node_rmmpmpStage1CutData13 = some mmpm_node_rmmpmpStage1CutBox13 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData14 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 65).take 5
def mmpm_node_rmmpmpStage1CutBox14 : Box := [((mkRat (152297) 250000), (mkRat (651823) 1000000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (42827) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143201) 500000), (mkRat (180183) 500000)), ((mkRat (180683) 500000), (mkRat (106781) 250000)), ((mkRat (484901) 500000), 1), ((mkRat (194111) 200000), 1), ((mkRat (104257) 125000), (mkRat (888951) 1000000)), ((mkRat (116801) 250000), (mkRat (267159) 500000)), ((mkRat (449381) 1000000), (mkRat (504849) 1000000)), ((mkRat (214043) 250000), (mkRat (891721) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut14_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox13 mmpm_node_rmmpmpStage1CutData14 = some mmpm_node_rmmpmpStage1CutBox14 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData15 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 70).take 5
def mmpm_node_rmmpmpStage1CutBox15 : Box := [((mkRat (152297) 250000), (mkRat (649687) 1000000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (148719) 500000), (mkRat (180183) 500000)), ((mkRat (180683) 500000), (mkRat (106781) 250000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (104257) 125000), (mkRat (888951) 1000000)), ((mkRat (116801) 250000), (mkRat (267159) 500000)), ((mkRat (449381) 1000000), (mkRat (504849) 1000000)), ((mkRat (214043) 250000), (mkRat (891721) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut15_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox14 mmpm_node_rmmpmpStage1CutData15 = some mmpm_node_rmmpmpStage1CutBox15 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData16 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 75).take 5
def mmpm_node_rmmpmpStage1CutBox16 : Box := [((mkRat (152297) 250000), (mkRat (649687) 1000000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (148719) 500000), (mkRat (180183) 500000)), ((mkRat (180683) 500000), (mkRat (106781) 250000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (104257) 125000), (mkRat (887899) 1000000)), ((mkRat (235091) 500000), (mkRat (533467) 1000000)), ((mkRat (113181) 250000), (mkRat (504849) 1000000)), ((mkRat (214043) 250000), (mkRat (891523) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut16_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox15 mmpm_node_rmmpmpStage1CutData16 = some mmpm_node_rmmpmpStage1CutBox16 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData17 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 80).take 5
def mmpm_node_rmmpmpStage1CutBox17 : Box := [((mkRat (152297) 250000), (mkRat (649687) 1000000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (148719) 500000), (mkRat (340981) 1000000)), ((mkRat (180683) 500000), (mkRat (106781) 250000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (849771) 1000000), (mkRat (887899) 1000000)), ((mkRat (485011) 1000000), (mkRat (533467) 1000000)), ((mkRat (459763) 1000000), (mkRat (504849) 1000000)), ((mkRat (856973) 1000000), (mkRat (891523) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut17_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox16 mmpm_node_rmmpmpStage1CutData17 = some mmpm_node_rmmpmpStage1CutBox17 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData18 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 85).take 5
def mmpm_node_rmmpmpStage1CutBox18 : Box := [((mkRat (152297) 250000), (mkRat (64417) 100000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (151291) 500000), (mkRat (340981) 1000000)), ((mkRat (384457) 1000000), (mkRat (417747) 1000000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (849771) 1000000), (mkRat (887899) 1000000)), ((mkRat (485011) 1000000), (mkRat (533467) 1000000)), ((mkRat (459763) 1000000), (mkRat (504849) 1000000)), ((mkRat (54539) 62500), (mkRat (891523) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut18_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox17 mmpm_node_rmmpmpStage1CutData18 = some mmpm_node_rmmpmpStage1CutBox18 := by
  decide +kernel

def mmpm_node_rmmpmpStage1CutData19 : List Cut := (mmpm_node_rmmpmpStage1.coordinate.updates.drop 90).take 1
def mmpm_node_rmmpmpStage1CutBox19 : Box := [((mkRat (152297) 250000), (mkRat (64417) 100000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (151291) 500000), (mkRat (340981) 1000000)), ((mkRat (384457) 1000000), (mkRat (417747) 1000000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (849771) 1000000), (mkRat (887899) 1000000)), ((mkRat (485011) 1000000), (mkRat (533467) 1000000)), ((mkRat (459763) 1000000), (mkRat (124959) 250000)), ((mkRat (54539) 62500), (mkRat (891523) 1000000))]
theorem mmpm_node_rmmpmpStage1Cut19_checked : fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1CutBox18 mmpm_node_rmmpmpStage1CutData19 = some mmpm_node_rmmpmpStage1CutBox19 := by
  decide +kernel

theorem mmpm_node_rmmpmpStage1Cuts_checked :
    fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1.coordinate.updates = some mmpm_node_rmmpmpStage1.coordinate.final := by
  let chunks := mmpm_node_rmmpmpStage1CutData1 ++ (mmpm_node_rmmpmpStage1CutData2 ++ (mmpm_node_rmmpmpStage1CutData3 ++ (mmpm_node_rmmpmpStage1CutData4 ++ (mmpm_node_rmmpmpStage1CutData5 ++ (mmpm_node_rmmpmpStage1CutData6 ++ (mmpm_node_rmmpmpStage1CutData7 ++ (mmpm_node_rmmpmpStage1CutData8 ++ (mmpm_node_rmmpmpStage1CutData9 ++ (mmpm_node_rmmpmpStage1CutData10 ++ (mmpm_node_rmmpmpStage1CutData11 ++ (mmpm_node_rmmpmpStage1CutData12 ++ (mmpm_node_rmmpmpStage1CutData13 ++ (mmpm_node_rmmpmpStage1CutData14 ++ (mmpm_node_rmmpmpStage1CutData15 ++ (mmpm_node_rmmpmpStage1CutData16 ++ (mmpm_node_rmmpmpStage1CutData17 ++ (mmpm_node_rmmpmpStage1CutData18 ++ (mmpm_node_rmmpmpStage1CutData19))))))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmpmpStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmpmpStage1CutBox19 = mmpm_node_rmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1Input updates = some mmpm_node_rmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut1_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut2_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut3_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut4_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut5_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut6_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut7_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut8_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut9_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut10_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut11_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut12_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut13_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut14_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut15_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut16_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut17_checked (fastRefineBox_compose mmpm_node_rmmpmpStage1Cut18_checked (mmpm_node_rmmpmpStage1Cut19_checked))))))))))))))))))))

theorem mmpm_node_rmmpmpStage1Coordinate_checked :
    mmpm_node_rmmpmpStage1.coordinate.check .mmpm mmpm_node_rmmpmpStage1Input mmpm_node_rmmpmpStage1Facts4 mmpm_node_rmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmpmpStage1Factors_checked mmpm_node_rmmpmpStage1Cuts_checked

theorem mmpm_node_rmmpmpStage1_checked : mmpm_node_rmmpmpStage1.check .mmpm mmpm_node_rmmpmpStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmpmpStage1Signs_checked mmpm_node_rmmpmpStage1Area_checked (mmpm_node_rmmpmpStage1Records_eq ▸ mmpm_node_rmmpmpStage1Coordinate_checked)

def mmpm_node_rmmpmpEndInput : Box := [((mkRat (152297) 250000), (mkRat (64417) 100000)), ((mkRat (242211) 500000), (mkRat (21289) 40000)), ((mkRat (85199) 500000), (mkRat (38101) 200000)), ((mkRat (35669) 250000), (mkRat (32691) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (151291) 500000), (mkRat (340981) 1000000)), ((mkRat (384457) 1000000), (mkRat (417747) 1000000)), ((mkRat (979221) 1000000), 1), ((mkRat (979893) 1000000), 1), ((mkRat (849771) 1000000), (mkRat (887899) 1000000)), ((mkRat (485011) 1000000), (mkRat (533467) 1000000)), ((mkRat (459763) 1000000), (mkRat (124959) 250000)), ((mkRat (54539) 62500), (mkRat (891523) 1000000))]

def mmpm_node_rmmpmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))

def mmpm_node_rmmpmpEndSignData1 : List SignStep := (mmpm_node_rmmpmpEnd.signs.drop 0).take 8
def mmpm_node_rmmpmpEndFacts1 : List SFact := mmpm_node_rmmpmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpEndFacts0
theorem mmpm_node_rmmpmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmpmpEndInput mmpm_node_rmmpmpEndFacts0 mmpm_node_rmmpmpEndSignData1 = some mmpm_node_rmmpmpEndFacts1 := by
  decide +kernel

def mmpm_node_rmmpmpEndSignData2 : List SignStep := (mmpm_node_rmmpmpEnd.signs.drop 8).take 8
def mmpm_node_rmmpmpEndFacts2 : List SFact := mmpm_node_rmmpmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpEndFacts1
theorem mmpm_node_rmmpmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmpmpEndInput mmpm_node_rmmpmpEndFacts1 mmpm_node_rmmpmpEndSignData2 = some mmpm_node_rmmpmpEndFacts2 := by
  decide +kernel

def mmpm_node_rmmpmpEndSignData3 : List SignStep := (mmpm_node_rmmpmpEnd.signs.drop 16).take 2
def mmpm_node_rmmpmpEndFacts3 : List SFact := mmpm_node_rmmpmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmpmpEndFacts2
theorem mmpm_node_rmmpmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmpmpEndInput mmpm_node_rmmpmpEndFacts2 mmpm_node_rmmpmpEndSignData3 = some mmpm_node_rmmpmpEndFacts3 := by
  decide +kernel

theorem mmpm_node_rmmpmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmpmpEndInput mmpm_node_rmmpmpEndFacts0 mmpm_node_rmmpmpEnd.signs = some mmpm_node_rmmpmpEndFacts3 := by
  let chunks := mmpm_node_rmmpmpEndSignData1 ++ (mmpm_node_rmmpmpEndSignData2 ++ (mmpm_node_rmmpmpEndSignData3))
  have hSteps : chunks = mmpm_node_rmmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmpmpEndInput mmpm_node_rmmpmpEndFacts0 steps = some mmpm_node_rmmpmpEndFacts3)
    hSteps (replaySigns_compose mmpm_node_rmmpmpEndSigns1_checked (replaySigns_compose mmpm_node_rmmpmpEndSigns2_checked (mmpm_node_rmmpmpEndSigns3_checked)))

theorem mmpm_node_rmmpmpEnd_checked : mmpm_node_rmmpmpEnd.check .mmpm mmpm_node_rmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  apply GeometricLeaf.check_of_parts mmpm_node_rmmpmpEndSigns_checked
  decide +kernel

def mmpm_node_rmmpmp : Branch :=
  .refine mmpm_node_rmmpmpStage0 (.refine mmpm_node_rmmpmpStage1 (.geometry mmpm_node_rmmpmpEnd))

theorem mmpm_node_rmmpmp_checked : mmpm_node_rmmpmp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) = true := by
  change mmpm_node_rmmpmpStage0.check .mmpm mmpm_node_rmmpmpStage0Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) && (mmpm_node_rmmpmpStage1.check .mmpm mmpm_node_rmmpmpStage1Input (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))) && (mmpm_node_rmmpmpEnd.check .mmpm mmpm_node_rmmpmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rmmpmpStage0_checked, mmpm_node_rmmpmpStage1_checked, mmpm_node_rmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
