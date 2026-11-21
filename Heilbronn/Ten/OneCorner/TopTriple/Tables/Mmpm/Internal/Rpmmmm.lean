module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmmmm in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rpmmmmStage0 : Stage :=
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
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 8⟩ ((0, 7, 8), false),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨8, 0, 3, 4, 9⟩ ((0, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 1, 3, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 2, 3, 4, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 8), [6], 9, ((0, 7, 9), true)⟩ false ((mkRat (57994315693) 100000000000)),
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (63494660233) 500000000000))),
    (.floor (1, 3, 4) true, ((mkRat (4784799299) 31250000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (314549183877) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (28651098651) 50000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [39, 30, 10], ⟨areaIndex (0, 3, 8), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [25, 15, 27, 14, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (119369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [26, 16, 31, 14, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (33211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [30, 51, 32, 16, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (67097) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [25, 32, 26, 30, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (7983) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [25, 2, 17, 6, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [24, 6, 50, 5, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (51763) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 12, 32, 10, 49], ⟨areaIndex (7, 8, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 55, 53, 7, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (20871) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [7, 52, 10, 15, 8, 16, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (56157) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [53, 21, 33, 16, 32, 17, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (16903) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 24, 15, 5, 57, 13, 44], ⟨areaIndex (0, 1, 6), true, ((mkRat (146941) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 59, 21, 6, 11, 54, 46], ⟨areaIndex (0, 1, 9), true, ((mkRat (23537) 125000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [16, 33, 31, 18, 21, 53, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (35729) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [54, 56, 17, 32, 16, 33, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (110617) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 6, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 6, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [53, 6, 49], ⟨areaIndex (0, 4, 8), true, ((mkRat (107307) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [53, 6, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (43229) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (149157) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 63, 56], ⟨areaIndex (1, 7, 8), true, ((mkRat (299829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 24, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (305369) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 58], ⟨areaIndex (3, 6, 7), true, ((mkRat (149157) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 57, 60, 6, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (63351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 57, 60, 66, 18, 53], ⟨areaIndex (4, 6, 8), true, ((mkRat (71779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [36, 21, 11, 61, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (822677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 73, 55, 57, 12, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (116811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 71, 7, 57, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (57661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 68, 67, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (130013) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 68, 67, 2, 54, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (11741) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [39, 30, 68, 67, 11, 72], ⟨areaIndex (7, 8, 9), true, ((mkRat (20373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [75, 29, 9, 57, 2, 54, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (10143) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 74, 8, 77, 4, 70, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (28993) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [42, 30, 69, 52, 35, 36], ⟨areaIndex (0, 1, 8), false, ((mkRat (164381) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 72, 21, 62, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (410413) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 72, 21, 62, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (25259) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [44, 73, 24, 82, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (75759) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [46, 85, 72, 59, 15, 81, 20], ⟨areaIndex (1, 6, 9), true, ((mkRat (127097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 85, 72, 59, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (285577) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [88, 80, 32, 30, 16, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (142091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [88, 80, 32, 30, 15, 20, 87], ⟨areaIndex (1, 6, 8), true, ((mkRat (64419) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [88, 80, 32, 30, 25, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (135021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [48, 80, 33, 85, 54, 16, 89], ⟨areaIndex (1, 3, 9), true, ((mkRat (118097) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [48, 80, 33, 85, 81, 20, 90], ⟨areaIndex (1, 6, 9), true, ((mkRat (135081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [48, 80, 33, 85, 25, 91], ⟨areaIndex (3, 4, 9), true, ((mkRat (136441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [48, 80, 33, 85, 73, 71, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (132313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 76], ⟨areaIndex (0, 8, 9), true, ((mkRat (302811) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 93, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (321081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [91, 65, 30, 6, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (231423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [94, 98, 32, 6, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (18237) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [25, 15, 71, 54, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (127461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [94, 64, 85, 6, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (48429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [99, 101, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (71827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 96, 32, 68, 78], ⟨areaIndex (7, 8, 9), true, ((mkRat (53749) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 77, 99, 7, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (34749) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 99, 68, 100, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (117341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 104, 86], ⟨areaIndex (0, 1, 3), true, ((mkRat (418263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [99, 6, 78], ⟨areaIndex (0, 4, 8), true, ((mkRat (574017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [99, 6, 41], ⟨areaIndex (0, 3, 8), true, ((mkRat (234313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [102, 6, 84], ⟨areaIndex (0, 4, 9), true, ((mkRat (271001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 105], ⟨areaIndex (0, 7, 8), true, ((mkRat (303341) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [82, 24, 100], ⟨areaIndex (2, 3, 4), true, ((mkRat (336433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 99, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (284259) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 105], ⟨areaIndex (3, 6, 7), true, ((mkRat (303341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 103], ⟨areaIndex (3, 7, 9), true, ((mkRat (146749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 104, 86, 6, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (127941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 104, 86, 107, 79, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (42109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 115, 77, 104, 96, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (60061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 113, 7, 104, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (236079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 110, 108, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (20601) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 110, 108, 2, 54, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (117821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 110, 108, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (305567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [84, 95, 9, 104, 2, 54, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (101449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 116, 8, 118, 4, 111, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (29833) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 114, 21, 92, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (820479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 114, 21, 92, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (25551) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [44, 115, 24, 123, 0, 106, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (153027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 121, 30, 99, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (120633) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [46, 125, 114, 102, 15, 122, 97], ⟨areaIndex (1, 6, 9), true, ((mkRat (136651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 125, 114, 102, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (140389) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [129, 103, 32, 30, 16, 92], ⟨areaIndex (1, 3, 8), true, ((mkRat (3081) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [129, 103, 32, 30, 15, 97, 128], ⟨areaIndex (1, 6, 8), true, ((mkRat (138001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 103, 33, 125, 54, 16, 130], ⟨areaIndex (1, 3, 9), true, ((mkRat (122467) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [112, 103, 33, 125, 122, 97, 131], ⟨areaIndex (1, 6, 9), true, ((mkRat (35987) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [112, 103, 33, 125, 115, 113, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (26803) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 117], ⟨areaIndex (0, 8, 9), true, ((mkRat (153061) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 133, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (82487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [102, 127, 32, 6, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (37429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [25, 15, 113, 54, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (64199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 109, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (29951) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 135, 32, 110, 119], ⟨areaIndex (7, 8, 9), true, ((mkRat (110053) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 118, 137, 7, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (44159) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 137, 110, 138, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (59317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 141, 126], ⟨areaIndex (0, 1, 3), true, ((mkRat (422663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [137, 6, 119], ⟨areaIndex (0, 4, 8), true, ((mkRat (36429) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [139, 6, 124], ⟨areaIndex (0, 4, 9), true, ((mkRat (277449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 142], ⟨areaIndex (0, 7, 8), true, ((mkRat (152317) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [123, 24, 138], ⟨areaIndex (2, 3, 4), true, ((mkRat (34073) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 137, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (282349) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 142], ⟨areaIndex (3, 6, 7), true, ((mkRat (152317) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 140], ⟨areaIndex (3, 7, 9), true, ((mkRat (296053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 141, 126, 6, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (128469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 141, 126, 144, 120, 137], ⟨areaIndex (4, 6, 8), true, ((mkRat (170319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 151, 118, 141, 135, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (15083) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 149, 7, 141, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (238397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 146, 127, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (128433) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 146, 127, 2, 54, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (117927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 146, 127, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (685907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 146, 127, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (38319) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [124, 134, 9, 141, 2, 54, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (25363) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 152, 8, 154, 4, 147, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (119797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 150, 21, 132, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (410213) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 150, 21, 132, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (102469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [44, 151, 24, 160, 0, 143, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (30741) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 158, 30, 137, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (61181) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 162, 150, 139, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (55519) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [165, 140, 32, 30, 16, 132], ⟨areaIndex (1, 3, 8), true, ((mkRat (157281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [165, 140, 32, 30, 15, 136, 133], ⟨areaIndex (1, 6, 8), true, ((mkRat (5649) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [148, 140, 33, 162, 54, 16, 166], ⟨areaIndex (1, 3, 9), true, ((mkRat (247679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [148, 140, 33, 162, 159, 136, 167], ⟨areaIndex (1, 6, 9), true, ((mkRat (1463) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [148, 140, 33, 162, 151, 149, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (67383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [167, 163, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (38793) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 153], ⟨areaIndex (0, 8, 9), true, ((mkRat (38333) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 169, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (3323) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [139, 164, 32, 6, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (152151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [25, 15, 149, 54, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (402) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [174, 145, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (9479) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 172, 32, 146, 155], ⟨areaIndex (7, 8, 9), true, ((mkRat (55331) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 154, 174, 7, 148], ⟨areaIndex (0, 3, 6), true, ((mkRat (178613) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [167, 5, 8, 13, 171, 24, 157], ⟨areaIndex (0, 1, 6), true, ((mkRat (76963) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 174, 146, 175, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (23821) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 178, 179], ⟨areaIndex (0, 1, 3), true, ((mkRat (425539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [174, 6, 155], ⟨areaIndex (0, 4, 8), true, ((mkRat (18331) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [176, 6, 161], ⟨areaIndex (0, 4, 9), true, ((mkRat (279411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 180], ⟨areaIndex (0, 7, 8), true, ((mkRat (61021) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [160, 24, 175], ⟨areaIndex (2, 3, 4), true, ((mkRat (341437) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 174, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (562263) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 180], ⟨areaIndex (3, 6, 7), true, ((mkRat (61021) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 177], ⟨areaIndex (3, 7, 9), true, ((mkRat (148331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 178, 179, 6, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (128831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 178, 179, 182, 156, 174], ⟨areaIndex (4, 6, 8), true, ((mkRat (85607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 189, 154, 178, 172, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (30203) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 187, 7, 178, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (119991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 184, 164, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (513261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 184, 164, 2, 54, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (58983) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 184, 164, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (85723) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 184, 164, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (306911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [161, 170, 9, 178, 2, 54, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (101453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 190, 8, 192, 4, 185, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (119873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 188, 21, 168, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (820409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 188, 21, 168, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (25633) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [44, 189, 24, 198, 0, 181, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (3083) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 196, 30, 174, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (15433) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 200, 188, 176, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (276609) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [203, 177, 32, 30, 16, 168], ⟨areaIndex (1, 3, 8), true, ((mkRat (158303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [203, 177, 32, 30, 15, 173, 169], ⟨areaIndex (1, 6, 8), true, ((mkRat (35547) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [186, 177, 33, 200, 54, 16, 204], ⟨areaIndex (1, 3, 9), true, ((mkRat (248733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [186, 177, 33, 200, 197, 173, 205], ⟨areaIndex (1, 6, 9), true, ((mkRat (18383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [205, 201, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (194669) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 191], ⟨areaIndex (0, 8, 9), true, ((mkRat (76703) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 207, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (41633) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [198, 24, 189], ⟨areaIndex (2, 3, 4), true, ((mkRat (42713) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [176, 202, 32, 6, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (153131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [212, 183, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (152329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 209, 32, 184, 193], ⟨areaIndex (7, 8, 9), true, ((mkRat (887) 8000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 192, 212, 7, 186], ⟨areaIndex (0, 3, 6), true, ((mkRat (179811) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [205, 5, 8, 13, 208, 24, 195], ⟨areaIndex (0, 1, 6), true, ((mkRat (154719) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 212, 184, 189, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (119317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [212, 6, 193], ⟨areaIndex (0, 4, 8), true, ((mkRat (588043) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [213, 6, 199], ⟨areaIndex (0, 4, 9), true, ((mkRat (280093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 217], ⟨areaIndex (0, 7, 8), true, ((mkRat (305317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 212, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (561283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 217], ⟨areaIndex (3, 6, 7), true, ((mkRat (305317) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 214], ⟨areaIndex (3, 7, 9), true, ((mkRat (19) 64))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 215, 216, 6, 54], ⟨areaIndex (3, 4, 6), true, ((mkRat (2581) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 215, 216, 218, 194, 212], ⟨areaIndex (4, 6, 8), true, ((mkRat (34317) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 224, 192, 215, 209, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (120879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 222, 7, 215, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (240943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 220, 202, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (513049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 220, 202, 2, 54, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (117983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 220, 202, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (685729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 220, 202, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (4798) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 225, 8, 227, 4, 211, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (59951) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 223, 21, 206, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (820403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [42, 223, 21, 206, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (152577) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 223, 21, 206, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (51277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 231, 30, 212, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (49563) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 235, 223, 213, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (552531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [237, 214, 32, 30, 16, 206], ⟨areaIndex (1, 3, 8), true, ((mkRat (158677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [237, 214, 32, 30, 15, 210, 207], ⟨areaIndex (1, 6, 8), true, ((mkRat (71253) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [221, 214, 33, 235, 54, 16, 238], ⟨areaIndex (1, 3, 9), true, ((mkRat (249133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [221, 214, 33, 235, 197, 210, 239], ⟨areaIndex (1, 6, 9), true, ((mkRat (147329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [221, 214, 33, 235, 224, 222, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (1353) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [239, 216, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (15609) 40000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 226], ⟨areaIndex (0, 8, 9), true, ((mkRat (306879) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 241, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (333329) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [232, 24, 224], ⟨areaIndex (2, 3, 4), true, ((mkRat (5343) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [213, 236, 32, 6, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (153497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [213, 2, 19, 6, 234], ⟨areaIndex (1, 3, 4), true, ((mkRat (10481) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [247, 219, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (15257) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 244, 32, 220, 228], ⟨areaIndex (7, 8, 9), true, ((mkRat (27743) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 227, 247, 7, 221], ⟨areaIndex (0, 3, 6), true, ((mkRat (36069) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [239, 5, 8, 13, 243, 24, 230], ⟨areaIndex (0, 1, 6), true, ((mkRat (155041) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 247, 220, 224, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (119447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [247, 6, 228], ⟨areaIndex (0, 4, 8), true, ((mkRat (588621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [249, 6, 233], ⟨areaIndex (0, 4, 9), true, ((mkRat (14017) 50000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 253], ⟨areaIndex (0, 7, 8), true, ((mkRat (305447) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 247, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (560917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 253], ⟨areaIndex (3, 6, 7), true, ((mkRat (305447) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 250], ⟨areaIndex (3, 7, 9), true, ((mkRat (74243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 251, 252, 6, 248], ⟨areaIndex (3, 4, 6), true, ((mkRat (129171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 251, 252, 254, 229, 247], ⟨areaIndex (4, 6, 8), true, ((mkRat (17173) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 260, 227, 251, 244, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (60457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 258, 7, 251, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (241371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 256, 236, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (512919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 256, 236, 2, 248, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (59017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 256, 236, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (137139) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 256, 236, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (307171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [233, 242, 9, 251, 2, 248, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (101467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 261, 8, 263, 4, 246, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (119929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 259, 21, 240, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (2051) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [42, 259, 21, 240, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (610157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 259, 21, 240, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (25641) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 267, 30, 247, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (124073) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 272, 259, 249, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (13807) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [274, 250, 32, 30, 16, 240], ⟨areaIndex (1, 3, 8), true, ((mkRat (4963) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [274, 250, 32, 30, 15, 245, 241], ⟨areaIndex (1, 6, 8), true, ((mkRat (71309) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [257, 250, 33, 272, 248, 16, 275], ⟨areaIndex (1, 3, 9), true, ((mkRat (124653) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [257, 250, 33, 272, 268, 245, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (73717) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [257, 250, 33, 272, 260, 258, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (135379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [276, 252, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (390659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 262], ⟨areaIndex (0, 8, 9), true, ((mkRat (153457) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 278, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (166717) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [269, 24, 260], ⟨areaIndex (2, 3, 4), true, ((mkRat (3421) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [249, 273, 32, 6, 270], ⟨areaIndex (3, 4, 8), true, ((mkRat (4801) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [249, 2, 19, 6, 271], ⟨areaIndex (1, 3, 4), true, ((mkRat (6711) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [284, 255, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (76329) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 281, 32, 256, 264], ⟨areaIndex (7, 8, 9), true, ((mkRat (11103) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 263, 284, 7, 257], ⟨areaIndex (0, 3, 6), true, ((mkRat (45139) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [276, 5, 8, 13, 280, 24, 266], ⟨areaIndex (0, 1, 6), true, ((mkRat (77587) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 284, 256, 260, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (59757) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [284, 6, 264], ⟨areaIndex (0, 4, 8), true, ((mkRat (294443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [286, 6, 270], ⟨areaIndex (0, 4, 9), true, ((mkRat (280431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 290], ⟨areaIndex (0, 7, 8), true, ((mkRat (152757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 284, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (280391) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 290], ⟨areaIndex (3, 6, 7), true, ((mkRat (152757) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 287], ⟨areaIndex (3, 7, 9), true, ((mkRat (29703) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 288, 289, 6, 285], ⟨areaIndex (3, 4, 6), true, ((mkRat (5169) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 288, 289, 291, 265, 284], ⟨areaIndex (4, 6, 8), true, ((mkRat (85911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 297, 263, 288, 281, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (12093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 295, 7, 288, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (12077) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 293, 273, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (128213) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 293, 273, 2, 285, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (59033) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 293, 273, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (342839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 293, 273, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (153611) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [270, 279, 9, 288, 2, 285, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (25369) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 298, 8, 300, 4, 283, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (23989) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [42, 296, 21, 277, 35, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (820399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [42, 296, 21, 277, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (76259) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 296, 21, 277, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (10257) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 304, 30, 284, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (62067) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 309, 296, 286, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (276093) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [311, 287, 32, 30, 16, 277], ⟨areaIndex (1, 3, 8), true, ((mkRat (158873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [311, 287, 32, 30, 15, 282, 278], ⟨areaIndex (1, 6, 8), true, ((mkRat (71331) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [294, 287, 33, 309, 285, 16, 312], ⟨areaIndex (1, 3, 9), true, ((mkRat (12469) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [294, 287, 33, 309, 305, 282, 313], ⟨areaIndex (1, 6, 9), true, ((mkRat (147477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [294, 287, 33, 309, 297, 295, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (27083) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [313, 289, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (97709) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 299], ⟨areaIndex (0, 8, 9), true, ((mkRat (30693) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 315, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (333477) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [306, 24, 297], ⟨areaIndex (2, 3, 4), true, ((mkRat (34217) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [286, 310, 32, 6, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (153681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [286, 2, 19, 6, 308], ⟨areaIndex (1, 3, 4), true, ((mkRat (167811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [321, 292, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (152691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 318, 32, 293, 301], ⟨areaIndex (7, 8, 9), true, ((mkRat (111059) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 300, 321, 7, 294], ⟨areaIndex (0, 3, 6), true, ((mkRat (45159) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [313, 5, 8, 13, 317, 24, 303], ⟨areaIndex (0, 1, 6), true, ((mkRat (38807) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 321, 293, 297, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (14943) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [321, 6, 301], ⟨areaIndex (0, 4, 8), true, ((mkRat (294501) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [323, 6, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (56093) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 327], ⟨areaIndex (0, 7, 8), true, ((mkRat (38193) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 321, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (560733) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 327], ⟨areaIndex (3, 6, 7), true, ((mkRat (38193) 125000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 324], ⟨areaIndex (3, 7, 9), true, ((mkRat (297059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 325, 326, 6, 322], ⟨areaIndex (3, 4, 6), true, ((mkRat (129247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 325, 326, 328, 302, 321], ⟨areaIndex (4, 6, 8), true, ((mkRat (42967) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 334, 300, 325, 318, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (120937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 332, 7, 325, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (60401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 330, 310, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (256411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [39, 30, 330, 310, 2, 322, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (118081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 330, 310, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (68567) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 330, 310, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (61449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [307, 316, 9, 325, 2, 322, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (2537) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 335, 8, 337, 4, 320, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (7497) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [42, 333, 21, 314, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (61003) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 333, 21, 314, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (102573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 341, 30, 321, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (248313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 345, 333, 323, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (11043) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [347, 324, 32, 30, 16, 314], ⟨areaIndex (1, 3, 8), true, ((mkRat (31779) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [347, 324, 32, 30, 15, 319, 315], ⟨areaIndex (1, 6, 8), true, ((mkRat (142679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [331, 324, 33, 345, 322, 16, 348], ⟨areaIndex (1, 3, 9), true, ((mkRat (24941) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [331, 324, 33, 345, 342, 319, 349], ⟨areaIndex (1, 6, 9), true, ((mkRat (73747) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [331, 324, 33, 345, 334, 332, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (13543) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [349, 326, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (390907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 336], ⟨areaIndex (0, 8, 9), true, ((mkRat (306937) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 351, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (166747) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [343, 24, 334], ⟨areaIndex (2, 3, 4), true, ((mkRat (342199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [323, 346, 32, 6, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (153699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [323, 2, 19, 6, 344], ⟨areaIndex (1, 3, 4), true, ((mkRat (41957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [357, 329, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (76351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 354, 32, 330, 338], ⟨areaIndex (7, 8, 9), true, ((mkRat (111073) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 337, 357, 7, 331], ⟨areaIndex (0, 3, 6), true, ((mkRat (36133) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [349, 5, 8, 13, 353, 24, 340], ⟨areaIndex (0, 1, 6), true, ((mkRat (621) 4000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 357, 330, 334, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (29889) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [357, 6, 338], ⟨areaIndex (0, 4, 8), true, ((mkRat (11781) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [359, 6, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (70119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 363], ⟨areaIndex (0, 7, 8), true, ((mkRat (76389) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 357, 30], ⟨areaIndex (4, 7, 8), false, ((mkRat (112143) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 363], ⟨areaIndex (3, 6, 7), true, ((mkRat (76389) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 360], ⟨areaIndex (3, 7, 9), true, ((mkRat (297073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 361, 362, 6, 358], ⟨areaIndex (3, 4, 6), true, ((mkRat (16157) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [35, 15, 361, 362, 364, 339, 357], ⟨areaIndex (4, 6, 8), true, ((mkRat (10743) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 4, 9, true⟩, [83, 349, 8, 362, 365, 19, 33], ⟨areaIndex (4, 6, 9), true, ((mkRat (15693) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [38, 370, 337, 361, 354, 32, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (6047) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [39, 368, 7, 361, 6, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (60407) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 366, 346, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (51281) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 4, false⟩, [39, 30, 366, 346, 5, 44, 45], ⟨areaIndex (2, 4, 8), false, ((mkRat (685667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 366, 346, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (153627) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [307, 352, 9, 361, 2, 358, 19], ⟨areaIndex (1, 4, 6), true, ((mkRat (50741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [41, 371, 8, 374, 4, 356, 23], ⟨areaIndex (2, 3, 6), true, ((mkRat (23991) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [42, 369, 21, 350, 2, 38, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (610011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 369, 21, 350, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (51287) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 377, 30, 357, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (248329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [46, 381, 369, 359, 46], ⟨areaIndex (3, 7, 9), false, ((mkRat (276069) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [383, 360, 32, 30, 16, 350], ⟨areaIndex (1, 3, 8), true, ((mkRat (19863) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [383, 360, 32, 30, 15, 355, 351], ⟨areaIndex (1, 6, 8), true, ((mkRat (71343) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [367, 360, 33, 381, 358, 16, 384], ⟨areaIndex (1, 3, 9), true, ((mkRat (124711) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [367, 360, 33, 381, 378, 355, 385], ⟨areaIndex (1, 6, 9), true, ((mkRat (147501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [385, 362, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (48867) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [8, 9, 373], ⟨areaIndex (0, 8, 9), true, ((mkRat (15347) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [21, 387, 34], ⟨areaIndex (1, 6, 7), true, ((mkRat (333501) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [379, 24, 370], ⟨areaIndex (2, 3, 4), true, ((mkRat (342211) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [381, 372, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (160559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [359, 382, 32, 6, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (76853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [359, 2, 19, 6, 380], ⟨areaIndex (1, 3, 4), true, ((mkRat (33567) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [393, 365, 33, 6, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (152707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [30, 389, 32, 366, 375], ⟨areaIndex (7, 8, 9), true, ((mkRat (55539) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [25, 8, 30, 374, 393, 7, 367], ⟨areaIndex (0, 3, 6), true, ((mkRat (45169) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 6 8), [385, 5, 8, 13, 388, 24, 376], ⟨areaIndex (0, 1, 6), true, ((mkRat (155259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [7, 393, 366, 370, 8, 25, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (119561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [15, 397, 398], ⟨areaIndex (0, 1, 3), true, ((mkRat (85787) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [385, 398, 8], ⟨areaIndex (0, 1, 8), true, ((mkRat (78189) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [391, 37, 38], ⟨areaIndex (0, 2, 4), false, ((mkRat (214053) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [393, 6, 375], ⟨areaIndex (0, 4, 8), true, ((mkRat (589069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [395, 6, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (280481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 399], ⟨areaIndex (0, 7, 8), true, ((mkRat (305561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [30, 28, 399], ⟨areaIndex (3, 6, 7), true, ((mkRat (305561) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [30, 32, 396], ⟨areaIndex (3, 7, 9), true, ((mkRat (148539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [35, 15, 397, 398, 6, 394], ⟨areaIndex (3, 4, 6), true, ((mkRat (129259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [38, 408, 374, 397, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (304) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [39, 30, 405, 382, 39], ⟨areaIndex (0, 3, 8), false, ((mkRat (102561) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [39, 30, 405, 382, 6, 46], ⟨areaIndex (3, 4, 8), false, ((mkRat (178779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [39, 30, 405, 382, 64, 25], ⟨areaIndex (4, 7, 8), true, ((mkRat (153629) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [42, 407, 21, 386, 394, 46], ⟨areaIndex (3, 4, 9), false, ((mkRat (50177) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [42, 407, 21, 386, 17, 25], ⟨areaIndex (4, 7, 9), true, ((mkRat (4103) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 412, 30, 393, 6, 65], ⟨areaIndex (0, 3, 8), true, ((mkRat (49667) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 402 (0, 2, 4) true, [((mkRat (214053) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 400 (0, 1, 3) false, [((mkRat (-85787) 200000), []), (1, [0])]⟩,
    ⟨.endpoint 391 (2, 3, 4) true, [((mkRat (657789) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 409 (0, 2, 6) true, [((mkRat (-304) 3125), []), (1, [1, 7])]⟩,
    ⟨.endpoint 406 (3, 6, 7) false, [((mkRat (-305561) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 392 (4, 6, 7) true, [((mkRat (-160559) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 398 (0, 1, 6) false, [((mkRat (-155259) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 412 (4, 7, 8) false, [((mkRat (-153629) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 393 (3, 4, 8) false, [((mkRat (-576853) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 401 (0, 1, 8) false, [((mkRat (-78189) 200000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 407 (3, 7, 9) true, [((mkRat (-148539) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 414 (4, 7, 9) false, [((mkRat (-4103) 40000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 395 (3, 4, 9) false, [((mkRat (-1152707) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 7 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 8 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 21 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 24 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 397 (0, 3, 6) true, [((mkRat (-45169) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 403 (0, 4, 8) false, [((mkRat (-589069) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 390 (1, 6, 7) true, [((mkRat (-333501) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 405 (0, 7, 8) false, [((mkRat (-305561) 1000000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (4983) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 415, (mkRat (49667) 200000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 307, (mkRat (820399) 1000000)⟩, ⟨.record 404, (mkRat (280481) 1000000)⟩, ⟨.record 413, (mkRat (50177) 125000)⟩⟩, true, ⟨.record 38, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-54226392439) 40000000000), []), ((mkRat (54226392439) 40000000000), [2, 3]), ((mkRat (-54226392439) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (54226392439) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (331) 625)), ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 404, (mkRat (280481) 1000000)⟩, ⟨.record 415, (mkRat (49667) 200000)⟩, ⟨.record 411, (mkRat (178779) 500000)⟩, ⟨.record 6, (mkRat (37926928039) 40000000000)⟩, ⟨.record 41, (mkRat (42987801349) 50000000000)⟩⟩, true, ⟨.record 410, (mkRat (102561) 200000)⟩⟩, [((mkRat (-174768906799) 200000000000), []), ((mkRat (174768906799) 200000000000), [2, 3]), ((mkRat (-277329906799) 200000000000), [3, 11]), ((mkRat (277329906799) 200000000000), [10])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 17 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 15 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, false, ((mkRat (214053) 250000))⟩,
    ⟨1, 0, true, ((mkRat (85787) 200000))⟩,
    ⟨2, 1, false, ((mkRat (821779) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (118377) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (131989) 200000))⟩,
    ⟨5, 7, false, ((mkRat (80329) 125000))⟩,
    ⟨6, 6, true, ((mkRat (3387) 20000))⟩,
    ⟨7, 11, false, ((mkRat (82257) 125000))⟩,
    ⟨8, 10, true, ((mkRat (614439) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (375989) 1000000))⟩,
    ⟨9, 0, true, ((mkRat (109019) 250000))⟩,
    ⟨10, 12, false, ((mkRat (334693) 500000))⟩,
    ⟨11, 13, false, ((mkRat (442923) 500000))⟩,
    ⟨12, 12, true, ((mkRat (385537) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (601997) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (39287) 200000))⟩,
    ⟨14, 7, true, ((mkRat (186119) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (87949) 100000))⟩,
    ⟨16, 6, true, ((mkRat (19011) 62500))⟩,
    ⟨17, 7, true, ((mkRat (211531) 1000000))⟩,
    ⟨18, 10, true, ((mkRat (78401) 125000))⟩,
    ⟨19, 7, false, ((mkRat (159551) 250000))⟩,
    ⟨20, 10, true, ((mkRat (634093) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (307211) 500000))⟩,
    ⟨22, 10, true, ((mkRat (65377) 100000))⟩,
    ⟨23, 2, true, ((mkRat (113169) 1000000))⟩,
    ⟨24, 3, false, ((mkRat (217439) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (883999) 1000000))⟩,
    ⟨24, 9, true, ((mkRat (442757) 500000))⟩,
    ⟨25, 0, false, ((mkRat (912971) 1000000))⟩,
    ⟨4, 6, false, ((mkRat (655447) 1000000))⟩,
    ⟨26, 10, false, ((mkRat (895133) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (96931) 250000))⟩,
    ⟨9, 0, true, ((mkRat (87349) 200000))⟩,
    ⟨10, 12, false, ((mkRat (166253) 250000))⟩,
    ⟨12, 12, true, ((mkRat (49467) 125000))⟩,
    ⟨13, 7, false, ((mkRat (636253) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (3682) 15625))⟩,
    ⟨27, 7, false, ((mkRat (122303) 200000))⟩,
    ⟨15, 13, false, ((mkRat (877847) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (313731) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (624531) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (654961) 1000000))⟩,
    ⟨28, 3, true, ((mkRat (20373) 200000))⟩,
    ⟨2, 1, false, ((mkRat (821653) 1000000))⟩,
    ⟨24, 2, false, ((mkRat (28411) 125000))⟩,
    ⟨24, 8, true, ((mkRat (442213) 500000))⟩,
    ⟨24, 9, true, ((mkRat (885881) 1000000))⟩,
    ⟨25, 0, false, ((mkRat (912869) 1000000))⟩,
    ⟨7, 11, false, ((mkRat (328947) 500000))⟩,
    ⟨8, 11, true, ((mkRat (77571) 200000))⟩,
    ⟨12, 12, true, ((mkRat (397769) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (29979) 125000))⟩,
    ⟨27, 7, false, ((mkRat (604781) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (877813) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (316057) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (624689) 1000000))⟩,
    ⟨22, 10, true, ((mkRat (327551) 500000))⟩],
    [((mkRat (87349) 200000), (mkRat (912869) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (28411) 125000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (655447) 1000000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (328947) 500000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]⟩⟩

def mmpm_node_rpmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-11357095283) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-23050251337) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-14798117267) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-184554024141) 1000000000000)),
    .box (0, 4, 8) false ((mkRat (-256025093267) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-206898219093) 1000000000000)),
    .box (0, 7, 8) false ((mkRat (38775792569) 500000000000)),
    .box (0, 8, 9) true ((mkRat (565447829) 20000000000)),
    .box (1, 2, 8) true ((mkRat (-20830372437) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-126327027721) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (37944257869) 500000000000)),
    .box (1, 3, 9) true ((mkRat (15477131211) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (1630213953) 62500000000)),
    .box (1, 6, 9) true ((mkRat (16584715197) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-2283777871) 31250000000)),
    .box (2, 4, 8) false ((mkRat (-6779642097) 100000000000)),
    .box (2, 4, 9) false ((mkRat (23219080277) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-20399120373) 500000000000)),
    .box (2, 8, 9) true ((mkRat (21361659477) 250000000000)),
    .box (3, 6, 8) false ((mkRat (37456055109) 500000000000)),
    .box (6, 8, 9) true ((mkRat (13997813467) 250000000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 7 4 true,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (992896042363) 1000000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 8⟩ ((6, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (557548667) 3125000000))),
    (.floor (0, 1, 3) false, ((mkRat (87349) 200000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (38626863337) 100000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (118822340571) 125000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (23050251337) 125000000000))),
    (.floor (0, 4, 8) false, ((mkRat (256025093267) 500000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (128583459757) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (31393541713) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (912869) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (912869) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197694407963) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (449955197003) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (832797880039) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (181951946387) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (34224966017) 40000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (120275611003) 200000000000))),
    (.cap (0, 7, 8) false .box, ((mkRat (55210395377) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (886831) 1000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (603007833423) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82648147917) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (159298792037) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (534077119961) 1000000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (21991553983) 40000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [41, 32, 13], ⟨areaIndex (0, 3, 8), false, ((mkRat (527911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [7, 11, 8, 10, 46], ⟨areaIndex (0, 3, 6), true, ((mkRat (147963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [17, 54, 18, 6, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (122283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [29, 19, 33, 17, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (8501) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 56, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (36133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [28, 34, 29, 32, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (68521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [28, 2, 21, 6, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (42029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [36, 2, 22, 9, 45], ⟨areaIndex (1, 4, 8), true, ((mkRat (93567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [27, 6, 55, 5, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (209257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 7, 8, 9⟩), [28, 36, 58, 35, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (5623) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [28, 24, 33, 21, 47], ⟨areaIndex (4, 7, 9), true, ((mkRat (25509) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 15, 34, 13, 53], ⟨areaIndex (7, 8, 9), true, ((mkRat (983) 10000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 61, 58, 10, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (43993) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 57, 13, 18, 11, 19, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (2277) 20000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [63, 18, 33, 20, 62, 23, 50], ⟨areaIndex (1, 6, 9), true, ((mkRat (93731) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [58, 24, 36, 19, 34, 21, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (8907) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 27, 18, 5, 65, 16, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (19139) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 68, 24, 6, 14, 59, 50], ⟨areaIndex (0, 1, 9), true, ((mkRat (199733) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [19, 36, 33, 60, 24, 58, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (188057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 6, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (186167) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 6, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (367409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [58, 6, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (559709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [58, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (57999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [68, 6, 42], ⟨areaIndex (0, 4, 9), true, ((mkRat (65073) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (5997) 20000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [24, 67, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (279731) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [25, 27, 55], ⟨areaIndex (2, 3, 4), true, ((mkRat (308283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 66], ⟨areaIndex (3, 6, 7), true, ((mkRat (5997) 20000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 64], ⟨areaIndex (3, 7, 9), true, ((mkRat (2843) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 65, 69, 6, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (129249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 65, 69, 74, 60, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (148347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 3, true⟩, [39, 24, 14, 70, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (408517) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [40, 82, 61, 65, 15, 34, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (2933) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 80, 10, 65, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (243851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 77, 75, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (507061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 77, 75, 2, 59, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (29507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [41, 32, 77, 75, 14, 81], ⟨areaIndex (7, 8, 9), true, ((mkRat (104339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [84, 31, 12, 65, 2, 59, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (2031) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 83, 11, 86, 4, 79, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (116399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 81, 24, 71, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (814391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 81, 24, 71, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (1603) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 82, 27, 91, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (158047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 93, 81, 68, 18, 90, 78], ⟨areaIndex (1, 6, 9), true, ((mkRat (64731) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [51, 89, 34, 32, 19, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (76797) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 89, 34, 32, 18, 78, 95], ⟨areaIndex (1, 6, 8), true, ((mkRat (26373) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [51, 89, 34, 32, 28, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (145663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [52, 89, 36, 93, 59, 19, 96], ⟨areaIndex (1, 3, 9), true, ((mkRat (123881) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [52, 89, 36, 93, 90, 78, 97], ⟨areaIndex (1, 6, 9), true, ((mkRat (137347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [52, 89, 36, 93, 28, 98], ⟨areaIndex (3, 4, 9), true, ((mkRat (5783) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [52, 89, 36, 93, 82, 80, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (134869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 85], ⟨areaIndex (0, 8, 9), true, ((mkRat (7583) 25000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 100, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (323347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [98, 73, 32, 6, 50], ⟨areaIndex (0, 3, 8), true, ((mkRat (122687) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [101, 105, 34, 6, 92], ⟨areaIndex (3, 4, 8), true, ((mkRat (9507) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 18, 80, 59, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (6481) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 99, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (163991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [101, 2, 22, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (169359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [106, 76, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (29919) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 103, 34, 77, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (110627) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 86, 106, 10, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (184373) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 106, 77, 107, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (4757) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 111, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (12191) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [106, 6, 87], ⟨areaIndex (0, 4, 8), true, ((mkRat (595629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [106, 6, 44], ⟨areaIndex (0, 3, 8), true, ((mkRat (123533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 6, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (142891) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 113], ⟨areaIndex (0, 7, 8), true, ((mkRat (12197) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [91, 27, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (339019) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 113], ⟨areaIndex (3, 6, 7), true, ((mkRat (12197) 40000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 111], ⟨areaIndex (3, 7, 9), true, ((mkRat (296627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 112, 94, 6, 109], ⟨areaIndex (3, 4, 6), true, ((mkRat (131047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 112, 94, 115, 88, 106], ⟨areaIndex (4, 6, 8), true, ((mkRat (34517) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [40, 122, 86, 112, 114, 34, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (30269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 120, 10, 112, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (250803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 118, 116, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (250993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 118, 116, 2, 109, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (118873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 118, 116, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (312111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [92, 102, 12, 112, 2, 109, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (101719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 123, 11, 125, 4, 119, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (5987) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 121, 24, 99, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (813519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 121, 24, 99, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (25971) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 122, 27, 130, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (158279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 128, 32, 106, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (62831) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [50, 132, 121, 110, 18, 129, 104], ⟨areaIndex (1, 6, 9), true, ((mkRat (13951) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 111, 34, 32, 18, 104, 135], ⟨areaIndex (1, 6, 8), true, ((mkRat (141209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [52, 111, 36, 132, 109, 19, 108], ⟨areaIndex (1, 3, 9), true, ((mkRat (10189) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [52, 111, 36, 132, 129, 104, 136], ⟨areaIndex (1, 6, 9), true, ((mkRat (14667) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [52, 111, 36, 132, 122, 120, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (17063) 125000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [11, 12, 124], ⟨areaIndex (0, 8, 9), true, ((mkRat (76769) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 138, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (33267) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [130, 27, 122], ⟨areaIndex (2, 3, 4), true, ((mkRat (343787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [110, 134, 34, 6, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (154883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 137, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (165203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [110, 2, 22, 6, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (21267) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [143, 117, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (38763) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 140, 34, 118, 126], ⟨areaIndex (7, 8, 9), true, ((mkRat (113381) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 125, 143, 10, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (93009) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 143, 118, 122, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (30073) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 147, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (154031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 148, 133], ⟨areaIndex (0, 1, 3), true, ((mkRat (437297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [143, 6, 126], ⟨areaIndex (0, 4, 8), true, ((mkRat (24139) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [146, 6, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (292111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 149], ⟨areaIndex (0, 7, 8), true, ((mkRat (76573) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 143, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (548611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 149], ⟨areaIndex (3, 6, 7), true, ((mkRat (76573) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 147], ⟨areaIndex (3, 7, 9), true, ((mkRat (299381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 148, 133, 6, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (13151) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 148, 133, 152, 127, 143], ⟨areaIndex (4, 6, 8), true, ((mkRat (87243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 156, 10, 148, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (63041) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 154, 134, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (500619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 154, 134, 2, 145, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (119253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 154, 134, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (62633) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [131, 139, 12, 148, 2, 145, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (50909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 159, 11, 160, 4, 142, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (60129) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 157, 24, 137, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (813417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 157, 24, 137, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (24031) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 157, 24, 137, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (104173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 158, 27, 165, 0, 151, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (9901) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 163, 32, 143, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (6347) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 147, 34, 32, 18, 141, 138], ⟨areaIndex (1, 6, 8), true, ((mkRat (144079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [155, 147, 36, 168, 145, 19, 144], ⟨areaIndex (1, 3, 9), true, ((mkRat (255863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [155, 147, 36, 168, 164, 141, 171], ⟨areaIndex (1, 6, 9), true, ((mkRat (9311) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [155, 147, 36, 168, 158, 156, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (27423) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 173, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (5234) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [146, 170, 34, 6, 166], ⟨areaIndex (3, 4, 8), true, ((mkRat (39269) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 18, 156, 145, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (131539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 172, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (165401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [146, 2, 22, 6, 167], ⟨areaIndex (1, 3, 4), true, ((mkRat (171151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [176, 153, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (78473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 150, 34, 154, 161], ⟨areaIndex (7, 8, 9), true, ((mkRat (7133) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 160, 176, 10, 155], ⟨areaIndex (0, 3, 6), true, ((mkRat (9351) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 176, 154, 177, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (1888) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 181, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (308953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 182, 169], ⟨areaIndex (0, 1, 3), true, ((mkRat (109609) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [176, 6, 161], ⟨areaIndex (0, 4, 8), true, ((mkRat (121407) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [180, 6, 166], ⟨areaIndex (0, 4, 9), true, ((mkRat (294107) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 183], ⟨areaIndex (0, 7, 8), true, ((mkRat (19177) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [165, 27, 177], ⟨areaIndex (2, 3, 4), true, ((mkRat (344797) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 176, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (273209) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 183], ⟨areaIndex (3, 6, 7), true, ((mkRat (19177) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 181], ⟨areaIndex (3, 7, 9), true, ((mkRat (9379) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 182, 169, 6, 179], ⟨areaIndex (3, 4, 6), true, ((mkRat (26381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 182, 169, 186, 162, 176], ⟨areaIndex (4, 6, 8), true, ((mkRat (17551) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 191, 10, 182, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (252993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 188, 170, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (500079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 188, 170, 2, 179, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (59823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 188, 170, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (313581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [166, 174, 12, 182, 2, 179, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (20387) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 194, 11, 195, 4, 189, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (7523) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 192, 24, 172, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (4067) 5000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 192, 24, 172, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (599763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 192, 24, 172, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (104251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 193, 27, 200, 0, 185, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (39657) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 198, 32, 176, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (7997) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 181, 34, 32, 18, 175, 173], ⟨areaIndex (1, 6, 8), true, ((mkRat (144883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [190, 181, 36, 203, 179, 19, 178], ⟨areaIndex (1, 3, 9), true, ((mkRat (256569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [190, 181, 36, 203, 199, 175, 206], ⟨areaIndex (1, 6, 9), true, ((mkRat (4681) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [190, 181, 36, 203, 193, 191, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (137519) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 208, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (20987) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [180, 205, 34, 6, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (158061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 18, 191, 179, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (65997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 207, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (41381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [180, 2, 22, 6, 202], ⟨areaIndex (1, 3, 4), true, ((mkRat (85867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [211, 187, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (157651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 184, 34, 188, 196], ⟨areaIndex (7, 8, 9), true, ((mkRat (114517) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 195, 211, 10, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (188079) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 211, 188, 212, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (60569) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 216, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (154709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 217, 204], ⟨areaIndex (0, 1, 3), true, ((mkRat (439707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [211, 6, 196], ⟨areaIndex (0, 4, 8), true, ((mkRat (7607) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [215, 6, 201], ⟨areaIndex (0, 4, 9), true, ((mkRat (294829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 218], ⟨areaIndex (0, 7, 8), true, ((mkRat (153569) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [200, 27, 212], ⟨areaIndex (2, 3, 4), true, ((mkRat (172681) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 211, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (545433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 218], ⟨areaIndex (3, 6, 7), true, ((mkRat (153569) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 216], ⟨areaIndex (3, 7, 9), true, ((mkRat (300517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 217, 204, 6, 214], ⟨areaIndex (3, 4, 6), true, ((mkRat (2066) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 217, 204, 221, 197, 211], ⟨areaIndex (4, 6, 8), true, ((mkRat (17613) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 226, 10, 217, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (253869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 223, 205, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (499773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 223, 205, 2, 214, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (119871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 223, 205, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (313817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [201, 209, 12, 217, 2, 214, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (51001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 229, 11, 230, 4, 224, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (120429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 227, 24, 207, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (81339) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 227, 24, 207, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (299613) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 227, 24, 207, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (26073) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 228, 27, 235, 0, 220, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (2482) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 233, 32, 211, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (64203) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 216, 34, 32, 18, 210, 208], ⟨areaIndex (1, 6, 8), true, ((mkRat (145167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [225, 216, 36, 238, 214, 19, 213], ⟨areaIndex (1, 3, 9), true, ((mkRat (32117) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [225, 216, 36, 238, 234, 210, 241], ⟨areaIndex (1, 6, 9), true, ((mkRat (75059) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [225, 216, 36, 238, 228, 226, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (137747) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 243, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (168059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [215, 240, 34, 6, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (7923) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [28, 18, 226, 214, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (26451) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 242, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (41397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [215, 2, 22, 6, 237], ⟨areaIndex (1, 3, 4), true, ((mkRat (171997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [246, 222, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (78961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 219, 34, 223, 231], ⟨areaIndex (7, 8, 9), true, ((mkRat (114731) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 230, 246, 10, 225], ⟨areaIndex (0, 3, 6), true, ((mkRat (47159) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 246, 223, 247, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (121297) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 251, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (309673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 252, 239], ⟨areaIndex (0, 1, 3), true, ((mkRat (110121) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [246, 6, 231], ⟨areaIndex (0, 4, 8), true, ((mkRat (121853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [250, 6, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (29511) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 253], ⟨areaIndex (0, 7, 8), true, ((mkRat (307297) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [235, 27, 247], ⟨areaIndex (2, 3, 4), true, ((mkRat (86421) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 246, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (272517) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 253], ⟨areaIndex (3, 6, 7), true, ((mkRat (307297) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 251], ⟨areaIndex (3, 7, 9), true, ((mkRat (300731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 252, 239, 6, 249], ⟨areaIndex (3, 4, 6), true, ((mkRat (132383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 252, 239, 256, 232, 246], ⟨areaIndex (4, 6, 8), true, ((mkRat (176443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 261, 10, 252, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (25433) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 258, 240, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (249807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 258, 240, 2, 249, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (4799) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 258, 240, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (15697) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [236, 244, 12, 252, 2, 249, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (6377) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 264, 11, 265, 4, 259, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (7529) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 262, 24, 242, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (162677) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 262, 24, 242, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (149733) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 262, 24, 242, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (20863) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 263, 27, 270, 0, 255, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (158977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 268, 32, 246, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (12859) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 251, 34, 32, 18, 245, 243], ⟨areaIndex (1, 6, 8), true, ((mkRat (454) 3125))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [260, 251, 36, 273, 249, 19, 248], ⟨areaIndex (1, 3, 9), true, ((mkRat (2571) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [260, 251, 36, 273, 269, 245, 276], ⟨areaIndex (1, 6, 9), true, ((mkRat (150251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [260, 251, 36, 273, 263, 261, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (2154) 15625))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 278, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (336251) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [270, 27, 263], ⟨areaIndex (2, 3, 4), true, ((mkRat (345847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [250, 275, 34, 6, 271], ⟨areaIndex (3, 4, 8), true, ((mkRat (79309) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 277, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (165617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [250, 2, 22, 6, 272], ⟨areaIndex (1, 3, 4), true, ((mkRat (172123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [282, 257, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (158029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 254, 34, 258, 266], ⟨areaIndex (7, 8, 9), true, ((mkRat (22969) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 265, 282, 10, 260], ⟨areaIndex (0, 3, 6), true, ((mkRat (2361) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 282, 258, 263, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (121373) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 286, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (309809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 287, 274], ⟨areaIndex (0, 1, 3), true, ((mkRat (440857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [282, 6, 266], ⟨areaIndex (0, 4, 8), true, ((mkRat (304791) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [285, 6, 271], ⟨areaIndex (0, 4, 9), true, ((mkRat (147611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 288], ⟨areaIndex (0, 7, 8), true, ((mkRat (307373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 282, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (136219) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 288], ⟨areaIndex (3, 6, 7), true, ((mkRat (307373) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 286], ⟨areaIndex (3, 7, 9), true, ((mkRat (60169) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 287, 274, 6, 284], ⟨areaIndex (3, 4, 6), true, ((mkRat (26491) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 287, 274, 291, 267, 282], ⟨areaIndex (4, 6, 8), true, ((mkRat (22073) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 295, 10, 287, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (63633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 293, 275, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (249769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 293, 275, 2, 284, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (4801) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 293, 275, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (313999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [271, 279, 12, 287, 2, 284, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (51023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 298, 11, 299, 4, 281, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (60241) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 296, 24, 277, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (406691) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 296, 24, 277, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (598779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 296, 24, 277, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (104327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 297, 27, 304, 0, 290, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (159039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 302, 32, 282, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (128663) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 286, 34, 32, 18, 280, 278], ⟨areaIndex (1, 6, 8), true, ((mkRat (145327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [294, 286, 36, 307, 284, 19, 283], ⟨areaIndex (1, 3, 9), true, ((mkRat (257173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [294, 286, 36, 307, 303, 280, 310], ⟨areaIndex (1, 6, 9), true, ((mkRat (150307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [294, 286, 36, 307, 297, 295, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (27581) 200000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 312, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (336307) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [304, 27, 297], ⟨areaIndex (2, 3, 4), true, ((mkRat (345937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [285, 309, 34, 6, 305], ⟨areaIndex (3, 4, 8), true, ((mkRat (158681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [32, 311, 34, 19, 51], ⟨areaIndex (1, 3, 8), true, ((mkRat (165629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [285, 2, 22, 6, 306], ⟨areaIndex (1, 3, 4), true, ((mkRat (21523) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [316, 292, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (158071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 289, 34, 293, 300], ⟨areaIndex (7, 8, 9), true, ((mkRat (57451) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 299, 316, 10, 294], ⟨areaIndex (0, 3, 6), true, ((mkRat (9449) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 316, 293, 297, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (30353) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 320, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 321, 308], ⟨areaIndex (0, 1, 3), true, ((mkRat (441019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [316, 6, 300], ⟨areaIndex (0, 4, 8), true, ((mkRat (609721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [319, 6, 305], ⟨areaIndex (0, 4, 9), true, ((mkRat (295267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 322], ⟨areaIndex (0, 7, 8), true, ((mkRat (76853) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 316, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (544813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 322], ⟨areaIndex (3, 6, 7), true, ((mkRat (76853) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 320], ⟨areaIndex (3, 7, 9), true, ((mkRat (150451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 321, 308, 6, 318], ⟨areaIndex (3, 4, 6), true, ((mkRat (66243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 321, 308, 325, 301, 316], ⟨areaIndex (4, 6, 8), true, ((mkRat (22081) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 329, 10, 321, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (50923) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 327, 309, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (499499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [41, 32, 327, 309, 2, 318, 21], ⟨areaIndex (1, 4, 8), true, ((mkRat (120049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 327, 309, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (314029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [305, 313, 12, 321, 2, 318, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (102053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 332, 11, 333, 4, 315, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (30123) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 330, 24, 311, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (813381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 330, 24, 311, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (598703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 330, 24, 311, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (104333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 331, 27, 338, 0, 324, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (79533) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 336, 32, 316, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (32173) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [51, 320, 34, 32, 18, 314, 312], ⟨areaIndex (1, 6, 8), true, ((mkRat (72673) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [328, 320, 36, 341, 318, 19, 317], ⟨areaIndex (1, 3, 9), true, ((mkRat (64301) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [328, 320, 36, 341, 337, 314, 344], ⟨areaIndex (1, 6, 9), true, ((mkRat (150331) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [24, 346, 37], ⟨areaIndex (1, 6, 7), true, ((mkRat (336331) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [338, 27, 331], ⟨areaIndex (2, 3, 4), true, ((mkRat (172989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [319, 343, 34, 6, 339], ⟨areaIndex (3, 4, 8), true, ((mkRat (79353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [319, 2, 22, 6, 340], ⟨areaIndex (1, 3, 4), true, ((mkRat (43053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [349, 326, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (19761) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 323, 34, 327, 334], ⟨areaIndex (7, 8, 9), true, ((mkRat (11493) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 333, 349, 10, 328], ⟨areaIndex (0, 3, 6), true, ((mkRat (9451) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 349, 327, 331, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (121429) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 352, 72, 34, 73, 36, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (30991) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 353, 342], ⟨areaIndex (0, 1, 3), true, ((mkRat (220543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [349, 6, 334], ⟨areaIndex (0, 4, 8), true, ((mkRat (121957) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [351, 6, 339], ⟨areaIndex (0, 4, 9), true, ((mkRat (59057) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 354], ⟨areaIndex (0, 7, 8), true, ((mkRat (307429) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [50, 349, 32], ⟨areaIndex (4, 7, 8), false, ((mkRat (136197) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 354], ⟨areaIndex (3, 6, 7), true, ((mkRat (307429) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 352], ⟨areaIndex (3, 7, 9), true, ((mkRat (30093) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [38, 18, 353, 342, 6, 350], ⟨areaIndex (3, 4, 6), true, ((mkRat (53) 400))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [38, 18, 353, 342, 357, 335, 349], ⟨areaIndex (4, 6, 8), true, ((mkRat (176677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [41, 361, 10, 353, 6, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (31831) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 359, 343, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (249741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 359, 343, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (157021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [44, 364, 11, 365, 4, 348, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (7531) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 4, false⟩, [47, 362, 24, 345, 2, 40, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (299333) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [47, 362, 24, 345, 21, 28], ⟨areaIndex (4, 7, 9), true, ((mkRat (6521) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 363, 27, 368, 0, 356, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (159077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 367, 32, 349, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (257407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 7, true⟩, [50, 370, 362, 351, 50], ⟨areaIndex (3, 7, 9), false, ((mkRat (53407) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [373, 352, 34, 32, 19, 345], ⟨areaIndex (1, 3, 8), true, ((mkRat (165637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [373, 352, 34, 32, 18, 347, 346], ⟨areaIndex (1, 6, 8), true, ((mkRat (29071) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [360, 352, 36, 370, 350, 19, 374], ⟨areaIndex (1, 3, 9), true, ((mkRat (12861) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [375, 371, 11], ⟨areaIndex (0, 1, 8), true, ((mkRat (49679) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [368, 27, 363], ⟨areaIndex (2, 3, 4), true, ((mkRat (86499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [351, 372, 34, 6, 339], ⟨areaIndex (3, 4, 8), true, ((mkRat (39679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [351, 2, 22, 6, 369], ⟨areaIndex (1, 3, 4), true, ((mkRat (86113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [379, 358, 36, 6, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (31619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 355, 34, 359, 366], ⟨areaIndex (7, 8, 9), true, ((mkRat (1796) 15625))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 11, 32, 365, 379, 10, 360], ⟨areaIndex (0, 3, 6), true, ((mkRat (47259) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 8), [10, 379, 359, 363, 11, 28, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (30359) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 383, 371], ⟨areaIndex (0, 1, 3), true, ((mkRat (441113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [381, 6, 339], ⟨areaIndex (0, 4, 9), true, ((mkRat (73823) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [10, 11, 384], ⟨areaIndex (0, 7, 8), true, ((mkRat (76859) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [32, 30, 384], ⟨areaIndex (3, 6, 7), true, ((mkRat (76859) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [32, 34, 382], ⟨areaIndex (3, 7, 9), true, ((mkRat (18809) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 0, 3, true⟩, [41, 32, 387, 372, 41], ⟨areaIndex (0, 3, 8), false, ((mkRat (19979) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [41, 32, 387, 372, 6, 50], ⟨areaIndex (3, 4, 8), false, ((mkRat (2149) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [41, 32, 387, 372, 72, 28], ⟨areaIndex (4, 7, 8), true, ((mkRat (314047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [47, 389, 24, 376, 38, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (40669) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [47, 389, 24, 376, 380, 50], ⟨areaIndex (3, 4, 9), false, ((mkRat (76847) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [50, 392, 32, 379, 6, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (257417) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 385 (0, 1, 3) false, [((mkRat (-441113) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 378 (2, 3, 4) true, [((mkRat (163501) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 28 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 388 (3, 6, 7) false, [((mkRat (-76859) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 392 (4, 7, 8) false, [((mkRat (-314047) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 379 (3, 4, 8) false, [((mkRat (-289679) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 377 (0, 1, 8) false, [((mkRat (-49679) 125000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 389 (3, 7, 9) true, [((mkRat (-18809) 62500), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 381 (3, 4, 9) false, [((mkRat (-231619) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 18 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 24 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 27 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 387 (0, 7, 8) false, [((mkRat (-76859) 250000), []), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (5073) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 395, (mkRat (257417) 1000000)⟩, ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 36, (mkRat (93) 1000)⟩, ⟨.record 6, (mkRat (118822340571) 125000000000)⟩, ⟨.record 393, (mkRat (40669) 50000)⟩, ⟨.record 386, (mkRat (73823) 250000)⟩, ⟨.record 394, (mkRat (76847) 200000)⟩⟩, true, ⟨.record 40, (mkRat (197694407963) 200000000000)⟩⟩, [((mkRat (-173138891821) 125000000000), []), ((mkRat (173138891821) 125000000000), [2, 3]), ((mkRat (-173138891821) 125000000000), [2, 12]), ((mkRat (-197694407963) 200000000000), [3, 13]), ((mkRat (197694407963) 200000000000), [12]), ((mkRat (173138891821) 125000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2717) 5000)), ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 36, (mkRat (93) 1000)⟩, ⟨.record 386, (mkRat (73823) 250000)⟩, ⟨.record 395, (mkRat (257417) 1000000)⟩, ⟨.record 391, (mkRat (2149) 6250)⟩, ⟨.record 6, (mkRat (118822340571) 125000000000)⟩, ⟨.record 44, (mkRat (34224966017) 40000000000)⟩⟩, true, ⟨.record 390, (mkRat (19979) 40000)⟩⟩, [((mkRat (-925349814143) 1000000000000), []), ((mkRat (925349814143) 1000000000000), [2, 3]), ((mkRat (-1424824814143) 1000000000000), [3, 11]), ((mkRat (1424824814143) 1000000000000), [10])]⟩,
    ⟨.endpoint 21 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 1, true, ((mkRat (102293) 250000))⟩,
    ⟨0, 2, true, ((mkRat (56593) 500000))⟩,
    ⟨1, 0, true, ((mkRat (441113) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (25469) 250000))⟩,
    ⟨3, 1, false, ((mkRat (816409) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (13589) 62500))⟩,
    ⟨4, 8, true, ((mkRat (221113) 250000))⟩,
    ⟨4, 9, true, ((mkRat (885907) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (326663) 500000))⟩,
    ⟨6, 11, false, ((mkRat (650331) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (393451) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (55499) 125000))⟩,
    ⟨9, 12, false, ((mkRat (330323) 500000))⟩,
    ⟨10, 12, true, ((mkRat (201947) 500000))⟩,
    ⟨11, 7, true, ((mkRat (3794) 15625))⟩,
    ⟨12, 7, false, ((mkRat (603187) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (109679) 125000))⟩,
    ⟨14, 6, true, ((mkRat (63363) 200000))⟩,
    ⟨15, 10, true, ((mkRat (10241) 15625))⟩,
    ⟨16, 13, true, ((mkRat (319089) 500000))⟩,
    ⟨17, 10, true, ((mkRat (674493) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (113913) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (108391) 500000))⟩,
    ⟨4, 8, true, ((mkRat (442547) 500000))⟩,
    ⟨4, 9, true, ((mkRat (443317) 500000))⟩,
    ⟨18, 0, false, ((mkRat (912637) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (653041) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (179009) 200000))⟩,
    ⟨7, 11, true, ((mkRat (19709) 50000))⟩,
    ⟨8, 0, true, ((mkRat (88807) 200000))⟩,
    ⟨9, 12, false, ((mkRat (41273) 62500))⟩,
    ⟨10, 12, true, ((mkRat (25283) 62500))⟩,
    ⟨11, 7, true, ((mkRat (243431) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (602509) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (877329) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (317023) 1000000))⟩,
    ⟨16, 13, true, ((mkRat (159699) 250000))⟩,
    ⟨17, 10, true, ((mkRat (674567) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (50951) 500000))⟩,
    ⟨4, 2, false, ((mkRat (28407) 125000))⟩,
    ⟨4, 8, true, ((mkRat (2766) 3125))⟩,
    ⟨4, 9, true, ((mkRat (886657) 1000000))⟩,
    ⟨6, 11, false, ((mkRat (8129) 12500))⟩,
    ⟨10, 12, true, ((mkRat (80931) 200000))⟩,
    ⟨11, 7, true, ((mkRat (243523) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (150589) 250000))⟩,
    ⟨14, 6, true, ((mkRat (158543) 500000))⟩],
    [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]⟩⟩

def mmpm_node_rpmmmmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rpmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmmmStage0SignData1 : List SignStep := (mmpm_node_rpmmmmStage0.signs.drop 0).take 8
def mmpm_node_rpmmmmStage0Facts1 : List SFact := mmpm_node_rpmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage0Facts0
theorem mmpm_node_rpmmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts0 mmpm_node_rpmmmmStage0SignData1 = some mmpm_node_rpmmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rpmmmmStage0SignData2 : List SignStep := (mmpm_node_rpmmmmStage0.signs.drop 8).take 8
def mmpm_node_rpmmmmStage0Facts2 : List SFact := mmpm_node_rpmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage0Facts1
theorem mmpm_node_rpmmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts1 mmpm_node_rpmmmmStage0SignData2 = some mmpm_node_rpmmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rpmmmmStage0SignData3 : List SignStep := (mmpm_node_rpmmmmStage0.signs.drop 16).take 8
def mmpm_node_rpmmmmStage0Facts3 : List SFact := mmpm_node_rpmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage0Facts2
theorem mmpm_node_rpmmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts2 mmpm_node_rpmmmmStage0SignData3 = some mmpm_node_rpmmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rpmmmmStage0SignData4 : List SignStep := (mmpm_node_rpmmmmStage0.signs.drop 24).take 7
def mmpm_node_rpmmmmStage0Facts4 : List SFact := mmpm_node_rpmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage0Facts3
theorem mmpm_node_rpmmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts3 mmpm_node_rpmmmmStage0SignData4 = some mmpm_node_rpmmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts0 mmpm_node_rpmmmmStage0.signs = some mmpm_node_rpmmmmStage0Facts4 := by
  let chunks := mmpm_node_rpmmmmStage0SignData1 ++ (mmpm_node_rpmmmmStage0SignData2 ++ (mmpm_node_rpmmmmStage0SignData3 ++ (mmpm_node_rpmmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts0 steps = some mmpm_node_rpmmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rpmmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rpmmmmStage0Signs3_checked (mmpm_node_rpmmmmStage0Signs4_checked))))

theorem mmpm_node_rpmmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds6_checked :
    (listSlice mmpm_node_rpmmmmStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Seeds_checked : mmpm_node_rpmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage0Seeds0_checked, mmpm_node_rpmmmmStage0Seeds1_checked, mmpm_node_rpmmmmStage0Seeds2_checked, mmpm_node_rpmmmmStage0Seeds3_checked, mmpm_node_rpmmmmStage0Seeds4_checked, mmpm_node_rpmmmmStage0Seeds5_checked, mmpm_node_rpmmmmStage0Seeds6_checked]

def mmpm_node_rpmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (63494660233) 500000000000))⟩,
    ⟨134, true, ((mkRat (4784799299) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨23, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (314549183877) 500000000000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨38, false, ((mkRat (269683) 500000))⟩,
    ⟨346, true, ((mkRat (119369) 1000000))⟩,
    ⟨139, true, ((mkRat (33211) 250000))⟩,
    ⟨138, true, ((mkRat (67097) 500000))⟩,
    ⟨348, true, ((mkRat (7983) 62500))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨46, true, ((mkRat (51763) 250000))⟩,
    ⟨789, true, ((mkRat (24053) 250000))⟩,
    ⟨36, true, ((mkRat (20871) 125000))⟩,
    ⟨678, true, ((mkRat (56157) 500000))⟩,
    ⟨349, true, ((mkRat (16903) 125000))⟩,
    ⟨16, true, ((mkRat (146941) 1000000))⟩,
    ⟨19, true, ((mkRat (23537) 125000))⟩,
    ⟨139, true, ((mkRat (35729) 200000))⟩,
    ⟨189, true, ((mkRat (110617) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨48, true, ((mkRat (107307) 200000))⟩,
    ⟨38, true, ((mkRat (43229) 200000))⟩,
    ⟨78, true, ((mkRat (149157) 500000))⟩,
    ⟨178, true, ((mkRat (299829) 1000000))⟩,
    ⟨234, true, ((mkRat (305369) 1000000))⟩,
    ⟨367, true, ((mkRat (149157) 500000))⟩,
    ⟨379, true, ((mkRat (70553) 250000))⟩,
    ⟨346, true, ((mkRat (63351) 500000))⟩,
    ⟨468, true, ((mkRat (71779) 500000))⟩,
    ⟨39, false, ((mkRat (822677) 1000000))⟩,
    ⟨689, true, ((mkRat (116811) 1000000))⟩,
    ⟨46, true, ((mkRat (57661) 250000))⟩,
    ⟨38, false, ((mkRat (130013) 250000))⟩,
    ⟨148, true, ((mkRat (11741) 100000))⟩,
    ⟨789, true, ((mkRat (20373) 200000))⟩,
    ⟨146, true, ((mkRat (10143) 100000))⟩,
    ⟨236, true, ((mkRat (28993) 250000))⟩,
    ⟨18, false, ((mkRat (164381) 200000))⟩,
    ⟨39, false, ((mkRat (410413) 500000))⟩,
    ⟨479, true, ((mkRat (25259) 250000))⟩,
    ⟨16, true, ((mkRat (75759) 500000))⟩,
    ⟨169, true, ((mkRat (127097) 1000000))⟩,
    ⟨379, false, ((mkRat (285577) 500000))⟩,
    ⟨138, true, ((mkRat (142091) 1000000))⟩,
    ⟨168, true, ((mkRat (64419) 500000))⟩,
    ⟨348, true, ((mkRat (135021) 1000000))⟩,
    ⟨139, true, ((mkRat (118097) 500000))⟩,
    ⟨169, true, ((mkRat (135081) 1000000))⟩,
    ⟨349, true, ((mkRat (136441) 1000000))⟩,
    ⟨369, true, ((mkRat (132313) 1000000))⟩,
    ⟨89, true, ((mkRat (302811) 1000000))⟩,
    ⟨167, true, ((mkRat (321081) 1000000))⟩,
    ⟨38, true, ((mkRat (231423) 1000000))⟩,
    ⟨348, true, ((mkRat (18237) 125000))⟩,
    ⟨346, true, ((mkRat (127461) 1000000))⟩,
    ⟨49, true, ((mkRat (48429) 200000))⟩,
    ⟨349, true, ((mkRat (71827) 500000))⟩,
    ⟨789, true, ((mkRat (53749) 500000))⟩,
    ⟨36, true, ((mkRat (34749) 200000))⟩,
    ⟨678, true, ((mkRat (117341) 1000000))⟩,
    ⟨13, true, ((mkRat (418263) 1000000))⟩,
    ⟨48, true, ((mkRat (574017) 1000000))⟩,
    ⟨38, true, ((mkRat (234313) 1000000))⟩,
    ⟨49, true, ((mkRat (271001) 1000000))⟩,
    ⟨78, true, ((mkRat (303341) 1000000))⟩,
    ⟨234, true, ((mkRat (336433) 1000000))⟩,
    ⟨478, false, ((mkRat (284259) 500000))⟩,
    ⟨367, true, ((mkRat (303341) 1000000))⟩,
    ⟨379, true, ((mkRat (146749) 500000))⟩,
    ⟨346, true, ((mkRat (127941) 1000000))⟩,
    ⟨468, true, ((mkRat (42109) 250000))⟩,
    ⟨689, true, ((mkRat (60061) 500000))⟩,
    ⟨46, true, ((mkRat (236079) 1000000))⟩,
    ⟨38, false, ((mkRat (20601) 40000))⟩,
    ⟨148, true, ((mkRat (117821) 1000000))⟩,
    ⟨478, true, ((mkRat (305567) 1000000))⟩,
    ⟨146, true, ((mkRat (101449) 1000000))⟩,
    ⟨236, true, ((mkRat (29833) 250000))⟩,
    ⟨39, false, ((mkRat (820479) 1000000))⟩,
    ⟨479, true, ((mkRat (25551) 250000))⟩,
    ⟨16, true, ((mkRat (153027) 1000000))⟩,
    ⟨38, true, ((mkRat (120633) 500000))⟩,
    ⟨169, true, ((mkRat (136651) 1000000))⟩,
    ⟨379, false, ((mkRat (140389) 250000))⟩,
    ⟨138, true, ((mkRat (3081) 20000))⟩,
    ⟨168, true, ((mkRat (138001) 1000000))⟩,
    ⟨139, true, ((mkRat (122467) 500000))⟩,
    ⟨169, true, ((mkRat (35987) 250000))⟩,
    ⟨369, true, ((mkRat (26803) 200000))⟩,
    ⟨89, true, ((mkRat (153061) 500000))⟩,
    ⟨167, true, ((mkRat (82487) 250000))⟩,
    ⟨348, true, ((mkRat (37429) 250000))⟩,
    ⟨346, true, ((mkRat (64199) 500000))⟩,
    ⟨349, true, ((mkRat (29951) 200000))⟩,
    ⟨789, true, ((mkRat (110053) 1000000))⟩,
    ⟨36, true, ((mkRat (44159) 250000))⟩,
    ⟨678, true, ((mkRat (59317) 500000))⟩,
    ⟨13, true, ((mkRat (422663) 1000000))⟩,
    ⟨48, true, ((mkRat (36429) 62500))⟩,
    ⟨49, true, ((mkRat (277449) 1000000))⟩,
    ⟨78, true, ((mkRat (152317) 500000))⟩,
    ⟨234, true, ((mkRat (34073) 100000))⟩,
    ⟨478, false, ((mkRat (282349) 500000))⟩,
    ⟨367, true, ((mkRat (152317) 500000))⟩,
    ⟨379, true, ((mkRat (296053) 1000000))⟩,
    ⟨346, true, ((mkRat (128469) 1000000))⟩,
    ⟨468, true, ((mkRat (170319) 1000000))⟩,
    ⟨689, true, ((mkRat (15083) 125000))⟩,
    ⟨46, true, ((mkRat (238397) 1000000))⟩,
    ⟨38, false, ((mkRat (128433) 250000))⟩,
    ⟨148, true, ((mkRat (117927) 1000000))⟩,
    ⟨248, false, ((mkRat (685907) 1000000))⟩,
    ⟨478, true, ((mkRat (38319) 125000))⟩,
    ⟨146, true, ((mkRat (25363) 250000))⟩,
    ⟨236, true, ((mkRat (119797) 1000000))⟩,
    ⟨39, false, ((mkRat (410213) 500000))⟩,
    ⟨479, true, ((mkRat (102469) 1000000))⟩,
    ⟨16, true, ((mkRat (30741) 200000))⟩,
    ⟨38, true, ((mkRat (61181) 250000))⟩,
    ⟨379, false, ((mkRat (55519) 100000))⟩,
    ⟨138, true, ((mkRat (157281) 1000000))⟩,
    ⟨168, true, ((mkRat (5649) 40000))⟩,
    ⟨139, true, ((mkRat (247679) 1000000))⟩,
    ⟨169, true, ((mkRat (1463) 10000))⟩,
    ⟨369, true, ((mkRat (67383) 500000))⟩,
    ⟨18, true, ((mkRat (38793) 100000))⟩,
    ⟨89, true, ((mkRat (38333) 125000))⟩,
    ⟨167, true, ((mkRat (3323) 10000))⟩,
    ⟨348, true, ((mkRat (152151) 1000000))⟩,
    ⟨346, true, ((mkRat (402) 3125))⟩,
    ⟨349, true, ((mkRat (9479) 62500))⟩,
    ⟨789, true, ((mkRat (55331) 500000))⟩,
    ⟨36, true, ((mkRat (178613) 1000000))⟩,
    ⟨16, true, ((mkRat (76963) 500000))⟩,
    ⟨678, true, ((mkRat (23821) 200000))⟩,
    ⟨13, true, ((mkRat (425539) 1000000))⟩,
    ⟨48, true, ((mkRat (18331) 31250))⟩,
    ⟨49, true, ((mkRat (279411) 1000000))⟩,
    ⟨78, true, ((mkRat (61021) 200000))⟩,
    ⟨234, true, ((mkRat (341437) 1000000))⟩,
    ⟨478, false, ((mkRat (562263) 1000000))⟩,
    ⟨367, true, ((mkRat (61021) 200000))⟩,
    ⟨379, true, ((mkRat (148331) 500000))⟩,
    ⟨346, true, ((mkRat (128831) 1000000))⟩,
    ⟨468, true, ((mkRat (85607) 500000))⟩,
    ⟨689, true, ((mkRat (30203) 250000))⟩,
    ⟨46, true, ((mkRat (119991) 500000))⟩,
    ⟨38, false, ((mkRat (513261) 1000000))⟩,
    ⟨148, true, ((mkRat (58983) 500000))⟩,
    ⟨248, false, ((mkRat (85723) 125000))⟩,
    ⟨478, true, ((mkRat (306911) 1000000))⟩,
    ⟨146, true, ((mkRat (101453) 1000000))⟩,
    ⟨236, true, ((mkRat (119873) 1000000))⟩,
    ⟨39, false, ((mkRat (820409) 1000000))⟩,
    ⟨479, true, ((mkRat (25633) 250000))⟩,
    ⟨16, true, ((mkRat (3083) 20000))⟩,
    ⟨38, true, ((mkRat (15433) 62500))⟩,
    ⟨379, false, ((mkRat (276609) 500000))⟩,
    ⟨138, true, ((mkRat (158303) 1000000))⟩,
    ⟨168, true, ((mkRat (35547) 250000))⟩,
    ⟨139, true, ((mkRat (248733) 1000000))⟩,
    ⟨169, true, ((mkRat (18383) 125000))⟩,
    ⟨18, true, ((mkRat (194669) 500000))⟩,
    ⟨89, true, ((mkRat (76703) 250000))⟩,
    ⟨167, true, ((mkRat (41633) 125000))⟩,
    ⟨234, true, ((mkRat (42713) 125000))⟩,
    ⟨348, true, ((mkRat (153131) 1000000))⟩,
    ⟨349, true, ((mkRat (152329) 1000000))⟩,
    ⟨789, true, ((mkRat (887) 8000))⟩,
    ⟨36, true, ((mkRat (179811) 1000000))⟩,
    ⟨16, true, ((mkRat (154719) 1000000))⟩,
    ⟨678, true, ((mkRat (119317) 1000000))⟩,
    ⟨48, true, ((mkRat (588043) 1000000))⟩,
    ⟨49, true, ((mkRat (280093) 1000000))⟩,
    ⟨78, true, ((mkRat (305317) 1000000))⟩,
    ⟨478, false, ((mkRat (561283) 1000000))⟩,
    ⟨367, true, ((mkRat (305317) 1000000))⟩,
    ⟨379, true, ((mkRat (19) 64))⟩,
    ⟨346, true, ((mkRat (2581) 20000))⟩,
    ⟨468, true, ((mkRat (34317) 200000))⟩,
    ⟨689, true, ((mkRat (120879) 1000000))⟩,
    ⟨46, true, ((mkRat (240943) 1000000))⟩,
    ⟨38, false, ((mkRat (513049) 1000000))⟩,
    ⟨148, true, ((mkRat (117983) 1000000))⟩,
    ⟨248, false, ((mkRat (685729) 1000000))⟩,
    ⟨478, true, ((mkRat (4798) 15625))⟩,
    ⟨236, true, ((mkRat (59951) 500000))⟩,
    ⟨39, false, ((mkRat (820403) 1000000))⟩,
    ⟨49, false, ((mkRat (152577) 250000))⟩,
    ⟨479, true, ((mkRat (51277) 500000))⟩,
    ⟨38, true, ((mkRat (49563) 200000))⟩,
    ⟨379, false, ((mkRat (552531) 1000000))⟩,
    ⟨138, true, ((mkRat (158677) 1000000))⟩,
    ⟨168, true, ((mkRat (71253) 500000))⟩,
    ⟨139, true, ((mkRat (249133) 1000000))⟩,
    ⟨169, true, ((mkRat (147329) 1000000))⟩,
    ⟨369, true, ((mkRat (1353) 10000))⟩,
    ⟨18, true, ((mkRat (15609) 40000))⟩,
    ⟨89, true, ((mkRat (306879) 1000000))⟩,
    ⟨167, true, ((mkRat (333329) 1000000))⟩,
    ⟨234, true, ((mkRat (5343) 15625))⟩,
    ⟨348, true, ((mkRat (153497) 1000000))⟩,
    ⟨134, true, ((mkRat (10481) 62500))⟩,
    ⟨349, true, ((mkRat (15257) 100000))⟩,
    ⟨789, true, ((mkRat (27743) 250000))⟩,
    ⟨36, true, ((mkRat (36069) 200000))⟩,
    ⟨16, true, ((mkRat (155041) 1000000))⟩,
    ⟨678, true, ((mkRat (119447) 1000000))⟩,
    ⟨48, true, ((mkRat (588621) 1000000))⟩,
    ⟨49, true, ((mkRat (14017) 50000))⟩,
    ⟨78, true, ((mkRat (305447) 1000000))⟩,
    ⟨478, false, ((mkRat (560917) 1000000))⟩,
    ⟨367, true, ((mkRat (305447) 1000000))⟩,
    ⟨379, true, ((mkRat (74243) 250000))⟩,
    ⟨346, true, ((mkRat (129171) 1000000))⟩,
    ⟨468, true, ((mkRat (17173) 100000))⟩,
    ⟨689, true, ((mkRat (60457) 500000))⟩,
    ⟨46, true, ((mkRat (241371) 1000000))⟩,
    ⟨38, false, ((mkRat (512919) 1000000))⟩,
    ⟨148, true, ((mkRat (59017) 500000))⟩,
    ⟨248, false, ((mkRat (137139) 200000))⟩,
    ⟨478, true, ((mkRat (307171) 1000000))⟩,
    ⟨146, true, ((mkRat (101467) 1000000))⟩,
    ⟨236, true, ((mkRat (119929) 1000000))⟩,
    ⟨39, false, ((mkRat (2051) 2500))⟩,
    ⟨49, false, ((mkRat (610157) 1000000))⟩,
    ⟨479, true, ((mkRat (25641) 250000))⟩,
    ⟨38, true, ((mkRat (124073) 500000))⟩,
    ⟨379, false, ((mkRat (13807) 25000))⟩,
    ⟨138, true, ((mkRat (4963) 31250))⟩,
    ⟨168, true, ((mkRat (71309) 500000))⟩,
    ⟨139, true, ((mkRat (124653) 500000))⟩,
    ⟨169, true, ((mkRat (73717) 500000))⟩,
    ⟨369, true, ((mkRat (135379) 1000000))⟩,
    ⟨18, true, ((mkRat (390659) 1000000))⟩,
    ⟨89, true, ((mkRat (153457) 500000))⟩,
    ⟨167, true, ((mkRat (166717) 500000))⟩,
    ⟨234, true, ((mkRat (3421) 10000))⟩,
    ⟨348, true, ((mkRat (4801) 31250))⟩,
    ⟨134, true, ((mkRat (6711) 40000))⟩,
    ⟨349, true, ((mkRat (76329) 500000))⟩,
    ⟨789, true, ((mkRat (11103) 100000))⟩,
    ⟨36, true, ((mkRat (45139) 250000))⟩,
    ⟨16, true, ((mkRat (77587) 500000))⟩,
    ⟨678, true, ((mkRat (59757) 500000))⟩,
    ⟨48, true, ((mkRat (294443) 500000))⟩,
    ⟨49, true, ((mkRat (280431) 1000000))⟩,
    ⟨78, true, ((mkRat (152757) 500000))⟩,
    ⟨478, false, ((mkRat (280391) 500000))⟩,
    ⟨367, true, ((mkRat (152757) 500000))⟩,
    ⟨379, true, ((mkRat (29703) 100000))⟩,
    ⟨346, true, ((mkRat (5169) 40000))⟩,
    ⟨468, true, ((mkRat (85911) 500000))⟩,
    ⟨689, true, ((mkRat (12093) 100000))⟩,
    ⟨46, true, ((mkRat (12077) 50000))⟩,
    ⟨38, false, ((mkRat (128213) 250000))⟩,
    ⟨148, true, ((mkRat (59033) 500000))⟩,
    ⟨248, false, ((mkRat (342839) 500000))⟩,
    ⟨478, true, ((mkRat (153611) 500000))⟩,
    ⟨146, true, ((mkRat (25369) 250000))⟩,
    ⟨236, true, ((mkRat (23989) 200000))⟩,
    ⟨39, false, ((mkRat (820399) 1000000))⟩,
    ⟨49, false, ((mkRat (76259) 125000))⟩,
    ⟨479, true, ((mkRat (10257) 100000))⟩,
    ⟨38, true, ((mkRat (62067) 250000))⟩,
    ⟨379, false, ((mkRat (276093) 500000))⟩,
    ⟨138, true, ((mkRat (158873) 1000000))⟩,
    ⟨168, true, ((mkRat (71331) 500000))⟩,
    ⟨139, true, ((mkRat (12469) 50000))⟩,
    ⟨169, true, ((mkRat (147477) 1000000))⟩,
    ⟨369, true, ((mkRat (27083) 200000))⟩,
    ⟨18, true, ((mkRat (97709) 250000))⟩,
    ⟨89, true, ((mkRat (30693) 100000))⟩,
    ⟨167, true, ((mkRat (333477) 1000000))⟩,
    ⟨234, true, ((mkRat (34217) 100000))⟩,
    ⟨348, true, ((mkRat (153681) 1000000))⟩,
    ⟨134, true, ((mkRat (167811) 1000000))⟩,
    ⟨349, true, ((mkRat (152691) 1000000))⟩,
    ⟨789, true, ((mkRat (111059) 1000000))⟩,
    ⟨36, true, ((mkRat (45159) 250000))⟩,
    ⟨16, true, ((mkRat (38807) 250000))⟩,
    ⟨678, true, ((mkRat (14943) 125000))⟩,
    ⟨48, true, ((mkRat (294501) 500000))⟩,
    ⟨49, true, ((mkRat (56093) 200000))⟩,
    ⟨78, true, ((mkRat (38193) 125000))⟩,
    ⟨478, false, ((mkRat (560733) 1000000))⟩,
    ⟨367, true, ((mkRat (38193) 125000))⟩,
    ⟨379, true, ((mkRat (297059) 1000000))⟩,
    ⟨346, true, ((mkRat (129247) 1000000))⟩,
    ⟨468, true, ((mkRat (42967) 250000))⟩,
    ⟨689, true, ((mkRat (120937) 1000000))⟩,
    ⟨46, true, ((mkRat (60401) 250000))⟩,
    ⟨38, false, ((mkRat (256411) 500000))⟩,
    ⟨148, true, ((mkRat (118081) 1000000))⟩,
    ⟨248, false, ((mkRat (68567) 100000))⟩,
    ⟨478, true, ((mkRat (61449) 200000))⟩,
    ⟨146, true, ((mkRat (2537) 25000))⟩,
    ⟨236, true, ((mkRat (7497) 62500))⟩,
    ⟨49, false, ((mkRat (61003) 100000))⟩,
    ⟨479, true, ((mkRat (102573) 1000000))⟩,
    ⟨38, true, ((mkRat (248313) 1000000))⟩,
    ⟨379, false, ((mkRat (11043) 20000))⟩,
    ⟨138, true, ((mkRat (31779) 200000))⟩,
    ⟨168, true, ((mkRat (142679) 1000000))⟩,
    ⟨139, true, ((mkRat (24941) 100000))⟩,
    ⟨169, true, ((mkRat (73747) 500000))⟩,
    ⟨369, true, ((mkRat (13543) 100000))⟩,
    ⟨18, true, ((mkRat (390907) 1000000))⟩,
    ⟨89, true, ((mkRat (306937) 1000000))⟩,
    ⟨167, true, ((mkRat (166747) 500000))⟩,
    ⟨234, true, ((mkRat (342199) 1000000))⟩,
    ⟨348, true, ((mkRat (153699) 1000000))⟩,
    ⟨134, true, ((mkRat (41957) 250000))⟩,
    ⟨349, true, ((mkRat (76351) 500000))⟩,
    ⟨789, true, ((mkRat (111073) 1000000))⟩,
    ⟨36, true, ((mkRat (36133) 200000))⟩,
    ⟨16, true, ((mkRat (621) 4000))⟩,
    ⟨678, true, ((mkRat (29889) 250000))⟩,
    ⟨48, true, ((mkRat (11781) 20000))⟩,
    ⟨49, true, ((mkRat (70119) 250000))⟩,
    ⟨78, true, ((mkRat (76389) 250000))⟩,
    ⟨478, false, ((mkRat (112143) 200000))⟩,
    ⟨367, true, ((mkRat (76389) 250000))⟩,
    ⟨379, true, ((mkRat (297073) 1000000))⟩,
    ⟨346, true, ((mkRat (16157) 125000))⟩,
    ⟨468, true, ((mkRat (10743) 62500))⟩,
    ⟨469, true, ((mkRat (15693) 125000))⟩,
    ⟨689, true, ((mkRat (6047) 50000))⟩,
    ⟨46, true, ((mkRat (60407) 250000))⟩,
    ⟨38, false, ((mkRat (51281) 100000))⟩,
    ⟨248, false, ((mkRat (685667) 1000000))⟩,
    ⟨478, true, ((mkRat (153627) 500000))⟩,
    ⟨146, true, ((mkRat (50741) 500000))⟩,
    ⟨236, true, ((mkRat (23991) 200000))⟩,
    ⟨49, false, ((mkRat (610011) 1000000))⟩,
    ⟨479, true, ((mkRat (51287) 500000))⟩,
    ⟨38, true, ((mkRat (248329) 1000000))⟩,
    ⟨379, false, ((mkRat (276069) 500000))⟩,
    ⟨138, true, ((mkRat (19863) 125000))⟩,
    ⟨168, true, ((mkRat (71343) 500000))⟩,
    ⟨139, true, ((mkRat (124711) 500000))⟩,
    ⟨169, true, ((mkRat (147501) 1000000))⟩,
    ⟨18, true, ((mkRat (48867) 125000))⟩,
    ⟨89, true, ((mkRat (15347) 50000))⟩,
    ⟨167, true, ((mkRat (333501) 1000000))⟩,
    ⟨234, true, ((mkRat (342211) 1000000))⟩,
    ⟨467, true, ((mkRat (160559) 500000))⟩,
    ⟨348, true, ((mkRat (76853) 500000))⟩,
    ⟨134, true, ((mkRat (33567) 200000))⟩,
    ⟨349, true, ((mkRat (152707) 1000000))⟩,
    ⟨789, true, ((mkRat (55539) 500000))⟩,
    ⟨36, true, ((mkRat (45169) 250000))⟩,
    ⟨16, true, ((mkRat (155259) 1000000))⟩,
    ⟨678, true, ((mkRat (119561) 1000000))⟩,
    ⟨13, true, ((mkRat (85787) 200000))⟩,
    ⟨18, true, ((mkRat (78189) 200000))⟩,
    ⟨24, false, ((mkRat (214053) 250000))⟩,
    ⟨48, true, ((mkRat (589069) 1000000))⟩,
    ⟨49, true, ((mkRat (280481) 1000000))⟩,
    ⟨78, true, ((mkRat (305561) 1000000))⟩,
    ⟨367, true, ((mkRat (305561) 1000000))⟩,
    ⟨379, true, ((mkRat (148539) 500000))⟩,
    ⟨346, true, ((mkRat (129259) 1000000))⟩,
    ⟨26, true, ((mkRat (304) 3125))⟩,
    ⟨38, false, ((mkRat (102561) 200000))⟩,
    ⟨348, false, ((mkRat (178779) 500000))⟩,
    ⟨478, true, ((mkRat (153629) 500000))⟩,
    ⟨349, false, ((mkRat (50177) 125000))⟩,
    ⟨479, true, ((mkRat (4103) 40000))⟩,
    ⟨38, true, ((mkRat (49667) 200000))⟩]
theorem mmpm_node_rpmmmmStage0Records_eq : mmpm_node_rpmmmmStage0Records = mmpm_node_rpmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmStage0Area0_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area1_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area2_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area3_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area4_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area5_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area6_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area7_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area8_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area9_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area10_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area11_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area12_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area13_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area14_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area15_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area16_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area17_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area18_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area19_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area20_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area21_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area22_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area23_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area24_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area25_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area26_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area27_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area28_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area29_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area30_checked :
    mmpm_node_rpmmmmStage0.area.checkSlice .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records (360,7) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Area_checked :
    mmpm_node_rpmmmmStage0.area.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 7)] mmpm_node_rpmmmmStage0Records_eq (by decide +kernel) mmpm_node_rpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage0Area0_checked, mmpm_node_rpmmmmStage0Area1_checked, mmpm_node_rpmmmmStage0Area2_checked, mmpm_node_rpmmmmStage0Area3_checked, mmpm_node_rpmmmmStage0Area4_checked, mmpm_node_rpmmmmStage0Area5_checked, mmpm_node_rpmmmmStage0Area6_checked, mmpm_node_rpmmmmStage0Area7_checked, mmpm_node_rpmmmmStage0Area8_checked, mmpm_node_rpmmmmStage0Area9_checked, mmpm_node_rpmmmmStage0Area10_checked, mmpm_node_rpmmmmStage0Area11_checked, mmpm_node_rpmmmmStage0Area12_checked, mmpm_node_rpmmmmStage0Area13_checked, mmpm_node_rpmmmmStage0Area14_checked, mmpm_node_rpmmmmStage0Area15_checked, mmpm_node_rpmmmmStage0Area16_checked, mmpm_node_rpmmmmStage0Area17_checked, mmpm_node_rpmmmmStage0Area18_checked, mmpm_node_rpmmmmStage0Area19_checked, mmpm_node_rpmmmmStage0Area20_checked, mmpm_node_rpmmmmStage0Area21_checked, mmpm_node_rpmmmmStage0Area22_checked, mmpm_node_rpmmmmStage0Area23_checked, mmpm_node_rpmmmmStage0Area24_checked, mmpm_node_rpmmmmStage0Area25_checked, mmpm_node_rpmmmmStage0Area26_checked, mmpm_node_rpmmmmStage0Area27_checked, mmpm_node_rpmmmmStage0Area28_checked, mmpm_node_rpmmmmStage0Area29_checked, mmpm_node_rpmmmmStage0Area30_checked]

theorem mmpm_node_rpmmmmStage0Factors0_checked :
    (listSlice mmpm_node_rpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Factors1_checked :
    (listSlice mmpm_node_rpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Factors2_checked :
    (listSlice mmpm_node_rpmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Factors3_checked :
    (listSlice mmpm_node_rpmmmmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Factors_checked : mmpm_node_rpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage0Factors0_checked, mmpm_node_rpmmmmStage0Factors1_checked, mmpm_node_rpmmmmStage0Factors2_checked, mmpm_node_rpmmmmStage0Factors3_checked]

def mmpm_node_rpmmmmStage0CutData1 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmmmStage0CutBox1 : Box := [((mkRat (85787) 200000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (131989) 200000)), ((mkRat (118377) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0CutData1 = some mmpm_node_rpmmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData2 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmmmStage0CutBox2 : Box := [((mkRat (85787) 200000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3387) 20000), (mkRat (131989) 200000)), ((mkRat (118377) 1000000), (mkRat (80329) 125000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (614439) 1000000), (mkRat (448253) 500000)), ((mkRat (375989) 1000000), (mkRat (82257) 125000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rpmmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox1 mmpm_node_rpmmmmStage0CutData2 = some mmpm_node_rpmmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData3 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmmmStage0CutBox3 : Box := [((mkRat (109019) 250000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3387) 20000), (mkRat (131989) 200000)), ((mkRat (118377) 1000000), (mkRat (80329) 125000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (614439) 1000000), (mkRat (448253) 500000)), ((mkRat (375989) 1000000), (mkRat (82257) 125000)), ((mkRat (385537) 1000000), (mkRat (334693) 500000)), ((mkRat (601997) 1000000), (mkRat (442923) 500000))]
theorem mmpm_node_rpmmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox2 mmpm_node_rpmmmmStage0CutData3 = some mmpm_node_rpmmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData4 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmmmStage0CutBox4 : Box := [((mkRat (109019) 250000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19011) 62500), (mkRat (131989) 200000)), ((mkRat (211531) 1000000), (mkRat (80329) 125000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (614439) 1000000), (mkRat (448253) 500000)), ((mkRat (375989) 1000000), (mkRat (82257) 125000)), ((mkRat (385537) 1000000), (mkRat (334693) 500000)), ((mkRat (601997) 1000000), (mkRat (87949) 100000))]
theorem mmpm_node_rpmmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox3 mmpm_node_rpmmmmStage0CutData4 = some mmpm_node_rpmmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData5 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmmmStage0CutBox5 : Box := [((mkRat (109019) 250000), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19011) 62500), (mkRat (131989) 200000)), ((mkRat (211531) 1000000), (mkRat (159551) 250000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (65377) 100000), (mkRat (448253) 500000)), ((mkRat (375989) 1000000), (mkRat (82257) 125000)), ((mkRat (385537) 1000000), (mkRat (334693) 500000)), ((mkRat (307211) 500000), (mkRat (87949) 100000))]
theorem mmpm_node_rpmmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox4 mmpm_node_rpmmmmStage0CutData5 = some mmpm_node_rpmmmmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData6 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmmmStage0CutBox6 : Box := [((mkRat (109019) 250000), (mkRat (912971) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (113169) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19011) 62500), (mkRat (131989) 200000)), ((mkRat (211531) 1000000), (mkRat (159551) 250000)), ((mkRat (883999) 1000000), 1), ((mkRat (442757) 500000), 1), ((mkRat (65377) 100000), (mkRat (448253) 500000)), ((mkRat (375989) 1000000), (mkRat (82257) 125000)), ((mkRat (385537) 1000000), (mkRat (334693) 500000)), ((mkRat (307211) 500000), (mkRat (87949) 100000))]
theorem mmpm_node_rpmmmmStage0Cut6_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox5 mmpm_node_rpmmmmStage0CutData6 = some mmpm_node_rpmmmmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData7 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmmmStage0CutBox7 : Box := [((mkRat (87349) 200000), (mkRat (912971) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (113169) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19011) 62500), (mkRat (655447) 1000000)), ((mkRat (211531) 1000000), (mkRat (159551) 250000)), ((mkRat (883999) 1000000), 1), ((mkRat (442757) 500000), 1), ((mkRat (65377) 100000), (mkRat (895133) 1000000)), ((mkRat (96931) 250000), (mkRat (82257) 125000)), ((mkRat (385537) 1000000), (mkRat (166253) 250000)), ((mkRat (307211) 500000), (mkRat (87949) 100000))]
theorem mmpm_node_rpmmmmStage0Cut7_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox6 mmpm_node_rpmmmmStage0CutData7 = some mmpm_node_rpmmmmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData8 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmmmStage0CutBox8 : Box := [((mkRat (87349) 200000), (mkRat (912971) 1000000)), ((mkRat (6383) 15625), (mkRat (821779) 1000000)), ((mkRat (113169) 1000000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (19011) 62500), (mkRat (655447) 1000000)), ((mkRat (3682) 15625), (mkRat (122303) 200000)), ((mkRat (883999) 1000000), 1), ((mkRat (442757) 500000), 1), ((mkRat (65377) 100000), (mkRat (895133) 1000000)), ((mkRat (96931) 250000), (mkRat (82257) 125000)), ((mkRat (49467) 125000), (mkRat (166253) 250000)), ((mkRat (307211) 500000), (mkRat (877847) 1000000))]
theorem mmpm_node_rpmmmmStage0Cut8_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox7 mmpm_node_rpmmmmStage0CutData8 = some mmpm_node_rpmmmmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData9 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmmmStage0CutBox9 : Box := [((mkRat (87349) 200000), (mkRat (912971) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (45531) 200000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (313731) 1000000), (mkRat (655447) 1000000)), ((mkRat (3682) 15625), (mkRat (122303) 200000)), ((mkRat (883999) 1000000), 1), ((mkRat (442757) 500000), 1), ((mkRat (654961) 1000000), (mkRat (895133) 1000000)), ((mkRat (96931) 250000), (mkRat (82257) 125000)), ((mkRat (49467) 125000), (mkRat (166253) 250000)), ((mkRat (624531) 1000000), (mkRat (877847) 1000000))]
theorem mmpm_node_rpmmmmStage0Cut9_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox8 mmpm_node_rpmmmmStage0CutData9 = some mmpm_node_rpmmmmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData10 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rpmmmmStage0CutBox10 : Box := [((mkRat (87349) 200000), (mkRat (912869) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (28411) 125000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (313731) 1000000), (mkRat (655447) 1000000)), ((mkRat (3682) 15625), (mkRat (122303) 200000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (654961) 1000000), (mkRat (895133) 1000000)), ((mkRat (96931) 250000), (mkRat (328947) 500000)), ((mkRat (49467) 125000), (mkRat (166253) 250000)), ((mkRat (624531) 1000000), (mkRat (877847) 1000000))]
theorem mmpm_node_rpmmmmStage0Cut10_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox9 mmpm_node_rpmmmmStage0CutData10 = some mmpm_node_rpmmmmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData11 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rpmmmmStage0CutBox11 : Box := [((mkRat (87349) 200000), (mkRat (912869) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (28411) 125000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (313731) 1000000), (mkRat (655447) 1000000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (654961) 1000000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (328947) 500000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624531) 1000000), (mkRat (877813) 1000000))]
theorem mmpm_node_rpmmmmStage0Cut11_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox10 mmpm_node_rpmmmmStage0CutData11 = some mmpm_node_rpmmmmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rpmmmmStage0CutData12 : List Cut := (mmpm_node_rpmmmmStage0.coordinate.updates.drop 55).take 3
def mmpm_node_rpmmmmStage0CutBox12 : Box := [((mkRat (87349) 200000), (mkRat (912869) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (28411) 125000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (655447) 1000000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (328947) 500000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]
theorem mmpm_node_rpmmmmStage0Cut12_checked : fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0CutBox11 mmpm_node_rpmmmmStage0CutData12 = some mmpm_node_rpmmmmStage0CutBox12 := by
  decide +kernel

theorem mmpm_node_rpmmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0.coordinate.updates = some mmpm_node_rpmmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rpmmmmStage0CutData1 ++ (mmpm_node_rpmmmmStage0CutData2 ++ (mmpm_node_rpmmmmStage0CutData3 ++ (mmpm_node_rpmmmmStage0CutData4 ++ (mmpm_node_rpmmmmStage0CutData5 ++ (mmpm_node_rpmmmmStage0CutData6 ++ (mmpm_node_rpmmmmStage0CutData7 ++ (mmpm_node_rpmmmmStage0CutData8 ++ (mmpm_node_rpmmmmStage0CutData9 ++ (mmpm_node_rpmmmmStage0CutData10 ++ (mmpm_node_rpmmmmStage0CutData11 ++ (mmpm_node_rpmmmmStage0CutData12)))))))))))
  have hUpdates : chunks = mmpm_node_rpmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmmmStage0CutBox12 = mmpm_node_rpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0Input updates = some mmpm_node_rpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rpmmmmStage0Cut11_checked (mmpm_node_rpmmmmStage0Cut12_checked)))))))))))))

theorem mmpm_node_rpmmmmStage0Coordinate_checked :
    mmpm_node_rpmmmmStage0.coordinate.check .mmpm mmpm_node_rpmmmmStage0Input mmpm_node_rpmmmmStage0Facts4 mmpm_node_rpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmmmStage0Factors_checked mmpm_node_rpmmmmStage0Cuts_checked

theorem mmpm_node_rpmmmmStage0_checked : mmpm_node_rpmmmmStage0.check .mmpm mmpm_node_rpmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmmmStage0Signs_checked mmpm_node_rpmmmmStage0Area_checked (mmpm_node_rpmmmmStage0Records_eq ▸ mmpm_node_rpmmmmStage0Coordinate_checked)

def mmpm_node_rpmmmmStage1Input : Box := [((mkRat (87349) 200000), (mkRat (912869) 1000000)), ((mkRat (6383) 15625), (mkRat (821653) 1000000)), ((mkRat (113169) 1000000), (mkRat (28411) 125000)), ((mkRat (20373) 200000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (655447) 1000000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (328947) 500000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]

def mmpm_node_rpmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rpmmmmStage1SignData1 : List SignStep := (mmpm_node_rpmmmmStage1.signs.drop 0).take 8
def mmpm_node_rpmmmmStage1Facts1 : List SFact := mmpm_node_rpmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage1Facts0
theorem mmpm_node_rpmmmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts0 mmpm_node_rpmmmmStage1SignData1 = some mmpm_node_rpmmmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rpmmmmStage1SignData2 : List SignStep := (mmpm_node_rpmmmmStage1.signs.drop 8).take 8
def mmpm_node_rpmmmmStage1Facts2 : List SFact := mmpm_node_rpmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage1Facts1
theorem mmpm_node_rpmmmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts1 mmpm_node_rpmmmmStage1SignData2 = some mmpm_node_rpmmmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rpmmmmStage1SignData3 : List SignStep := (mmpm_node_rpmmmmStage1.signs.drop 16).take 8
def mmpm_node_rpmmmmStage1Facts3 : List SFact := mmpm_node_rpmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage1Facts2
theorem mmpm_node_rpmmmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts2 mmpm_node_rpmmmmStage1SignData3 = some mmpm_node_rpmmmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rpmmmmStage1SignData4 : List SignStep := (mmpm_node_rpmmmmStage1.signs.drop 24).take 7
def mmpm_node_rpmmmmStage1Facts4 : List SFact := mmpm_node_rpmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rpmmmmStage1Facts3
theorem mmpm_node_rpmmmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts3 mmpm_node_rpmmmmStage1SignData4 = some mmpm_node_rpmmmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts0 mmpm_node_rpmmmmStage1.signs = some mmpm_node_rpmmmmStage1Facts4 := by
  let chunks := mmpm_node_rpmmmmStage1SignData1 ++ (mmpm_node_rpmmmmStage1SignData2 ++ (mmpm_node_rpmmmmStage1SignData3 ++ (mmpm_node_rpmmmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rpmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts0 steps = some mmpm_node_rpmmmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rpmmmmStage1Signs1_checked (replaySigns_compose mmpm_node_rpmmmmStage1Signs2_checked (replaySigns_compose mmpm_node_rpmmmmStage1Signs3_checked (mmpm_node_rpmmmmStage1Signs4_checked))))

theorem mmpm_node_rpmmmmStage1Seeds0_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds1_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds2_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds3_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds4_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds5_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds6_checked :
    (listSlice mmpm_node_rpmmmmStage1.area.seeds (48,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Seeds_checked : mmpm_node_rpmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage1Seeds0_checked, mmpm_node_rpmmmmStage1Seeds1_checked, mmpm_node_rpmmmmStage1Seeds2_checked, mmpm_node_rpmmmmStage1Seeds3_checked, mmpm_node_rpmmmmStage1Seeds4_checked, mmpm_node_rpmmmmStage1Seeds5_checked, mmpm_node_rpmmmmStage1Seeds6_checked]

def mmpm_node_rpmmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (557548667) 3125000000))⟩,
    ⟨13, true, ((mkRat (87349) 200000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (38626863337) 100000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (118822340571) 125000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (23050251337) 125000000000))⟩,
    ⟨48, true, ((mkRat (256025093267) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (128583459757) 1000000000000))⟩,
    ⟨134, true, ((mkRat (31393541713) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (912869) 1000000))⟩,
    ⟨17, false, ((mkRat (912869) 1000000))⟩,
    ⟨34, false, ((mkRat (197694407963) 200000000000))⟩,
    ⟨37, false, ((mkRat (449955197003) 500000000000))⟩,
    ⟨39, false, ((mkRat (832797880039) 1000000000000))⟩,
    ⟨47, false, ((mkRat (181951946387) 200000000000))⟩,
    ⟨48, false, ((mkRat (34224966017) 40000000000))⟩,
    ⟨49, false, ((mkRat (120275611003) 200000000000))⟩,
    ⟨78, false, ((mkRat (55210395377) 100000000000))⟩,
    ⟨137, false, ((mkRat (886831) 1000000))⟩,
    ⟨178, false, ((mkRat (603007833423) 1000000000000))⟩,
    ⟨234, false, ((mkRat (82648147917) 125000000000))⟩,
    ⟨347, false, ((mkRat (159298792037) 200000000000))⟩,
    ⟨379, false, ((mkRat (534077119961) 1000000000000))⟩,
    ⟨478, false, ((mkRat (21991553983) 40000000000))⟩,
    ⟨38, false, ((mkRat (527911) 1000000))⟩,
    ⟨36, true, ((mkRat (147963) 1000000))⟩,
    ⟨346, true, ((mkRat (122283) 1000000))⟩,
    ⟨139, true, ((mkRat (8501) 62500))⟩,
    ⟨138, true, ((mkRat (36133) 250000))⟩,
    ⟨348, true, ((mkRat (68521) 500000))⟩,
    ⟨134, true, ((mkRat (42029) 250000))⟩,
    ⟨148, true, ((mkRat (93567) 1000000))⟩,
    ⟨46, true, ((mkRat (209257) 1000000))⟩,
    ⟨349, true, ((mkRat (5623) 40000))⟩,
    ⟨479, true, ((mkRat (25509) 250000))⟩,
    ⟨789, true, ((mkRat (983) 10000))⟩,
    ⟨36, true, ((mkRat (43993) 250000))⟩,
    ⟨678, true, ((mkRat (2277) 20000))⟩,
    ⟨169, true, ((mkRat (93731) 1000000))⟩,
    ⟨349, true, ((mkRat (8907) 62500))⟩,
    ⟨16, true, ((mkRat (19139) 125000))⟩,
    ⟨19, true, ((mkRat (199733) 1000000))⟩,
    ⟨139, true, ((mkRat (188057) 1000000))⟩,
    ⟨47, true, ((mkRat (186167) 250000))⟩,
    ⟨37, true, ((mkRat (367409) 500000))⟩,
    ⟨48, true, ((mkRat (559709) 1000000))⟩,
    ⟨38, true, ((mkRat (57999) 250000))⟩,
    ⟨49, true, ((mkRat (65073) 250000))⟩,
    ⟨78, true, ((mkRat (5997) 20000))⟩,
    ⟨167, true, ((mkRat (279731) 1000000))⟩,
    ⟨234, true, ((mkRat (308283) 1000000))⟩,
    ⟨367, true, ((mkRat (5997) 20000))⟩,
    ⟨379, true, ((mkRat (2843) 10000))⟩,
    ⟨346, true, ((mkRat (129249) 1000000))⟩,
    ⟨468, true, ((mkRat (148347) 1000000))⟩,
    ⟨39, false, ((mkRat (408517) 500000))⟩,
    ⟨689, true, ((mkRat (2933) 25000))⟩,
    ⟨46, true, ((mkRat (243851) 1000000))⟩,
    ⟨38, false, ((mkRat (507061) 1000000))⟩,
    ⟨148, true, ((mkRat (29507) 250000))⟩,
    ⟨789, true, ((mkRat (104339) 1000000))⟩,
    ⟨146, true, ((mkRat (2031) 20000))⟩,
    ⟨236, true, ((mkRat (116399) 1000000))⟩,
    ⟨39, false, ((mkRat (814391) 1000000))⟩,
    ⟨479, true, ((mkRat (1603) 15625))⟩,
    ⟨16, true, ((mkRat (158047) 1000000))⟩,
    ⟨169, true, ((mkRat (64731) 500000))⟩,
    ⟨138, true, ((mkRat (76797) 500000))⟩,
    ⟨168, true, ((mkRat (26373) 200000))⟩,
    ⟨348, true, ((mkRat (145663) 1000000))⟩,
    ⟨139, true, ((mkRat (123881) 500000))⟩,
    ⟨169, true, ((mkRat (137347) 1000000))⟩,
    ⟨349, true, ((mkRat (5783) 40000))⟩,
    ⟨369, true, ((mkRat (134869) 1000000))⟩,
    ⟨89, true, ((mkRat (7583) 25000))⟩,
    ⟨167, true, ((mkRat (323347) 1000000))⟩,
    ⟨38, true, ((mkRat (122687) 500000))⟩,
    ⟨348, true, ((mkRat (9507) 62500))⟩,
    ⟨346, true, ((mkRat (6481) 50000))⟩,
    ⟨138, true, ((mkRat (163991) 1000000))⟩,
    ⟨134, true, ((mkRat (169359) 1000000))⟩,
    ⟨349, true, ((mkRat (29919) 200000))⟩,
    ⟨789, true, ((mkRat (110627) 1000000))⟩,
    ⟨36, true, ((mkRat (184373) 1000000))⟩,
    ⟨678, true, ((mkRat (4757) 40000))⟩,
    ⟨89, true, ((mkRat (12191) 40000))⟩,
    ⟨48, true, ((mkRat (595629) 1000000))⟩,
    ⟨38, true, ((mkRat (123533) 500000))⟩,
    ⟨49, true, ((mkRat (142891) 500000))⟩,
    ⟨78, true, ((mkRat (12197) 40000))⟩,
    ⟨234, true, ((mkRat (339019) 1000000))⟩,
    ⟨367, true, ((mkRat (12197) 40000))⟩,
    ⟨379, true, ((mkRat (296627) 1000000))⟩,
    ⟨346, true, ((mkRat (131047) 1000000))⟩,
    ⟨468, true, ((mkRat (34517) 200000))⟩,
    ⟨689, true, ((mkRat (30269) 250000))⟩,
    ⟨46, true, ((mkRat (250803) 1000000))⟩,
    ⟨38, false, ((mkRat (250993) 500000))⟩,
    ⟨148, true, ((mkRat (118873) 1000000))⟩,
    ⟨478, true, ((mkRat (312111) 1000000))⟩,
    ⟨146, true, ((mkRat (101719) 1000000))⟩,
    ⟨236, true, ((mkRat (5987) 50000))⟩,
    ⟨39, false, ((mkRat (813519) 1000000))⟩,
    ⟨479, true, ((mkRat (25971) 250000))⟩,
    ⟨16, true, ((mkRat (158279) 1000000))⟩,
    ⟨38, true, ((mkRat (62831) 250000))⟩,
    ⟨169, true, ((mkRat (13951) 100000))⟩,
    ⟨168, true, ((mkRat (141209) 1000000))⟩,
    ⟨139, true, ((mkRat (10189) 40000))⟩,
    ⟨169, true, ((mkRat (14667) 100000))⟩,
    ⟨369, true, ((mkRat (17063) 125000))⟩,
    ⟨89, true, ((mkRat (76769) 250000))⟩,
    ⟨167, true, ((mkRat (33267) 100000))⟩,
    ⟨234, true, ((mkRat (343787) 1000000))⟩,
    ⟨348, true, ((mkRat (154883) 1000000))⟩,
    ⟨138, true, ((mkRat (165203) 1000000))⟩,
    ⟨134, true, ((mkRat (21267) 125000))⟩,
    ⟨349, true, ((mkRat (38763) 250000))⟩,
    ⟨789, true, ((mkRat (113381) 1000000))⟩,
    ⟨36, true, ((mkRat (93009) 500000))⟩,
    ⟨678, true, ((mkRat (30073) 250000))⟩,
    ⟨89, true, ((mkRat (154031) 500000))⟩,
    ⟨13, true, ((mkRat (437297) 1000000))⟩,
    ⟨48, true, ((mkRat (24139) 40000))⟩,
    ⟨49, true, ((mkRat (292111) 1000000))⟩,
    ⟨78, true, ((mkRat (76573) 250000))⟩,
    ⟨478, false, ((mkRat (548611) 1000000))⟩,
    ⟨367, true, ((mkRat (76573) 250000))⟩,
    ⟨379, true, ((mkRat (299381) 1000000))⟩,
    ⟨346, true, ((mkRat (13151) 100000))⟩,
    ⟨468, true, ((mkRat (87243) 500000))⟩,
    ⟨46, true, ((mkRat (63041) 250000))⟩,
    ⟨38, false, ((mkRat (500619) 1000000))⟩,
    ⟨148, true, ((mkRat (119253) 1000000))⟩,
    ⟨478, true, ((mkRat (62633) 200000))⟩,
    ⟨146, true, ((mkRat (50909) 500000))⟩,
    ⟨236, true, ((mkRat (60129) 500000))⟩,
    ⟨39, false, ((mkRat (813417) 1000000))⟩,
    ⟨49, false, ((mkRat (24031) 40000))⟩,
    ⟨479, true, ((mkRat (104173) 1000000))⟩,
    ⟨16, true, ((mkRat (9901) 62500))⟩,
    ⟨38, true, ((mkRat (6347) 25000))⟩,
    ⟨168, true, ((mkRat (144079) 1000000))⟩,
    ⟨139, true, ((mkRat (255863) 1000000))⟩,
    ⟨169, true, ((mkRat (9311) 62500))⟩,
    ⟨369, true, ((mkRat (27423) 200000))⟩,
    ⟨167, true, ((mkRat (5234) 15625))⟩,
    ⟨348, true, ((mkRat (39269) 250000))⟩,
    ⟨346, true, ((mkRat (131539) 1000000))⟩,
    ⟨138, true, ((mkRat (165401) 1000000))⟩,
    ⟨134, true, ((mkRat (171151) 1000000))⟩,
    ⟨349, true, ((mkRat (78473) 500000))⟩,
    ⟨789, true, ((mkRat (7133) 62500))⟩,
    ⟨36, true, ((mkRat (9351) 50000))⟩,
    ⟨678, true, ((mkRat (1888) 15625))⟩,
    ⟨89, true, ((mkRat (308953) 1000000))⟩,
    ⟨13, true, ((mkRat (109609) 250000))⟩,
    ⟨48, true, ((mkRat (121407) 200000))⟩,
    ⟨49, true, ((mkRat (294107) 1000000))⟩,
    ⟨78, true, ((mkRat (19177) 62500))⟩,
    ⟨234, true, ((mkRat (344797) 1000000))⟩,
    ⟨478, false, ((mkRat (273209) 500000))⟩,
    ⟨367, true, ((mkRat (19177) 62500))⟩,
    ⟨379, true, ((mkRat (9379) 31250))⟩,
    ⟨346, true, ((mkRat (26381) 200000))⟩,
    ⟨468, true, ((mkRat (17551) 100000))⟩,
    ⟨46, true, ((mkRat (252993) 1000000))⟩,
    ⟨38, false, ((mkRat (500079) 1000000))⟩,
    ⟨148, true, ((mkRat (59823) 500000))⟩,
    ⟨478, true, ((mkRat (313581) 1000000))⟩,
    ⟨146, true, ((mkRat (20387) 200000))⟩,
    ⟨236, true, ((mkRat (7523) 62500))⟩,
    ⟨39, false, ((mkRat (4067) 5000))⟩,
    ⟨49, false, ((mkRat (599763) 1000000))⟩,
    ⟨479, true, ((mkRat (104251) 1000000))⟩,
    ⟨16, true, ((mkRat (39657) 250000))⟩,
    ⟨38, true, ((mkRat (7997) 31250))⟩,
    ⟨168, true, ((mkRat (144883) 1000000))⟩,
    ⟨139, true, ((mkRat (256569) 1000000))⟩,
    ⟨169, true, ((mkRat (4681) 31250))⟩,
    ⟨369, true, ((mkRat (137519) 1000000))⟩,
    ⟨167, true, ((mkRat (20987) 62500))⟩,
    ⟨348, true, ((mkRat (158061) 1000000))⟩,
    ⟨346, true, ((mkRat (65997) 500000))⟩,
    ⟨138, true, ((mkRat (41381) 250000))⟩,
    ⟨134, true, ((mkRat (85867) 500000))⟩,
    ⟨349, true, ((mkRat (157651) 1000000))⟩,
    ⟨789, true, ((mkRat (114517) 1000000))⟩,
    ⟨36, true, ((mkRat (188079) 1000000))⟩,
    ⟨678, true, ((mkRat (60569) 500000))⟩,
    ⟨89, true, ((mkRat (154709) 500000))⟩,
    ⟨13, true, ((mkRat (439707) 1000000))⟩,
    ⟨48, true, ((mkRat (7607) 12500))⟩,
    ⟨49, true, ((mkRat (294829) 1000000))⟩,
    ⟨78, true, ((mkRat (153569) 500000))⟩,
    ⟨234, true, ((mkRat (172681) 500000))⟩,
    ⟨478, false, ((mkRat (545433) 1000000))⟩,
    ⟨367, true, ((mkRat (153569) 500000))⟩,
    ⟨379, true, ((mkRat (300517) 1000000))⟩,
    ⟨346, true, ((mkRat (2066) 15625))⟩,
    ⟨468, true, ((mkRat (17613) 100000))⟩,
    ⟨46, true, ((mkRat (253869) 1000000))⟩,
    ⟨38, false, ((mkRat (499773) 1000000))⟩,
    ⟨148, true, ((mkRat (119871) 1000000))⟩,
    ⟨478, true, ((mkRat (313817) 1000000))⟩,
    ⟨146, true, ((mkRat (51001) 500000))⟩,
    ⟨236, true, ((mkRat (120429) 1000000))⟩,
    ⟨39, false, ((mkRat (81339) 100000))⟩,
    ⟨49, false, ((mkRat (299613) 500000))⟩,
    ⟨479, true, ((mkRat (26073) 250000))⟩,
    ⟨16, true, ((mkRat (2482) 15625))⟩,
    ⟨38, true, ((mkRat (64203) 250000))⟩,
    ⟨168, true, ((mkRat (145167) 1000000))⟩,
    ⟨139, true, ((mkRat (32117) 125000))⟩,
    ⟨169, true, ((mkRat (75059) 500000))⟩,
    ⟨369, true, ((mkRat (137747) 1000000))⟩,
    ⟨167, true, ((mkRat (168059) 500000))⟩,
    ⟨348, true, ((mkRat (7923) 50000))⟩,
    ⟨346, true, ((mkRat (26451) 200000))⟩,
    ⟨138, true, ((mkRat (41397) 250000))⟩,
    ⟨134, true, ((mkRat (171997) 1000000))⟩,
    ⟨349, true, ((mkRat (78961) 500000))⟩,
    ⟨789, true, ((mkRat (114731) 1000000))⟩,
    ⟨36, true, ((mkRat (47159) 250000))⟩,
    ⟨678, true, ((mkRat (121297) 1000000))⟩,
    ⟨89, true, ((mkRat (309673) 1000000))⟩,
    ⟨13, true, ((mkRat (110121) 250000))⟩,
    ⟨48, true, ((mkRat (121853) 200000))⟩,
    ⟨49, true, ((mkRat (29511) 100000))⟩,
    ⟨78, true, ((mkRat (307297) 1000000))⟩,
    ⟨234, true, ((mkRat (86421) 250000))⟩,
    ⟨478, false, ((mkRat (272517) 500000))⟩,
    ⟨367, true, ((mkRat (307297) 1000000))⟩,
    ⟨379, true, ((mkRat (300731) 1000000))⟩,
    ⟨346, true, ((mkRat (132383) 1000000))⟩,
    ⟨468, true, ((mkRat (176443) 1000000))⟩,
    ⟨46, true, ((mkRat (25433) 100000))⟩,
    ⟨38, false, ((mkRat (249807) 500000))⟩,
    ⟨148, true, ((mkRat (4799) 40000))⟩,
    ⟨478, true, ((mkRat (15697) 50000))⟩,
    ⟨146, true, ((mkRat (6377) 62500))⟩,
    ⟨236, true, ((mkRat (7529) 62500))⟩,
    ⟨39, false, ((mkRat (162677) 200000))⟩,
    ⟨49, false, ((mkRat (149733) 250000))⟩,
    ⟨479, true, ((mkRat (20863) 200000))⟩,
    ⟨16, true, ((mkRat (158977) 1000000))⟩,
    ⟨38, true, ((mkRat (12859) 50000))⟩,
    ⟨168, true, ((mkRat (454) 3125))⟩,
    ⟨139, true, ((mkRat (2571) 10000))⟩,
    ⟨169, true, ((mkRat (150251) 1000000))⟩,
    ⟨369, true, ((mkRat (2154) 15625))⟩,
    ⟨167, true, ((mkRat (336251) 1000000))⟩,
    ⟨234, true, ((mkRat (345847) 1000000))⟩,
    ⟨348, true, ((mkRat (79309) 500000))⟩,
    ⟨138, true, ((mkRat (165617) 1000000))⟩,
    ⟨134, true, ((mkRat (172123) 1000000))⟩,
    ⟨349, true, ((mkRat (158029) 1000000))⟩,
    ⟨789, true, ((mkRat (22969) 200000))⟩,
    ⟨36, true, ((mkRat (2361) 12500))⟩,
    ⟨678, true, ((mkRat (121373) 1000000))⟩,
    ⟨89, true, ((mkRat (309809) 1000000))⟩,
    ⟨13, true, ((mkRat (440857) 1000000))⟩,
    ⟨48, true, ((mkRat (304791) 500000))⟩,
    ⟨49, true, ((mkRat (147611) 500000))⟩,
    ⟨78, true, ((mkRat (307373) 1000000))⟩,
    ⟨478, false, ((mkRat (136219) 250000))⟩,
    ⟨367, true, ((mkRat (307373) 1000000))⟩,
    ⟨379, true, ((mkRat (60169) 200000))⟩,
    ⟨346, true, ((mkRat (26491) 200000))⟩,
    ⟨468, true, ((mkRat (22073) 125000))⟩,
    ⟨46, true, ((mkRat (63633) 250000))⟩,
    ⟨38, false, ((mkRat (249769) 500000))⟩,
    ⟨148, true, ((mkRat (4801) 40000))⟩,
    ⟨478, true, ((mkRat (313999) 1000000))⟩,
    ⟨146, true, ((mkRat (51023) 500000))⟩,
    ⟨236, true, ((mkRat (60241) 500000))⟩,
    ⟨39, false, ((mkRat (406691) 500000))⟩,
    ⟨49, false, ((mkRat (598779) 1000000))⟩,
    ⟨479, true, ((mkRat (104327) 1000000))⟩,
    ⟨16, true, ((mkRat (159039) 1000000))⟩,
    ⟨38, true, ((mkRat (128663) 500000))⟩,
    ⟨168, true, ((mkRat (145327) 1000000))⟩,
    ⟨139, true, ((mkRat (257173) 1000000))⟩,
    ⟨169, true, ((mkRat (150307) 1000000))⟩,
    ⟨369, true, ((mkRat (27581) 200000))⟩,
    ⟨167, true, ((mkRat (336307) 1000000))⟩,
    ⟨234, true, ((mkRat (345937) 1000000))⟩,
    ⟨348, true, ((mkRat (158681) 1000000))⟩,
    ⟨138, true, ((mkRat (165629) 1000000))⟩,
    ⟨134, true, ((mkRat (21523) 125000))⟩,
    ⟨349, true, ((mkRat (158071) 1000000))⟩,
    ⟨789, true, ((mkRat (57451) 500000))⟩,
    ⟨36, true, ((mkRat (9449) 50000))⟩,
    ⟨678, true, ((mkRat (30353) 250000))⟩,
    ⟨89, true, ((mkRat (309877) 1000000))⟩,
    ⟨13, true, ((mkRat (441019) 1000000))⟩,
    ⟨48, true, ((mkRat (609721) 1000000))⟩,
    ⟨49, true, ((mkRat (295267) 1000000))⟩,
    ⟨78, true, ((mkRat (76853) 250000))⟩,
    ⟨478, false, ((mkRat (544813) 1000000))⟩,
    ⟨367, true, ((mkRat (76853) 250000))⟩,
    ⟨379, true, ((mkRat (150451) 500000))⟩,
    ⟨346, true, ((mkRat (66243) 500000))⟩,
    ⟨468, true, ((mkRat (22081) 125000))⟩,
    ⟨46, true, ((mkRat (50923) 200000))⟩,
    ⟨38, false, ((mkRat (499499) 1000000))⟩,
    ⟨148, true, ((mkRat (120049) 1000000))⟩,
    ⟨478, true, ((mkRat (314029) 1000000))⟩,
    ⟨146, true, ((mkRat (102053) 1000000))⟩,
    ⟨236, true, ((mkRat (30123) 250000))⟩,
    ⟨39, false, ((mkRat (813381) 1000000))⟩,
    ⟨49, false, ((mkRat (598703) 1000000))⟩,
    ⟨479, true, ((mkRat (104333) 1000000))⟩,
    ⟨16, true, ((mkRat (79533) 500000))⟩,
    ⟨38, true, ((mkRat (32173) 125000))⟩,
    ⟨168, true, ((mkRat (72673) 500000))⟩,
    ⟨139, true, ((mkRat (64301) 250000))⟩,
    ⟨169, true, ((mkRat (150331) 1000000))⟩,
    ⟨167, true, ((mkRat (336331) 1000000))⟩,
    ⟨234, true, ((mkRat (172989) 500000))⟩,
    ⟨348, true, ((mkRat (79353) 500000))⟩,
    ⟨134, true, ((mkRat (43053) 250000))⟩,
    ⟨349, true, ((mkRat (19761) 125000))⟩,
    ⟨789, true, ((mkRat (11493) 100000))⟩,
    ⟨36, true, ((mkRat (9451) 50000))⟩,
    ⟨678, true, ((mkRat (121429) 1000000))⟩,
    ⟨89, true, ((mkRat (30991) 100000))⟩,
    ⟨13, true, ((mkRat (220543) 500000))⟩,
    ⟨48, true, ((mkRat (121957) 200000))⟩,
    ⟨49, true, ((mkRat (59057) 200000))⟩,
    ⟨78, true, ((mkRat (307429) 1000000))⟩,
    ⟨478, false, ((mkRat (136197) 250000))⟩,
    ⟨367, true, ((mkRat (307429) 1000000))⟩,
    ⟨379, true, ((mkRat (30093) 100000))⟩,
    ⟨346, true, ((mkRat (53) 400))⟩,
    ⟨468, true, ((mkRat (176677) 1000000))⟩,
    ⟨46, true, ((mkRat (31831) 125000))⟩,
    ⟨38, false, ((mkRat (249741) 500000))⟩,
    ⟨478, true, ((mkRat (157021) 500000))⟩,
    ⟨236, true, ((mkRat (7531) 62500))⟩,
    ⟨49, false, ((mkRat (299333) 500000))⟩,
    ⟨479, true, ((mkRat (6521) 62500))⟩,
    ⟨16, true, ((mkRat (159077) 1000000))⟩,
    ⟨38, true, ((mkRat (257407) 1000000))⟩,
    ⟨379, false, ((mkRat (53407) 100000))⟩,
    ⟨138, true, ((mkRat (165637) 1000000))⟩,
    ⟨168, true, ((mkRat (29071) 200000))⟩,
    ⟨139, true, ((mkRat (12861) 50000))⟩,
    ⟨18, true, ((mkRat (49679) 125000))⟩,
    ⟨234, true, ((mkRat (86499) 250000))⟩,
    ⟨348, true, ((mkRat (39679) 250000))⟩,
    ⟨134, true, ((mkRat (86113) 500000))⟩,
    ⟨349, true, ((mkRat (31619) 200000))⟩,
    ⟨789, true, ((mkRat (1796) 15625))⟩,
    ⟨36, true, ((mkRat (47259) 250000))⟩,
    ⟨678, true, ((mkRat (30359) 250000))⟩,
    ⟨13, true, ((mkRat (441113) 1000000))⟩,
    ⟨49, true, ((mkRat (73823) 250000))⟩,
    ⟨78, true, ((mkRat (76859) 250000))⟩,
    ⟨367, true, ((mkRat (76859) 250000))⟩,
    ⟨379, true, ((mkRat (18809) 62500))⟩,
    ⟨38, false, ((mkRat (19979) 40000))⟩,
    ⟨348, false, ((mkRat (2149) 6250))⟩,
    ⟨478, true, ((mkRat (314047) 1000000))⟩,
    ⟨39, false, ((mkRat (40669) 50000))⟩,
    ⟨349, false, ((mkRat (76847) 200000))⟩,
    ⟨38, true, ((mkRat (257417) 1000000))⟩]
theorem mmpm_node_rpmmmmStage1Records_eq : mmpm_node_rpmmmmStage1Records = mmpm_node_rpmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rpmmmmStage1Area0_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area1_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area2_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area3_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area4_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area5_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area6_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area7_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area8_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area9_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area10_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area11_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area12_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area13_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area14_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area15_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area16_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area17_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area18_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area19_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area20_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area21_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area22_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area23_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area24_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area25_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area26_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (312,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area27_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (324,12) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area28_checked :
    mmpm_node_rpmmmmStage1.area.checkSlice .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records (336,7) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Area_checked :
    mmpm_node_rpmmmmStage1.area.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rpmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 7)] mmpm_node_rpmmmmStage1Records_eq (by decide +kernel) mmpm_node_rpmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage1Area0_checked, mmpm_node_rpmmmmStage1Area1_checked, mmpm_node_rpmmmmStage1Area2_checked, mmpm_node_rpmmmmStage1Area3_checked, mmpm_node_rpmmmmStage1Area4_checked, mmpm_node_rpmmmmStage1Area5_checked, mmpm_node_rpmmmmStage1Area6_checked, mmpm_node_rpmmmmStage1Area7_checked, mmpm_node_rpmmmmStage1Area8_checked, mmpm_node_rpmmmmStage1Area9_checked, mmpm_node_rpmmmmStage1Area10_checked, mmpm_node_rpmmmmStage1Area11_checked, mmpm_node_rpmmmmStage1Area12_checked, mmpm_node_rpmmmmStage1Area13_checked, mmpm_node_rpmmmmStage1Area14_checked, mmpm_node_rpmmmmStage1Area15_checked, mmpm_node_rpmmmmStage1Area16_checked, mmpm_node_rpmmmmStage1Area17_checked, mmpm_node_rpmmmmStage1Area18_checked, mmpm_node_rpmmmmStage1Area19_checked, mmpm_node_rpmmmmStage1Area20_checked, mmpm_node_rpmmmmStage1Area21_checked, mmpm_node_rpmmmmStage1Area22_checked, mmpm_node_rpmmmmStage1Area23_checked, mmpm_node_rpmmmmStage1Area24_checked, mmpm_node_rpmmmmStage1Area25_checked, mmpm_node_rpmmmmStage1Area26_checked, mmpm_node_rpmmmmStage1Area27_checked, mmpm_node_rpmmmmStage1Area28_checked]

theorem mmpm_node_rpmmmmStage1Factors0_checked :
    (listSlice mmpm_node_rpmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Factors1_checked :
    (listSlice mmpm_node_rpmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Factors2_checked :
    (listSlice mmpm_node_rpmmmmStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Factors_checked : mmpm_node_rpmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rpmmmmStage1Factors0_checked, mmpm_node_rpmmmmStage1Factors1_checked, mmpm_node_rpmmmmStage1Factors2_checked]

def mmpm_node_rpmmmmStage1CutData1 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rpmmmmStage1CutBox1 : Box := [((mkRat (441113) 1000000), (mkRat (912869) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (56593) 500000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (217439) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (655447) 1000000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (442213) 500000), 1), ((mkRat (885881) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (328947) 500000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut1_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1CutData1 = some mmpm_node_rpmmmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData2 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rpmmmmStage1CutBox2 : Box := [((mkRat (441113) 1000000), (mkRat (912869) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (56593) 500000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (13589) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (326663) 500000)), ((mkRat (29979) 125000), (mkRat (604781) 1000000)), ((mkRat (221113) 250000), 1), ((mkRat (885907) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (77571) 200000), (mkRat (650331) 1000000)), ((mkRat (397769) 1000000), (mkRat (166253) 250000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut2_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox1 mmpm_node_rpmmmmStage1CutData2 = some mmpm_node_rpmmmmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData3 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 10).take 5
def mmpm_node_rpmmmmStage1CutBox3 : Box := [((mkRat (55499) 125000), (mkRat (912869) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (56593) 500000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (13589) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (316057) 1000000), (mkRat (326663) 500000)), ((mkRat (3794) 15625), (mkRat (604781) 1000000)), ((mkRat (221113) 250000), 1), ((mkRat (885907) 1000000), 1), ((mkRat (327551) 500000), (mkRat (895133) 1000000)), ((mkRat (393451) 1000000), (mkRat (650331) 1000000)), ((mkRat (201947) 500000), (mkRat (330323) 500000)), ((mkRat (624689) 1000000), (mkRat (877813) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut3_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox2 mmpm_node_rpmmmmStage1CutData3 = some mmpm_node_rpmmmmStage1CutBox3 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData4 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 15).take 5
def mmpm_node_rpmmmmStage1CutBox4 : Box := [((mkRat (55499) 125000), (mkRat (912869) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (56593) 500000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (13589) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63363) 200000), (mkRat (326663) 500000)), ((mkRat (3794) 15625), (mkRat (603187) 1000000)), ((mkRat (221113) 250000), 1), ((mkRat (885907) 1000000), 1), ((mkRat (10241) 15625), (mkRat (895133) 1000000)), ((mkRat (393451) 1000000), (mkRat (650331) 1000000)), ((mkRat (201947) 500000), (mkRat (330323) 500000)), ((mkRat (319089) 500000), (mkRat (109679) 125000))]
theorem mmpm_node_rpmmmmStage1Cut4_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox3 mmpm_node_rpmmmmStage1CutData4 = some mmpm_node_rpmmmmStage1CutBox4 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData5 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 20).take 5
def mmpm_node_rpmmmmStage1CutBox5 : Box := [((mkRat (55499) 125000), (mkRat (912869) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63363) 200000), (mkRat (326663) 500000)), ((mkRat (3794) 15625), (mkRat (603187) 1000000)), ((mkRat (442547) 500000), 1), ((mkRat (443317) 500000), 1), ((mkRat (674493) 1000000), (mkRat (895133) 1000000)), ((mkRat (393451) 1000000), (mkRat (650331) 1000000)), ((mkRat (201947) 500000), (mkRat (330323) 500000)), ((mkRat (319089) 500000), (mkRat (109679) 125000))]
theorem mmpm_node_rpmmmmStage1Cut5_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox4 mmpm_node_rpmmmmStage1CutData5 = some mmpm_node_rpmmmmStage1CutBox5 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData6 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 25).take 5
def mmpm_node_rpmmmmStage1CutBox6 : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63363) 200000), (mkRat (653041) 1000000)), ((mkRat (3794) 15625), (mkRat (603187) 1000000)), ((mkRat (442547) 500000), 1), ((mkRat (443317) 500000), 1), ((mkRat (674493) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (650331) 1000000)), ((mkRat (201947) 500000), (mkRat (330323) 500000)), ((mkRat (319089) 500000), (mkRat (109679) 125000))]
theorem mmpm_node_rpmmmmStage1Cut6_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox5 mmpm_node_rpmmmmStage1CutData6 = some mmpm_node_rpmmmmStage1CutBox6 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData7 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 30).take 5
def mmpm_node_rpmmmmStage1CutBox7 : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28411) 125000)), ((mkRat (25469) 250000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63363) 200000), (mkRat (653041) 1000000)), ((mkRat (243431) 1000000), (mkRat (602509) 1000000)), ((mkRat (442547) 500000), 1), ((mkRat (443317) 500000), 1), ((mkRat (674493) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (650331) 1000000)), ((mkRat (25283) 62500), (mkRat (41273) 62500)), ((mkRat (319089) 500000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut7_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox6 mmpm_node_rpmmmmStage1CutData7 = some mmpm_node_rpmmmmStage1CutBox7 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData8 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 35).take 5
def mmpm_node_rpmmmmStage1CutBox8 : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317023) 1000000), (mkRat (653041) 1000000)), ((mkRat (243431) 1000000), (mkRat (602509) 1000000)), ((mkRat (442547) 500000), 1), ((mkRat (443317) 500000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (650331) 1000000)), ((mkRat (25283) 62500), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut8_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox7 mmpm_node_rpmmmmStage1CutData8 = some mmpm_node_rpmmmmStage1CutBox8 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData9 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 40).take 5
def mmpm_node_rpmmmmStage1CutBox9 : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (317023) 1000000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (602509) 1000000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut9_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox8 mmpm_node_rpmmmmStage1CutData9 = some mmpm_node_rpmmmmStage1CutBox9 := by
  decide +kernel

def mmpm_node_rpmmmmStage1CutData10 : List Cut := (mmpm_node_rpmmmmStage1.coordinate.updates.drop 45).take 2
def mmpm_node_rpmmmmStage1CutBox10 : Box := [((mkRat (88807) 200000), (mkRat (912637) 1000000)), ((mkRat (102293) 250000), (mkRat (816409) 1000000)), ((mkRat (113913) 1000000), (mkRat (28407) 125000)), ((mkRat (50951) 500000), (mkRat (108391) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (158543) 500000), (mkRat (653041) 1000000)), ((mkRat (243523) 1000000), (mkRat (150589) 250000)), ((mkRat (2766) 3125), 1), ((mkRat (886657) 1000000), 1), ((mkRat (674567) 1000000), (mkRat (179009) 200000)), ((mkRat (19709) 50000), (mkRat (8129) 12500)), ((mkRat (80931) 200000), (mkRat (41273) 62500)), ((mkRat (159699) 250000), (mkRat (877329) 1000000))]
theorem mmpm_node_rpmmmmStage1Cut10_checked : fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1CutBox9 mmpm_node_rpmmmmStage1CutData10 = some mmpm_node_rpmmmmStage1CutBox10 := by
  decide +kernel

theorem mmpm_node_rpmmmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1.coordinate.updates = some mmpm_node_rpmmmmStage1.coordinate.final := by
  let chunks := mmpm_node_rpmmmmStage1CutData1 ++ (mmpm_node_rpmmmmStage1CutData2 ++ (mmpm_node_rpmmmmStage1CutData3 ++ (mmpm_node_rpmmmmStage1CutData4 ++ (mmpm_node_rpmmmmStage1CutData5 ++ (mmpm_node_rpmmmmStage1CutData6 ++ (mmpm_node_rpmmmmStage1CutData7 ++ (mmpm_node_rpmmmmStage1CutData8 ++ (mmpm_node_rpmmmmStage1CutData9 ++ (mmpm_node_rpmmmmStage1CutData10)))))))))
  have hUpdates : chunks = mmpm_node_rpmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rpmmmmStage1CutBox10 = mmpm_node_rpmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1Input updates = some mmpm_node_rpmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rpmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut2_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut3_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut4_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut5_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut6_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut7_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut8_checked (fastRefineBox_compose mmpm_node_rpmmmmStage1Cut9_checked (mmpm_node_rpmmmmStage1Cut10_checked)))))))))))

theorem mmpm_node_rpmmmmStage1Coordinate_checked :
    mmpm_node_rpmmmmStage1.coordinate.check .mmpm mmpm_node_rpmmmmStage1Input mmpm_node_rpmmmmStage1Facts4 mmpm_node_rpmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rpmmmmStage1Factors_checked mmpm_node_rpmmmmStage1Cuts_checked

theorem mmpm_node_rpmmmmStage1_checked : mmpm_node_rpmmmmStage1.check .mmpm mmpm_node_rpmmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rpmmmmStage1Signs_checked mmpm_node_rpmmmmStage1Area_checked (mmpm_node_rpmmmmStage1Records_eq ▸ mmpm_node_rpmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
