module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rppmmm in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmStage0 : Stage :=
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
    .capacity ⟨(0, 3, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (78889992371) 125000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (918456253) 3906250000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (2616218543) 6250000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (78889992371) 125000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (42987801349) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (42987801349) 50000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (314549183877) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (28651098651) 50000000000)))], #[⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [5, 3, 0, 8, 27], ⟨areaIndex (0, 1, 6), true, ((mkRat (23711) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 8, 5, 7, 27], ⟨areaIndex (0, 4, 6), true, ((mkRat (100701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [17, 6, 21, 4, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (132743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [16, 1, 13, 4, 29], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [16, 15, 20, 13, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [37, 15, 22, 12, 21, 13, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (67983) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [2, 40, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (11789) 62500))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [12, 22, 20, 14, 15, 37, 34], ⟨areaIndex (1, 3, 9), true, ((mkRat (179459) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [38, 23, 13, 21, 12, 22, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (2199) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 41, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (11707) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [16, 4, 26], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [16, 4, 29], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [15, 43, 23], ⟨areaIndex (1, 7, 8), true, ((mkRat (5919) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 40, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (71343) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 22, 23], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [24, 11, 5, 35, 4, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (56591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [25, 50, 36, 5, 46, 16], ⟨areaIndex (3, 6, 7), true, ((mkRat (148787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 42, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (820821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [31, 20, 15, 42, 38, 33], ⟨areaIndex (3, 4, 9), false, ((mkRat (210559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [33, 49, 19, 37, 33], ⟨areaIndex (3, 4, 8), false, ((mkRat (42771) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [48, 23, 21, 19, 12, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (5693) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [48, 23, 21, 19, 16, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (67619) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [34, 23, 22, 39, 38, 12, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (117979) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [34, 23, 22, 39, 16, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (136401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [58, 6, 21, 4, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (2403) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 45, 39, 4, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (241719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [59, 60, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (72901) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [44, 61, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (49041) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 62, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (95541) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 4, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (136577) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [33, 59, 19], ⟨areaIndex (4, 7, 8), false, ((mkRat (280311) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 61, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (140227) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 57, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (2564) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [66, 23, 21, 19, 12, 57], ⟨areaIndex (1, 3, 8), true, ((mkRat (154189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [65, 23, 22, 39, 38, 12, 68], ⟨areaIndex (1, 3, 9), true, ((mkRat (245957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [61, 6, 21, 4, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (157053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [70, 64, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (152461) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [63, 71, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (200677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 72, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (386677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [71, 4, 67], ⟨areaIndex (0, 4, 9), true, ((mkRat (140077) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [33, 70, 19], ⟨areaIndex (4, 7, 8), false, ((mkRat (557361) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 71, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (554249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 69, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (41021) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [76, 23, 21, 19, 12, 69], ⟨areaIndex (1, 3, 8), true, ((mkRat (157719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [75, 23, 22, 39, 38, 12, 78], ⟨areaIndex (1, 3, 9), true, ((mkRat (124423) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [71, 6, 21, 4, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (159329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [80, 74, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (154481) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [73, 81, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (3164) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 82, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (24281) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [81, 4, 77], ⟨areaIndex (0, 4, 9), true, ((mkRat (141117) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [33, 80, 19], ⟨areaIndex (4, 7, 8), false, ((mkRat (111017) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 81, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (552229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 79, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (410201) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [86, 23, 21, 19, 12, 79], ⟨areaIndex (1, 3, 8), true, ((mkRat (158783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [85, 23, 22, 39, 38, 12, 88], ⟨areaIndex (1, 3, 9), true, ((mkRat (249927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [81, 6, 21, 4, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (160019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [19, 89, 21, 12, 86], ⟨areaIndex (1, 3, 8), true, ((mkRat (31793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [90, 84, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (155093) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [83, 92, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (203139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 93, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (389139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [92, 4, 87], ⟨areaIndex (0, 4, 9), true, ((mkRat (17679) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [33, 90, 19], ⟨areaIndex (4, 7, 8), false, ((mkRat (110879) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 92, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (551617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [31, 19, 47, 91, 24, 26], ⟨areaIndex (0, 3, 8), false, ((mkRat (306939) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 89, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (205099) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [97, 23, 21, 19, 12, 89], ⟨areaIndex (1, 3, 8), true, ((mkRat (159141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [96, 23, 22, 39, 38, 12, 100], ⟨areaIndex (1, 3, 9), true, ((mkRat (125139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [46, 8, 5, 9, 98], ⟨areaIndex (0, 6, 7), true, ((mkRat (124803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [92, 6, 21, 4, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (40057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [19, 101, 21, 12, 97], ⟨areaIndex (1, 3, 8), true, ((mkRat (199) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [103, 95, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (155279) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [94, 105, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (25419) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 106, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (48669) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [105, 4, 99], ⟨areaIndex (0, 4, 9), true, ((mkRat (17691) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [33, 103, 19], ⟨areaIndex (4, 7, 8), false, ((mkRat (277093) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 105, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (551431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [31, 19, 47, 104, 24, 26], ⟨areaIndex (0, 3, 8), false, ((mkRat (153469) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 101, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (410197) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [110, 23, 21, 19, 12, 101], ⟨areaIndex (1, 3, 8), true, ((mkRat (79627) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [109, 23, 22, 39, 38, 12, 113], ⟨areaIndex (1, 3, 9), true, ((mkRat (62597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [105, 6, 21, 4, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (40073) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [115, 108, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (19417) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [107, 116, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (203421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 117, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (389421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [116, 4, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (56623) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [111, 18, 8, 5, 45, 16, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (51961) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [31, 20, 15, 114, 24, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (820393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [116, 6, 21, 4, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (20039) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [122, 119, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (77677) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [118, 123, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (203443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 124, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (389443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 4, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (141567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [123, 6, 21, 4, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (80159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [127, 126, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (155359) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [125, 128, 15, 4, 10, 38, 33], ⟨areaIndex (0, 1, 9), true, ((mkRat (203449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [15, 129, 10], ⟨areaIndex (0, 1, 7), true, ((mkRat (389449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [127, 4, 111], ⟨areaIndex (0, 4, 8), true, ((mkRat (98923) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [128, 4, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (283139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 128, 39], ⟨areaIndex (3, 7, 9), false, ((mkRat (551351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [111, 18, 8, 5, 4, 131], ⟨areaIndex (0, 4, 6), true, ((mkRat (218577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [133, 23, 21, 19, 0, 130, 129], ⟨areaIndex (0, 1, 8), true, ((mkRat (67353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [5, 135, 0, 8, 111], ⟨areaIndex (0, 1, 6), true, ((mkRat (102703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [128, 6, 21, 4, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (160319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [137, 132, 22, 4, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (155361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [138, 4, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (283141) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 51 (3, 6, 7) false, [((mkRat (-148787) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 120 (4, 6, 7) true, [((mkRat (-51961) 125000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 136 (0, 1, 6) false, [((mkRat (-102703) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 49 (4, 7, 8) false, [((mkRat (-17919) 62500), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 137 (3, 4, 8) false, [((mkRat (-1160319) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 9) false, [((mkRat (-3147) 31250), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 138 (3, 4, 9) false, [((mkRat (-1155361) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 102 (0, 6, 7) true, [((mkRat (-124803) 1000000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 8 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 15 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 5 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 134 (0, 4, 6) false, [((mkRat (-218577) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (2641) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 6, (mkRat (279) 1000)⟩, ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 4, (mkRat (37926928039) 40000000000)⟩, ⟨.record 121, (mkRat (820393) 1000000)⟩, ⟨.record 139, (mkRat (283141) 1000000)⟩, ⟨.record 53, (mkRat (210559) 500000)⟩⟩, true, ⟨.record 25, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-56912968039) 40000000000), []), ((mkRat (56912968039) 40000000000), [2, 3]), ((mkRat (-56912968039) 40000000000), [2, 12]), ((mkRat (-247427583039) 250000000000), [3, 13]), ((mkRat (247427583039) 250000000000), [12]), ((mkRat (56912968039) 40000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5321) 10000)), ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 139, (mkRat (283141) 1000000)⟩, ⟨.record 6, (mkRat (279) 1000)⟩, ⟨.record 54, (mkRat (42771) 100000)⟩, ⟨.record 4, (mkRat (37926928039) 40000000000)⟩, ⟨.record 30, (mkRat (42987801349) 50000000000)⟩⟩, false, ⟨.record 25, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-278470556799) 200000000000), []), ((mkRat (278470556799) 200000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-278470556799) 200000000000), [3, 11]), ((mkRat (278470556799) 200000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩],
    [⟨0, 6, false, ((mkRat (834417) 1000000))⟩,
    ⟨1, 7, false, ((mkRat (268693) 500000))⟩,
    ⟨2, 6, true, ((mkRat (14003) 125000))⟩,
    ⟨3, 11, false, ((mkRat (680931) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (149731) 250000))⟩,
    ⟨4, 11, true, ((mkRat (383349) 1000000))⟩,
    ⟨5, 13, false, ((mkRat (110991) 125000))⟩,
    ⟨6, 12, true, ((mkRat (386409) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (584833) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (215233) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (113803) 500000))⟩,
    ⟨9, 13, false, ((mkRat (220291) 250000))⟩,
    ⟨10, 7, true, ((mkRat (116087) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (14397) 62500))⟩,
    ⟨12, 13, true, ((mkRat (62407) 100000))⟩,
    ⟨13, 10, true, ((mkRat (619427) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (393173) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (242179) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (58783) 500000))⟩,
    ⟨8, 6, true, ((mkRat (60881) 250000))⟩,
    ⟨10, 7, true, ((mkRat (58851) 500000))⟩],
    [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (60881) 250000), (mkRat (834417) 1000000)), ((mkRat (58851) 500000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (619427) 1000000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (393173) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]⟩⟩

def mmpm_node_rppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (14451440427) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-17925492657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2919381043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-12118539017) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-92881930639) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-9628580479) 50000000000)),
    .box (0, 8, 9) true ((mkRat (41469420167) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-15766054827) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-23023372383) 250000000000)),
    .box (1, 3, 9) true ((mkRat (1360708217) 62500000000)),
    .box (1, 6, 7) true ((mkRat (3892336249) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-15782419717) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (2074025221) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-936967297) 100000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (420640658613) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (428809922069) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 7, 8) false .box, ((mkRat (304019683877) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (272635841387) 500000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (277049577931) 500000000000)))], #[⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [10, 3, 13, 1, 19], ⟨areaIndex (3, 4, 8), true, ((mkRat (67829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [9, 0, 6, 1, 20], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [9, 8, 12, 6, 22], ⟨areaIndex (4, 7, 9), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [27, 8, 14, 5, 13, 6, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (141121) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [5, 14, 12, 7, 8, 27, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (186077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [30, 1, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (62003) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 14, 15], ⟨areaIndex (4, 7, 8), true, ((mkRat (17919) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [22, 12, 8, 31, 16, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (820781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [24, 33, 11, 27, 24], ⟨areaIndex (3, 4, 8), false, ((mkRat (42771) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [25, 15, 13, 11, 5, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (150103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [25, 15, 13, 11, 9, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (28487) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [26, 15, 14, 29, 28, 5, 36], ⟨areaIndex (1, 3, 9), true, ((mkRat (244323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [26, 15, 14, 29, 9, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (142367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [39, 3, 13, 1, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (155827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [11, 38, 13, 5, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (160037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [40, 32, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (73941) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [42, 1, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (137637) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [22, 12, 8, 38, 16, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (82043) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [26, 15, 14, 29, 28, 5, 41], ⟨areaIndex (1, 3, 9), true, ((mkRat (125461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [42, 3, 13, 1, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (157769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [11, 45, 13, 5, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (161163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [46, 43, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (153459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 1, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (140601) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [22, 12, 8, 45, 16, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (82039) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [26, 15, 14, 29, 28, 5, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (25167) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [48, 3, 13, 1, 50], ⟨areaIndex (3, 4, 8), true, ((mkRat (79837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [11, 51, 13, 5, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (16129) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [52, 49, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (77587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [54, 1, 50], ⟨areaIndex (0, 4, 9), true, ((mkRat (282957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [22, 12, 8, 51, 16, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (164077) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [26, 15, 14, 29, 28, 5, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (125877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [54, 3, 13, 1, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (80129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [11, 57, 13, 5, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (32261) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [58, 55, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (155693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [60, 1, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (283481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [26, 15, 14, 29, 28, 5, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (62941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [60, 3, 13, 1, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (80217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [11, 62, 13, 5, 25], ⟨areaIndex (1, 3, 8), true, ((mkRat (80653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [63, 61, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (3117) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [65, 1, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (141819) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [24, 63, 11], ⟨areaIndex (4, 7, 8), false, ((mkRat (27699) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [67, 15, 14, 29, 28, 5, 64], ⟨areaIndex (1, 3, 9), true, ((mkRat (50357) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [65, 3, 13, 1, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (20061) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [69, 66, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (155897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [70, 1, 56], ⟨areaIndex (0, 4, 9), true, ((mkRat (56737) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [22, 12, 8, 68, 16, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (25637) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [70, 3, 13, 1, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (20063) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [73, 71, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (155911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 1, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (2837) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [74, 3, 13, 1, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (160509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [76, 75, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (31183) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [77, 1, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (35463) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [77, 3, 13, 1, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (16051) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [79, 78, 14, 1, 21], ⟨areaIndex (3, 4, 9), true, ((mkRat (38979) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [80, 1, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (56741) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 79 (3, 4, 8) false, [((mkRat (-116051) 100000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 80 (3, 4, 9) false, [((mkRat (-288979) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 4 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 2 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2663) 5000)), ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 14, (mkRat (93) 1000)⟩, ⟨.record 81, (mkRat (56741) 200000)⟩, ⟨.record 3, (mkRat (279) 1000)⟩, ⟨.record 35, (mkRat (42771) 100000)⟩, ⟨.record 1, (mkRat (37926928039) 40000000000)⟩, ⟨.record 21, (mkRat (428809922069) 500000000000)⟩⟩, false, ⟨.record 17, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-1395631116837) 1000000000000), []), ((mkRat (1395631116837) 1000000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-1395631116837) 1000000000000), [3, 11]), ((mkRat (1395631116837) 1000000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩],
    [⟨0, 11, true, ((mkRat (383561) 1000000))⟩,
    ⟨1, 12, true, ((mkRat (393791) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (3807) 15625))⟩,
    ⟨3, 7, true, ((mkRat (23543) 200000))⟩,
    ⟨4, 10, true, ((mkRat (620539) 1000000))⟩,
    ⟨2, 6, true, ((mkRat (60963) 250000))⟩,
    ⟨3, 7, true, ((mkRat (23547) 200000))⟩,
    ⟨2, 6, true, ((mkRat (24387) 100000))⟩],
    [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]⟩⟩

def mmpm_node_rppmmmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (51749) 500000), (mkRat (425501) 500000)), ((mkRat (103493) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (143891) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]

def mmpm_node_rppmmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmmmStage0SignData1 : List SignStep := (mmpm_node_rppmmmStage0.signs.drop 0).take 8
def mmpm_node_rppmmmStage0Facts1 : List SFact := mmpm_node_rppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage0Facts0
theorem mmpm_node_rppmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts0 mmpm_node_rppmmmStage0SignData1 = some mmpm_node_rppmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rppmmmStage0SignData2 : List SignStep := (mmpm_node_rppmmmStage0.signs.drop 8).take 8
def mmpm_node_rppmmmStage0Facts2 : List SFact := mmpm_node_rppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage0Facts1
theorem mmpm_node_rppmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts1 mmpm_node_rppmmmStage0SignData2 = some mmpm_node_rppmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rppmmmStage0SignData3 : List SignStep := (mmpm_node_rppmmmStage0.signs.drop 16).take 8
def mmpm_node_rppmmmStage0Facts3 : List SFact := mmpm_node_rppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage0Facts2
theorem mmpm_node_rppmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts2 mmpm_node_rppmmmStage0SignData3 = some mmpm_node_rppmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rppmmmStage0SignData4 : List SignStep := (mmpm_node_rppmmmStage0.signs.drop 24).take 4
def mmpm_node_rppmmmStage0Facts4 : List SFact := mmpm_node_rppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage0Facts3
theorem mmpm_node_rppmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts3 mmpm_node_rppmmmStage0SignData4 = some mmpm_node_rppmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts0 mmpm_node_rppmmmStage0.signs = some mmpm_node_rppmmmStage0Facts4 := by
  let chunks := mmpm_node_rppmmmStage0SignData1 ++ (mmpm_node_rppmmmStage0SignData2 ++ (mmpm_node_rppmmmStage0SignData3 ++ (mmpm_node_rppmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts0 steps = some mmpm_node_rppmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rppmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rppmmmStage0Signs3_checked (mmpm_node_rppmmmStage0Signs4_checked))))

theorem mmpm_node_rppmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rppmmmStage0.area.seeds (32,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Seeds_checked : mmpm_node_rppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage0Seeds0_checked, mmpm_node_rppmmmStage0Seeds1_checked, mmpm_node_rppmmmStage0Seeds2_checked, mmpm_node_rppmmmStage0Seeds3_checked, mmpm_node_rppmmmStage0Seeds4_checked]

def mmpm_node_rppmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (918456253) 3906250000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (2616218543) 6250000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (78889992371) 125000000000))⟩,
    ⟨39, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (42987801349) 50000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (314549183877) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨478, false, ((mkRat (28651098651) 50000000000))⟩,
    ⟨16, true, ((mkRat (23711) 250000))⟩,
    ⟨46, true, ((mkRat (100701) 500000))⟩,
    ⟨348, true, ((mkRat (132743) 1000000))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨349, true, ((mkRat (67983) 500000))⟩,
    ⟨19, true, ((mkRat (11789) 62500))⟩,
    ⟨139, true, ((mkRat (179459) 1000000))⟩,
    ⟨189, true, ((mkRat (2199) 20000))⟩,
    ⟨17, true, ((mkRat (11707) 31250))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨178, true, ((mkRat (5919) 20000))⟩,
    ⟨379, false, ((mkRat (71343) 125000))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨346, true, ((mkRat (56591) 500000))⟩,
    ⟨367, true, ((mkRat (148787) 1000000))⟩,
    ⟨39, false, ((mkRat (820821) 1000000))⟩,
    ⟨349, false, ((mkRat (210559) 500000))⟩,
    ⟨348, false, ((mkRat (42771) 100000))⟩,
    ⟨138, true, ((mkRat (5693) 40000))⟩,
    ⟨348, true, ((mkRat (67619) 500000))⟩,
    ⟨139, true, ((mkRat (117979) 500000))⟩,
    ⟨349, true, ((mkRat (136401) 1000000))⟩,
    ⟨348, true, ((mkRat (2403) 15625))⟩,
    ⟨49, true, ((mkRat (241719) 1000000))⟩,
    ⟨349, true, ((mkRat (72901) 500000))⟩,
    ⟨19, true, ((mkRat (49041) 250000))⟩,
    ⟨17, true, ((mkRat (95541) 250000))⟩,
    ⟨49, true, ((mkRat (136577) 500000))⟩,
    ⟨478, false, ((mkRat (280311) 500000))⟩,
    ⟨379, false, ((mkRat (140227) 250000))⟩,
    ⟨39, false, ((mkRat (2564) 3125))⟩,
    ⟨138, true, ((mkRat (154189) 1000000))⟩,
    ⟨139, true, ((mkRat (245957) 1000000))⟩,
    ⟨348, true, ((mkRat (157053) 1000000))⟩,
    ⟨349, true, ((mkRat (152461) 1000000))⟩,
    ⟨19, true, ((mkRat (200677) 1000000))⟩,
    ⟨17, true, ((mkRat (386677) 1000000))⟩,
    ⟨49, true, ((mkRat (140077) 500000))⟩,
    ⟨478, false, ((mkRat (557361) 1000000))⟩,
    ⟨379, false, ((mkRat (554249) 1000000))⟩,
    ⟨39, false, ((mkRat (41021) 50000))⟩,
    ⟨138, true, ((mkRat (157719) 1000000))⟩,
    ⟨139, true, ((mkRat (124423) 500000))⟩,
    ⟨348, true, ((mkRat (159329) 1000000))⟩,
    ⟨349, true, ((mkRat (154481) 1000000))⟩,
    ⟨19, true, ((mkRat (3164) 15625))⟩,
    ⟨17, true, ((mkRat (24281) 62500))⟩,
    ⟨49, true, ((mkRat (141117) 500000))⟩,
    ⟨478, false, ((mkRat (111017) 200000))⟩,
    ⟨379, false, ((mkRat (552229) 1000000))⟩,
    ⟨39, false, ((mkRat (410201) 500000))⟩,
    ⟨138, true, ((mkRat (158783) 1000000))⟩,
    ⟨139, true, ((mkRat (249927) 1000000))⟩,
    ⟨348, true, ((mkRat (160019) 1000000))⟩,
    ⟨138, true, ((mkRat (31793) 200000))⟩,
    ⟨349, true, ((mkRat (155093) 1000000))⟩,
    ⟨19, true, ((mkRat (203139) 1000000))⟩,
    ⟨17, true, ((mkRat (389139) 1000000))⟩,
    ⟨49, true, ((mkRat (17679) 62500))⟩,
    ⟨478, false, ((mkRat (110879) 200000))⟩,
    ⟨379, false, ((mkRat (551617) 1000000))⟩,
    ⟨38, false, ((mkRat (306939) 500000))⟩,
    ⟨39, false, ((mkRat (205099) 250000))⟩,
    ⟨138, true, ((mkRat (159141) 1000000))⟩,
    ⟨139, true, ((mkRat (125139) 500000))⟩,
    ⟨67, true, ((mkRat (124803) 1000000))⟩,
    ⟨348, true, ((mkRat (40057) 250000))⟩,
    ⟨138, true, ((mkRat (199) 1250))⟩,
    ⟨349, true, ((mkRat (155279) 1000000))⟩,
    ⟨19, true, ((mkRat (25419) 125000))⟩,
    ⟨17, true, ((mkRat (48669) 125000))⟩,
    ⟨49, true, ((mkRat (17691) 62500))⟩,
    ⟨478, false, ((mkRat (277093) 500000))⟩,
    ⟨379, false, ((mkRat (551431) 1000000))⟩,
    ⟨38, false, ((mkRat (153469) 250000))⟩,
    ⟨39, false, ((mkRat (410197) 500000))⟩,
    ⟨138, true, ((mkRat (79627) 500000))⟩,
    ⟨139, true, ((mkRat (62597) 250000))⟩,
    ⟨348, true, ((mkRat (40073) 250000))⟩,
    ⟨349, true, ((mkRat (19417) 125000))⟩,
    ⟨19, true, ((mkRat (203421) 1000000))⟩,
    ⟨17, true, ((mkRat (389421) 1000000))⟩,
    ⟨49, true, ((mkRat (56623) 200000))⟩,
    ⟨467, true, ((mkRat (51961) 125000))⟩,
    ⟨39, false, ((mkRat (820393) 1000000))⟩,
    ⟨348, true, ((mkRat (20039) 125000))⟩,
    ⟨349, true, ((mkRat (77677) 500000))⟩,
    ⟨19, true, ((mkRat (203443) 1000000))⟩,
    ⟨17, true, ((mkRat (389443) 1000000))⟩,
    ⟨49, true, ((mkRat (141567) 500000))⟩,
    ⟨348, true, ((mkRat (80159) 500000))⟩,
    ⟨349, true, ((mkRat (155359) 1000000))⟩,
    ⟨19, true, ((mkRat (203449) 1000000))⟩,
    ⟨17, true, ((mkRat (389449) 1000000))⟩,
    ⟨48, true, ((mkRat (98923) 200000))⟩,
    ⟨49, true, ((mkRat (283139) 1000000))⟩,
    ⟨379, false, ((mkRat (551351) 1000000))⟩,
    ⟨46, true, ((mkRat (218577) 1000000))⟩,
    ⟨18, true, ((mkRat (67353) 250000))⟩,
    ⟨16, true, ((mkRat (102703) 1000000))⟩,
    ⟨348, true, ((mkRat (160319) 1000000))⟩,
    ⟨349, true, ((mkRat (155361) 1000000))⟩,
    ⟨49, true, ((mkRat (283141) 1000000))⟩]
theorem mmpm_node_rppmmmStage0Records_eq : mmpm_node_rppmmmStage0Records = mmpm_node_rppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmStage0Area0_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area1_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area2_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area3_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area4_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area5_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area6_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area7_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area8_checked :
    mmpm_node_rppmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records (96,9) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Area_checked :
    mmpm_node_rppmmmStage0.area.check .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 9)] mmpm_node_rppmmmStage0Records_eq (by decide +kernel) mmpm_node_rppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage0Area0_checked, mmpm_node_rppmmmStage0Area1_checked, mmpm_node_rppmmmStage0Area2_checked, mmpm_node_rppmmmStage0Area3_checked, mmpm_node_rppmmmStage0Area4_checked, mmpm_node_rppmmmStage0Area5_checked, mmpm_node_rppmmmStage0Area6_checked, mmpm_node_rppmmmStage0Area7_checked, mmpm_node_rppmmmStage0Area8_checked]

theorem mmpm_node_rppmmmStage0Factors0_checked :
    (listSlice mmpm_node_rppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Factors1_checked :
    (listSlice mmpm_node_rppmmmStage0.coordinate.factors (8,6)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Factors_checked : mmpm_node_rppmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage0Factors0_checked, mmpm_node_rppmmmStage0Factors1_checked]

def mmpm_node_rppmmmStage0CutData1 : List Cut := (mmpm_node_rppmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmStage0CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (14003) 125000), (mkRat (834417) 1000000)), ((mkRat (103493) 1000000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (149731) 250000), (mkRat (448253) 500000)), ((mkRat (36229) 100000), (mkRat (680931) 1000000)), ((mkRat (36229) 100000), (mkRat (21547) 31250)), ((mkRat (143891) 250000), (mkRat (448253) 500000))]
theorem mmpm_node_rppmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0CutData1 = some mmpm_node_rppmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmStage0CutData2 : List Cut := (mmpm_node_rppmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmmStage0CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (215233) 1000000), (mkRat (834417) 1000000)), ((mkRat (103493) 1000000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (149731) 250000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (386409) 1000000), (mkRat (21547) 31250)), ((mkRat (584833) 1000000), (mkRat (110991) 125000))]
theorem mmpm_node_rppmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0CutBox1 mmpm_node_rppmmmStage0CutData2 = some mmpm_node_rppmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rppmmmStage0CutData3 : List Cut := (mmpm_node_rppmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmmStage0CutBox3 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (14397) 62500), (mkRat (834417) 1000000)), ((mkRat (116087) 1000000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (149731) 250000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (386409) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0CutBox2 mmpm_node_rppmmmStage0CutData3 = some mmpm_node_rppmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rppmmmStage0CutData4 : List Cut := (mmpm_node_rppmmmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rppmmmStage0CutBox4 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (60881) 250000), (mkRat (834417) 1000000)), ((mkRat (58783) 500000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (619427) 1000000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (393173) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0CutBox3 mmpm_node_rppmmmStage0CutData4 = some mmpm_node_rppmmmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rppmmmStage0CutData5 : List Cut := (mmpm_node_rppmmmStage0.coordinate.updates.drop 20).take 1
def mmpm_node_rppmmmStage0CutBox5 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (60881) 250000), (mkRat (834417) 1000000)), ((mkRat (58851) 500000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (619427) 1000000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (393173) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmStage0Cut5_checked : fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0CutBox4 mmpm_node_rppmmmStage0CutData5 = some mmpm_node_rppmmmStage0CutBox5 := by
  decide +kernel

theorem mmpm_node_rppmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0.coordinate.updates = some mmpm_node_rppmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rppmmmStage0CutData1 ++ (mmpm_node_rppmmmStage0CutData2 ++ (mmpm_node_rppmmmStage0CutData3 ++ (mmpm_node_rppmmmStage0CutData4 ++ (mmpm_node_rppmmmStage0CutData5))))
  have hUpdates : chunks = mmpm_node_rppmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmStage0CutBox5 = mmpm_node_rppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0Input updates = some mmpm_node_rppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rppmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rppmmmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rppmmmStage0Cut4_checked (mmpm_node_rppmmmStage0Cut5_checked))))))

theorem mmpm_node_rppmmmStage0Coordinate_checked :
    mmpm_node_rppmmmStage0.coordinate.check .mmpm mmpm_node_rppmmmStage0Input mmpm_node_rppmmmStage0Facts4 mmpm_node_rppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmStage0Factors_checked mmpm_node_rppmmmStage0Cuts_checked

theorem mmpm_node_rppmmmStage0_checked : mmpm_node_rppmmmStage0.check .mmpm mmpm_node_rppmmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmStage0Signs_checked mmpm_node_rppmmmStage0Area_checked (mmpm_node_rppmmmStage0Records_eq ▸ mmpm_node_rppmmmStage0Coordinate_checked)

def mmpm_node_rppmmmStage1Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (60881) 250000), (mkRat (834417) 1000000)), ((mkRat (58851) 500000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (619427) 1000000), (mkRat (448253) 500000)), ((mkRat (383349) 1000000), (mkRat (680931) 1000000)), ((mkRat (393173) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]

def mmpm_node_rppmmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))

def mmpm_node_rppmmmStage1SignData1 : List SignStep := (mmpm_node_rppmmmStage1.signs.drop 0).take 8
def mmpm_node_rppmmmStage1Facts1 : List SFact := mmpm_node_rppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage1Facts0
theorem mmpm_node_rppmmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts0 mmpm_node_rppmmmStage1SignData1 = some mmpm_node_rppmmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rppmmmStage1SignData2 : List SignStep := (mmpm_node_rppmmmStage1.signs.drop 8).take 8
def mmpm_node_rppmmmStage1Facts2 : List SFact := mmpm_node_rppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage1Facts1
theorem mmpm_node_rppmmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts1 mmpm_node_rppmmmStage1SignData2 = some mmpm_node_rppmmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rppmmmStage1SignData3 : List SignStep := (mmpm_node_rppmmmStage1.signs.drop 16).take 8
def mmpm_node_rppmmmStage1Facts3 : List SFact := mmpm_node_rppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage1Facts2
theorem mmpm_node_rppmmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts2 mmpm_node_rppmmmStage1SignData3 = some mmpm_node_rppmmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rppmmmStage1SignData4 : List SignStep := (mmpm_node_rppmmmStage1.signs.drop 24).take 4
def mmpm_node_rppmmmStage1Facts4 : List SFact := mmpm_node_rppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmStage1Facts3
theorem mmpm_node_rppmmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts3 mmpm_node_rppmmmStage1SignData4 = some mmpm_node_rppmmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts0 mmpm_node_rppmmmStage1.signs = some mmpm_node_rppmmmStage1Facts4 := by
  let chunks := mmpm_node_rppmmmStage1SignData1 ++ (mmpm_node_rppmmmStage1SignData2 ++ (mmpm_node_rppmmmStage1SignData3 ++ (mmpm_node_rppmmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts0 steps = some mmpm_node_rppmmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmStage1Signs1_checked (replaySigns_compose mmpm_node_rppmmmStage1Signs2_checked (replaySigns_compose mmpm_node_rppmmmStage1Signs3_checked (mmpm_node_rppmmmStage1Signs4_checked))))

theorem mmpm_node_rppmmmStage1Seeds0_checked :
    (listSlice mmpm_node_rppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Seeds1_checked :
    (listSlice mmpm_node_rppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Seeds2_checked :
    (listSlice mmpm_node_rppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Seeds3_checked :
    (listSlice mmpm_node_rppmmmStage1.area.seeds (24,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Seeds_checked : mmpm_node_rppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage1Seeds0_checked, mmpm_node_rppmmmStage1Seeds1_checked, mmpm_node_rppmmmStage1Seeds2_checked, mmpm_node_rppmmmStage1Seeds3_checked]

def mmpm_node_rppmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (420640658613) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (428809922069) 500000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨178, false, ((mkRat (304019683877) 500000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (272635841387) 500000000000))⟩,
    ⟨478, false, ((mkRat (277049577931) 500000000000))⟩,
    ⟨348, true, ((mkRat (67829) 500000))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨479, true, ((mkRat (3147) 31250))⟩,
    ⟨349, true, ((mkRat (141121) 1000000))⟩,
    ⟨139, true, ((mkRat (186077) 1000000))⟩,
    ⟨49, true, ((mkRat (62003) 250000))⟩,
    ⟨478, true, ((mkRat (17919) 62500))⟩,
    ⟨39, false, ((mkRat (820781) 1000000))⟩,
    ⟨348, false, ((mkRat (42771) 100000))⟩,
    ⟨138, true, ((mkRat (150103) 1000000))⟩,
    ⟨348, true, ((mkRat (28487) 200000))⟩,
    ⟨139, true, ((mkRat (244323) 1000000))⟩,
    ⟨349, true, ((mkRat (142367) 1000000))⟩,
    ⟨348, true, ((mkRat (155827) 1000000))⟩,
    ⟨138, true, ((mkRat (160037) 1000000))⟩,
    ⟨349, true, ((mkRat (73941) 500000))⟩,
    ⟨49, true, ((mkRat (137637) 500000))⟩,
    ⟨39, false, ((mkRat (82043) 100000))⟩,
    ⟨139, true, ((mkRat (125461) 500000))⟩,
    ⟨348, true, ((mkRat (157769) 1000000))⟩,
    ⟨138, true, ((mkRat (161163) 1000000))⟩,
    ⟨349, true, ((mkRat (153459) 1000000))⟩,
    ⟨49, true, ((mkRat (140601) 500000))⟩,
    ⟨39, false, ((mkRat (82039) 100000))⟩,
    ⟨139, true, ((mkRat (25167) 100000))⟩,
    ⟨348, true, ((mkRat (79837) 500000))⟩,
    ⟨138, true, ((mkRat (16129) 100000))⟩,
    ⟨349, true, ((mkRat (77587) 500000))⟩,
    ⟨49, true, ((mkRat (282957) 1000000))⟩,
    ⟨39, false, ((mkRat (164077) 200000))⟩,
    ⟨139, true, ((mkRat (125877) 500000))⟩,
    ⟨348, true, ((mkRat (80129) 500000))⟩,
    ⟨138, true, ((mkRat (32261) 200000))⟩,
    ⟨349, true, ((mkRat (155693) 1000000))⟩,
    ⟨49, true, ((mkRat (283481) 1000000))⟩,
    ⟨139, true, ((mkRat (62941) 250000))⟩,
    ⟨348, true, ((mkRat (80217) 500000))⟩,
    ⟨138, true, ((mkRat (80653) 500000))⟩,
    ⟨349, true, ((mkRat (3117) 20000))⟩,
    ⟨49, true, ((mkRat (141819) 500000))⟩,
    ⟨478, false, ((mkRat (27699) 50000))⟩,
    ⟨139, true, ((mkRat (50357) 200000))⟩,
    ⟨348, true, ((mkRat (20061) 125000))⟩,
    ⟨349, true, ((mkRat (155897) 1000000))⟩,
    ⟨49, true, ((mkRat (56737) 200000))⟩,
    ⟨39, false, ((mkRat (25637) 31250))⟩,
    ⟨348, true, ((mkRat (20063) 125000))⟩,
    ⟨349, true, ((mkRat (155911) 1000000))⟩,
    ⟨49, true, ((mkRat (2837) 10000))⟩,
    ⟨348, true, ((mkRat (160509) 1000000))⟩,
    ⟨349, true, ((mkRat (31183) 200000))⟩,
    ⟨49, true, ((mkRat (35463) 125000))⟩,
    ⟨348, true, ((mkRat (16051) 100000))⟩,
    ⟨349, true, ((mkRat (38979) 250000))⟩,
    ⟨49, true, ((mkRat (56741) 200000))⟩]
theorem mmpm_node_rppmmmStage1Records_eq : mmpm_node_rppmmmStage1Records = mmpm_node_rppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmStage1Area0_checked :
    mmpm_node_rppmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Area1_checked :
    mmpm_node_rppmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Area2_checked :
    mmpm_node_rppmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Area3_checked :
    mmpm_node_rppmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Area4_checked :
    mmpm_node_rppmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records (48,7) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Area_checked :
    mmpm_node_rppmmmStage1.area.check .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 7)] mmpm_node_rppmmmStage1Records_eq (by decide +kernel) mmpm_node_rppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage1Area0_checked, mmpm_node_rppmmmStage1Area1_checked, mmpm_node_rppmmmStage1Area2_checked, mmpm_node_rppmmmStage1Area3_checked, mmpm_node_rppmmmStage1Area4_checked]

theorem mmpm_node_rppmmmStage1Factors0_checked :
    (listSlice mmpm_node_rppmmmStage1.coordinate.factors (0,5)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Factors_checked : mmpm_node_rppmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmStage1Factors0_checked]

def mmpm_node_rppmmmStage1CutData1 : List Cut := (mmpm_node_rppmmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmStage1CutBox1 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (3807) 15625), (mkRat (834417) 1000000)), ((mkRat (23543) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmStage1Cut1_checked : fastRefineBox (mmpm_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1CutData1 = some mmpm_node_rppmmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmStage1CutData2 : List Cut := (mmpm_node_rppmmmStage1.coordinate.updates.drop 5).take 3
def mmpm_node_rppmmmStage1CutBox2 : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]
theorem mmpm_node_rppmmmStage1Cut2_checked : fastRefineBox (mmpm_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage1CutBox1 mmpm_node_rppmmmStage1CutData2 = some mmpm_node_rppmmmStage1CutBox2 := by
  decide +kernel

theorem mmpm_node_rppmmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1.coordinate.updates = some mmpm_node_rppmmmStage1.coordinate.final := by
  let chunks := mmpm_node_rppmmmStage1CutData1 ++ (mmpm_node_rppmmmStage1CutData2)
  have hUpdates : chunks = mmpm_node_rppmmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmStage1CutBox2 = mmpm_node_rppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage1Input updates = some mmpm_node_rppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmStage1Cut1_checked (mmpm_node_rppmmmStage1Cut2_checked)))

theorem mmpm_node_rppmmmStage1Coordinate_checked :
    mmpm_node_rppmmmStage1.coordinate.check .mmpm mmpm_node_rppmmmStage1Input mmpm_node_rppmmmStage1Facts4 mmpm_node_rppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmStage1Factors_checked mmpm_node_rppmmmStage1Cuts_checked

theorem mmpm_node_rppmmmStage1_checked : mmpm_node_rppmmmStage1.check .mmpm mmpm_node_rppmmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmStage1Signs_checked mmpm_node_rppmmmStage1Area_checked (mmpm_node_rppmmmStage1Records_eq ▸ mmpm_node_rppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
