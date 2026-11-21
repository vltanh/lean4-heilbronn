module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 2, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨7, 1, 3, 8, 9⟩ ((1, 7, 8), false),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (986153559) 2000000000)),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (14277588353) 40000000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (48003155567) 250000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (7655076881) 50000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (573) 625))),
    (.cap (0, 1, 7) false .box, ((mkRat (573) 625))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (7864269583) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (986153559) 2000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (565280619589) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (5572720417) 10000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [37, 28, 13], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [40, 31, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (472223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [5, 14, 6, 9, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (426393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [6, 12, 48, 10, 41], ⟨areaIndex (0, 3, 6), true, ((mkRat (202287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [27, 20, 29, 18, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (132839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (205049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [27, 8, 31, 5, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (32341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [27, 8, 31, 5, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (27017) 100000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [20, 12, 24, 49, 50, 10, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (34349) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [16, 10, 19, 4, 17, 6, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (130051) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [51, 10, 21, 6, 19, 7, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (156741) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [51, 14, 27, 1, 23, 6, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (199523) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [56, 14, 30, 6, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (24681) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [52, 14, 31, 6, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (43607) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [10, 57, 14, 19, 12, 20, 34], ⟨areaIndex (6, 7, 9), true, ((mkRat (5947) 50000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 33, 27, 13, 53, 28, 38], ⟨areaIndex (4, 7, 8), true, ((mkRat (77537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [26, 5, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [52, 5, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (213679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 47], ⟨areaIndex (0, 3, 9), true, ((mkRat (142237) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 60], ⟨areaIndex (0, 7, 9), true, ((mkRat (15247) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [55, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (316051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 59, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (90107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [34, 19, 49, 54, 53, 23, 27], ⟨areaIndex (4, 6, 9), true, ((mkRat (27743) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [37, 28, 13, 64, 5, 43], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [38, 58, 12, 49, 0, 51, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (17) 160))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [70, 31, 59, 27, 36, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [70, 31, 59, 27, 5, 8], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [70, 31, 59, 27, 63, 39, 13], ⟨areaIndex (0, 7, 9), false, ((mkRat (460487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [70, 31, 59, 27, 26, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (72327) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 75, 66], ⟨areaIndex (0, 4, 9), false, ((mkRat (461777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 62, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (92577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [63, 12, 65, 10, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (262497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 76], ⟨areaIndex (1, 3, 4), true, ((mkRat (209687) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [20, 12, 24, 78, 57, 10, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (192921) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [67, 10, 19, 77, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (35939) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [79, 10, 71, 63, 19, 62, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (180097) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [82, 66, 69, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (79367) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [68, 66, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (204661) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 66, 82, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (129441) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [11, 27, 15, 82, 12, 68, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (1459) 15625))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 33, 27, 13, 73, 28, 72], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 76], ⟨areaIndex (0, 3, 9), true, ((mkRat (289697) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 85], ⟨areaIndex (0, 7, 9), true, ((mkRat (315441) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [11, 12, 86], ⟨areaIndex (0, 8, 9), true, ((mkRat (17461) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [81, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (82439) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 84, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (390661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [34, 19, 78, 80, 73, 23, 27], ⟨areaIndex (4, 6, 9), true, ((mkRat (55973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 83, 12, 78, 0, 79, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (106983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 85, 12, 10, 63, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (132303) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [70, 31, 84, 27, 26, 87], ⟨areaIndex (4, 7, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 89], ⟨areaIndex (0, 4, 7), true, ((mkRat (148083) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [39, 96, 89], ⟨areaIndex (0, 4, 9), false, ((mkRat (450727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 97, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (371211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 98], ⟨areaIndex (1, 3, 4), true, ((mkRat (53707) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [91, 10, 19, 99, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (72619) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [100, 10, 94, 63, 19, 97, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (182177) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [102, 89, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (16231) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [92, 89, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (109639) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 89, 102, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (26403) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [11, 27, 90, 102, 12, 92, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (96873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 98], ⟨areaIndex (0, 3, 9), true, ((mkRat (147611) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 105], ⟨areaIndex (0, 7, 9), true, ((mkRat (63603) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [11, 12, 106], ⟨areaIndex (0, 8, 9), true, ((mkRat (282873) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [101, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (165619) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 104, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (202639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 103, 12, 95, 0, 100, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 108, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (448153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 105, 12, 10, 63, 107], ⟨areaIndex (0, 3, 6), true, ((mkRat (133419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 108], ⟨areaIndex (0, 4, 7), true, ((mkRat (742989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 115, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (371453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 113], ⟨areaIndex (1, 3, 4), true, ((mkRat (108031) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [110, 10, 19, 116, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (145413) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [117, 10, 112, 63, 19, 115, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (36611) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [119, 108, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (163131) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [111, 108, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (112741) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 108, 119, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (132771) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [11, 27, 109, 119, 12, 111, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (99141) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 113], ⟨areaIndex (0, 3, 9), true, ((mkRat (296509) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 122], ⟨areaIndex (0, 7, 9), true, ((mkRat (318771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [11, 12, 123], ⟨areaIndex (0, 8, 9), true, ((mkRat (285141) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [118, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (331413) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 121, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (205741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 120, 12, 114, 0, 117, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 125, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (447397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 122, 12, 10, 63, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (133679) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [43, 87, 28, 128, 36, 39], ⟨areaIndex (0, 4, 8), false, ((mkRat (835791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 125], ⟨areaIndex (0, 4, 7), true, ((mkRat (148749) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 133, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (92881) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 12, 131, 73, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (210007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 130], ⟨areaIndex (1, 3, 4), true, ((mkRat (216427) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [127, 10, 19, 134, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (145437) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [136, 10, 129, 63, 19, 133, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (91643) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [138, 125, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (40841) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [128, 125, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (56997) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 125, 138, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (26597) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [11, 27, 126, 138, 12, 128, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (10021) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [128, 5, 132], ⟨areaIndex (0, 3, 8), true, ((mkRat (261931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 130], ⟨areaIndex (0, 3, 9), true, ((mkRat (296887) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 141], ⟨areaIndex (0, 7, 9), true, ((mkRat (63797) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [137, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (331437) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 140, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (103497) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [31, 93, 142], ⟨areaIndex (4, 6, 8), true, ((mkRat (76289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 139, 12, 131, 0, 136, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (10779) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 145, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (447183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [132, 148, 11, 135, 143, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (59333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 141, 12, 10, 63, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (267511) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 145], ⟨areaIndex (0, 4, 7), true, ((mkRat (743959) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [28, 151, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (105833) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 153, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (46443) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [147, 154, 138, 28, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (47633) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 150], ⟨areaIndex (1, 3, 4), true, ((mkRat (21653) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [146, 10, 19, 155, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (72721) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [157, 10, 149, 63, 19, 153, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (183353) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [159, 145, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (16343) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [147, 145, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (114481) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 145, 159, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (66523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 150], ⟨areaIndex (0, 3, 9), true, ((mkRat (148497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 162], ⟨areaIndex (0, 7, 9), true, ((mkRat (159523) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [158, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (165721) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 161, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (207481) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [28, 156, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (84833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 160, 12, 152, 0, 157, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 164, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (223561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 162, 12, 10, 63, 163], ⟨areaIndex (0, 3, 6), true, ((mkRat (133777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [43, 87, 28, 166, 159, 167], ⟨areaIndex (3, 6, 8), true, ((mkRat (29889) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 164], ⟨areaIndex (0, 4, 7), true, ((mkRat (37201) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [28, 171, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (53139) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 172, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (7431) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [166, 173, 159, 28, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (119799) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 169], ⟨areaIndex (1, 3, 4), true, ((mkRat (2707) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 6), [165, 10, 19, 174, 17, 63, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (145443) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [176, 10, 168, 63, 19, 172, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (183373) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [178, 164, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (3269) 20000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [166, 164, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (22933) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 164, 178, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (16633) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 169], ⟨areaIndex (0, 3, 9), true, ((mkRat (594049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 181], ⟨areaIndex (0, 7, 9), true, ((mkRat (39883) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [177, 17, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (331443) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 180, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (41533) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [28, 175, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (212799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 179, 12, 170, 0, 176, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (53903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 183, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (6986) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 181, 12, 10, 63, 182], ⟨areaIndex (0, 3, 6), true, ((mkRat (133783) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [43, 87, 28, 185, 178, 186], ⟨areaIndex (3, 6, 8), true, ((mkRat (60011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 183], ⟨areaIndex (0, 4, 7), true, ((mkRat (372019) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [28, 190, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (106511) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 191, 3, 63, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (11611) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [185, 192, 178, 28, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (120137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 188], ⟨areaIndex (1, 3, 4), true, ((mkRat (216569) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [195, 10, 187, 63, 19, 191, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (91689) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [196, 183, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (32691) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [185, 183, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (229467) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 183, 196, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (133069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 188], ⟨areaIndex (0, 3, 9), true, ((mkRat (594067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 199], ⟨areaIndex (0, 7, 9), true, ((mkRat (319069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 198, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (415467) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [28, 194, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (213137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 197, 12, 189, 0, 195, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (107807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 201, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (447099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 199, 12, 10, 63, 200], ⟨areaIndex (0, 3, 6), true, ((mkRat (26757) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [43, 87, 28, 202, 196, 203], ⟨areaIndex (3, 6, 8), true, ((mkRat (48093) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 201], ⟨areaIndex (0, 4, 7), true, ((mkRat (744043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [28, 207, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (85293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [25, 195, 26, 184, 42], ⟨areaIndex (2, 3, 4), true, ((mkRat (139201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [202, 209, 196, 28, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (240563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 205], ⟨areaIndex (1, 3, 4), true, ((mkRat (216571) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [212, 10, 204, 63, 19, 208, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (183379) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [212, 201, 27, 1, 23, 63, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (221213) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [213, 201, 93, 63, 27, 10, 39], ⟨areaIndex (3, 6, 9), true, ((mkRat (2554) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [202, 201, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (114759) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 201, 213, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (13307) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 5, 205], ⟨areaIndex (0, 3, 9), true, ((mkRat (74259) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [10, 12, 217], ⟨areaIndex (0, 7, 9), true, ((mkRat (31907) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 216, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (207759) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [28, 211, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (426563) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 216, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (207759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [72, 215, 12, 206, 0, 212, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (3369) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 4, false⟩, [39, 96, 219, 73, 39], ⟨areaIndex (0, 4, 9), false, ((mkRat (223549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [74, 217, 12, 10, 63, 218], ⟨areaIndex (0, 3, 6), true, ((mkRat (267571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 6, true⟩, [43, 87, 28, 220, 213, 221], ⟨areaIndex (3, 6, 8), true, ((mkRat (240641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [43, 96, 222, 27, 2, 3, 193], ⟨areaIndex (0, 2, 9), true, ((mkRat (287449) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [96, 73, 219], ⟨areaIndex (0, 4, 7), true, ((mkRat (186011) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [222, 214, 24], ⟨areaIndex (1, 3, 7), true, ((mkRat (729731) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [28, 226, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (426641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 9⟩), [193, 12, 227, 10, 74], ⟨areaIndex (0, 2, 6), true, ((mkRat (133091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [220, 230, 213, 28, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (240681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 0, 23, 5, 224], ⟨areaIndex (1, 3, 4), true, ((mkRat (54143) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [229, 12, 24, 225, 214, 10, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (203351) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [233, 10, 223, 63, 19, 228, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (9169) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [220, 219, 31, 63, 27, 13, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (7173) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [10, 27, 219, 235, 12, 26, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (133071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [19, 225, 234], ⟨areaIndex (0, 1, 3), true, ((mkRat (281961) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [27, 236, 31], ⟨areaIndex (3, 4, 8), true, ((mkRat (25971) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [28, 232, 32], ⟨areaIndex (3, 6, 7), true, ((mkRat (426681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [28, 236, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (25971) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [96, 93, 237], ⟨areaIndex (4, 6, 7), true, ((mkRat (19511) 50000))⟩⟩]⟩,
   ⟨[⟨.endpoint 238 (0, 1, 3) false, [((mkRat (-281961) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 210 (2, 3, 4) true, [((mkRat (360799) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 184 (1, 2, 3) true, [((mkRat (-331443) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 231 (0, 2, 6) true, [((mkRat (-133091) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 240 (3, 6, 7) false, [((mkRat (-426681) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 242 (4, 6, 7) true, [((mkRat (-19511) 50000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 234 (0, 1, 6) false, [((mkRat (-203351) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 87 (4, 7, 8) false, [((mkRat (-19787) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 239 (3, 4, 8) false, [((mkRat (-88471) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 241 (3, 7, 9) true, [((mkRat (-25971) 62500), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 10 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 12 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 225 (0, 3, 6) true, [((mkRat (-267571) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 6, 8, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 11]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 26 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 22 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 33 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 0, true, ((mkRat (281961) 500000))⟩,
    ⟨1, 0, true, ((mkRat (347) 500))⟩,
    ⟨2, 1, false, ((mkRat (452201) 500000))⟩,
    ⟨3, 1, false, ((mkRat (849403) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (156687) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (525153) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (565731) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (44361) 200000))⟩,
    ⟨8, 11, false, ((mkRat (205959) 250000))⟩,
    ⟨9, 10, true, ((mkRat (740041) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (667373) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (134389) 250000))⟩,
    ⟨11, 12, true, ((mkRat (379977) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (41711) 62500))⟩,
    ⟨12, 13, false, ((mkRat (821313) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (286807) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (245923) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (73129) 250000))⟩,
    ⟨16, 10, true, ((mkRat (761693) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (560531) 1000000))⟩,
    ⟨18, 2, true, ((mkRat (6843) 62500))⟩,
    ⟨19, 3, false, ((mkRat (110337) 500000))⟩,
    ⟨19, 8, true, ((mkRat (880759) 1000000))⟩,
    ⟨19, 9, true, ((mkRat (220457) 250000))⟩,
    ⟨20, 0, false, ((mkRat (57133) 62500))⟩,
    ⟨5, 6, false, ((mkRat (520859) 1000000))⟩,
    ⟨21, 10, false, ((mkRat (447783) 500000))⟩,
    ⟨9, 11, true, ((mkRat (168857) 250000))⟩,
    ⟨10, 12, false, ((mkRat (4267) 8000))⟩,
    ⟨11, 12, true, ((mkRat (38617) 100000))⟩,
    ⟨11, 13, true, ((mkRat (168857) 250000))⟩,
    ⟨12, 13, false, ((mkRat (51233) 62500))⟩,
    ⟨22, 11, false, ((mkRat (821683) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (309861) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (129713) 500000))⟩,
    ⟨16, 10, true, ((mkRat (76251) 100000))⟩,
    ⟨17, 7, false, ((mkRat (13961) 25000))⟩,
    ⟨23, 3, true, ((mkRat (12717) 125000))⟩,
    ⟨3, 1, false, ((mkRat (53051) 62500))⟩,
    ⟨19, 2, false, ((mkRat (227399) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (440531) 500000))⟩,
    ⟨19, 9, true, ((mkRat (882089) 1000000))⟩,
    ⟨20, 0, false, ((mkRat (457027) 500000))⟩,
    ⟨9, 11, true, ((mkRat (675619) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (388011) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (675619) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (818541) 1000000))⟩,
    ⟨22, 11, false, ((mkRat (820921) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (80459) 250000))⟩,
    ⟨14, 6, true, ((mkRat (10647) 40000))⟩,
    ⟨16, 10, true, ((mkRat (381367) 500000))⟩,
    ⟨17, 7, false, ((mkRat (13951) 25000))⟩],
    [((mkRat (347) 500), (mkRat (457027) 500000)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10647) 40000), (mkRat (520859) 1000000)), ((mkRat (80459) 250000), (mkRat (13951) 25000)), ((mkRat (440531) 500000), 1), ((mkRat (882089) 1000000), 1), ((mkRat (381367) 500000), (mkRat (447783) 500000)), ((mkRat (675619) 1000000), (mkRat (820921) 1000000)), ((mkRat (388011) 1000000), (mkRat (4267) 8000)), ((mkRat (675619) 1000000), (mkRat (818541) 1000000))]⟩⟩

def mmmm_node_rmmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-203393184259) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-235984093583) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-4434640467) 8000000000)),
    .box (0, 4, 6) false ((mkRat (-1787876013) 12500000000)),
    .box (0, 4, 8) false ((mkRat (-290789039623) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-103690141683) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-30943613689) 500000000000)),
    .box (0, 8, 9) true ((mkRat (-77458843971) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-123698155169) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-76137781817) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-28530011477) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-5598938641) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-33970755819) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-94127405361) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-13946332489) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-8270437663) 500000000000)),
    .box (2, 4, 8) false ((mkRat (-169151334949) 500000000000)),
    .box (2, 4, 9) false ((mkRat (18210165051) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-9932624581) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-272111103) 12500000000)),
    .box (2, 7, 9) true ((mkRat (-194397839021) 1000000000000)),
    .box (2, 8, 9) true ((mkRat (-136815146877) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-68155355757) 500000000000)),
    .box (3, 6, 9) false ((mkRat (3252316457) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-28438905423) 200000000000)),
    .box (4, 6, 9) true ((mkRat (4683609993) 200000000000)),
    .box (6, 7, 9) true ((mkRat (45793913427) 1000000000000)),
    .box (6, 8, 9) true ((mkRat (11856892539) 1000000000000)),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (476280765021) 1000000000000)),
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (139049702397) 500000000000)),
    .capacity ⟨(1, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (318491873807) 500000000000))],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (141750541) 500000000))),
    (.floor (0, 1, 3) false, ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 2, 6) true, ((mkRat (32867742877) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (275992388357) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (474909476537) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (235984093583) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (4434640467) 8000000000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 7) true, ((mkRat (618616581) 6250000000))),
    (.floor (2, 4, 7) false, ((mkRat (293161574319) 500000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (457027) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (457027) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204648921141) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (28235446367) 31250000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (48503653227) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (113782474187) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (103353903177) 125000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (476280765021) 1000000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30843948123) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (55657) 62500))),
    (.cap (1, 3, 8) true .box, ((mkRat (10162344903) 15625000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (83310258631) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (6249334931) 7812500000))),
    (.cap (3, 4, 8) false .box, ((mkRat (68256865263) 125000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [40, 28, 17], ⟨areaIndex (0, 1, 9), false, ((mkRat (111649) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [33, 8, 15], ⟨areaIndex (0, 3, 7), true, ((mkRat (41123) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [44, 35, 17], ⟨areaIndex (0, 4, 9), false, ((mkRat (28427) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [53, 14, 9, 12, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (59179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [23, 2, 27, 1, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (81943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 7⟩), [29, 56, 31, 18, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (235647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [32, 2, 27, 7, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (106613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [32, 11, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (139981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [51, 54, 32, 11, 7], ⟨areaIndex (4, 8, 9), false, ((mkRat (193533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [34, 59, 35, 10, 44], ⟨areaIndex (4, 7, 9), true, ((mkRat (27387) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 9⟩), [57, 61, 30, 32, 50], ⟨areaIndex (2, 4, 9), true, ((mkRat (100439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [33, 3, 22, 15, 41], ⟨areaIndex (1, 7, 8), true, ((mkRat (28573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [31, 15, 33, 10, 41], ⟨areaIndex (4, 7, 8), true, ((mkRat (28573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [20, 17, 28, 6, 40], ⟨areaIndex (2, 8, 9), true, ((mkRat (267889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [62, 28, 65, 27, 60], ⟨areaIndex (1, 2, 9), true, ((mkRat (35399) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 8 9), [20, 14, 28, 5, 66, 13, 49], ⟨areaIndex (0, 1, 6), true, ((mkRat (55953) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [58, 12, 24, 53, 21, 10, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (159249) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [58, 16, 32, 3, 27, 53, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (203483) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [12, 20, 36, 0, 15, 19, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (100867) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [12, 69, 16, 21, 14, 22, 38], ⟨areaIndex (6, 7, 9), true, ((mkRat (1197) 10000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [7, 28, 32, 4, 9, 26, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (62863) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 32, 28, 7, 17, 58, 51], ⟨areaIndex (0, 1, 9), true, ((mkRat (97227) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [4, 32, 28, 7, 17, 58, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (475519) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [15, 32, 37, 7, 16, 74, 50], ⟨areaIndex (0, 8, 9), true, ((mkRat (57419) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [63, 32, 37, 58, 28, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (178843) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 6 7 8 9), [36, 32, 37, 68, 71, 74, 50], ⟨areaIndex (6, 8, 9), true, ((mkRat (25121) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [28, 10, 75, 25, 73, 64, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (35867) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [7, 37, 32, 15, 72, 33, 42], ⟨areaIndex (4, 7, 8), true, ((mkRat (162633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [76, 39, 73], ⟨areaIndex (0, 7, 9), false, ((mkRat (346303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [28, 73, 75], ⟨areaIndex (0, 1, 8), true, ((mkRat (769003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [78, 72, 16], ⟨areaIndex (0, 4, 7), true, ((mkRat (15453) 20000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [12, 14, 71], ⟨areaIndex (0, 7, 9), true, ((mkRat (3057) 10000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [70, 14, 77], ⟨areaIndex (0, 8, 9), true, ((mkRat (294351) 1000000))⟩⟩,
    ⟨.support (.relation (.supportQuad (0, 9, 7, 8) [6] false 0)) ⟨areaIndex (0, 8, 9), areaIndex (0, 7, 9), areaIndex (0, 7, 8), (mkRat (2697) 5000)⟩, [84, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (105373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [38, 21, 55, 67, 72, 27, 32], ⟨areaIndex (4, 6, 9), true, ((mkRat (115517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 8, false⟩, [39, 76, 83, 73, 81, 85], ⟨areaIndex (0, 8, 9), true, ((mkRat (151011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [40, 28, 87, 73, 2, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (393523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 7, true⟩, [40, 28, 87, 73, 39, 85], ⟨areaIndex (0, 7, 9), false, ((mkRat (5092) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 4, 7, true⟩, [40, 28, 87, 73, 82, 25, 79], ⟨areaIndex (4, 7, 9), true, ((mkRat (6353) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 9, false⟩, [89, 71, 14, 12, 88, 90], ⟨areaIndex (4, 6, 9), false, ((mkRat (55453) 500000))⟩⟩]⟩, .interval 86 91⟩

def mmmm_node_rmmpmmStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmpmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmpmmStage0SignData1 : List SignStep := (mmmm_node_rmmpmmStage0.signs.drop 0).take 8
def mmmm_node_rmmpmmStage0Facts1 : List SFact := mmmm_node_rmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmStage0Facts0
theorem mmmm_node_rmmpmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts0 mmmm_node_rmmpmmStage0SignData1 = some mmmm_node_rmmpmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmpmmStage0SignData2 : List SignStep := (mmmm_node_rmmpmmStage0.signs.drop 8).take 8
def mmmm_node_rmmpmmStage0Facts2 : List SFact := mmmm_node_rmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmStage0Facts1
theorem mmmm_node_rmmpmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts1 mmmm_node_rmmpmmStage0SignData2 = some mmmm_node_rmmpmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmpmmStage0SignData3 : List SignStep := (mmmm_node_rmmpmmStage0.signs.drop 16).take 8
def mmmm_node_rmmpmmStage0Facts3 : List SFact := mmmm_node_rmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmStage0Facts2
theorem mmmm_node_rmmpmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts2 mmmm_node_rmmpmmStage0SignData3 = some mmmm_node_rmmpmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmpmmStage0SignData4 : List SignStep := (mmmm_node_rmmpmmStage0.signs.drop 24).take 6
def mmmm_node_rmmpmmStage0Facts4 : List SFact := mmmm_node_rmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmStage0Facts3
theorem mmmm_node_rmmpmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts3 mmmm_node_rmmpmmStage0SignData4 = some mmmm_node_rmmpmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts0 mmmm_node_rmmpmmStage0.signs = some mmmm_node_rmmpmmStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts0 (mmmm_node_rmmpmmStage0SignData1 ++ (mmmm_node_rmmpmmStage0SignData2 ++ (mmmm_node_rmmpmmStage0SignData3 ++ (mmmm_node_rmmpmmStage0SignData4)))) = some mmmm_node_rmmpmmStage0Facts4
  simp only [replaySigns_append, mmmm_node_rmmpmmStage0Signs1_checked, mmmm_node_rmmpmmStage0Signs2_checked, mmmm_node_rmmpmmStage0Signs3_checked, mmmm_node_rmmpmmStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rmmpmmStage0Seeds0_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds1_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds2_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds3_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds4_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds5_checked :
    (listSlice mmmm_node_rmmpmmStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Seeds_checked : mmmm_node_rmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmmStage0Seeds0_checked, mmmm_node_rmmpmmStage0Seeds1_checked, mmmm_node_rmmpmmStage0Seeds2_checked, mmmm_node_rmmpmmStage0Seeds3_checked, mmmm_node_rmmpmmStage0Seeds4_checked, mmmm_node_rmmpmmStage0Seeds5_checked]

def mmmm_node_rmmpmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨27, true, ((mkRat (14277588353) 40000000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (48003155567) 250000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (7655076881) 50000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (573) 625))⟩,
    ⟨17, false, ((mkRat (573) 625))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (7864269583) 10000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨79, false, ((mkRat (986153559) 2000000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (565280619589) 1000000000000))⟩,
    ⟨379, false, ((mkRat (5572720417) 10000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨49, false, ((mkRat (472223) 1000000))⟩,
    ⟨39, true, ((mkRat (426393) 1000000))⟩,
    ⟨36, true, ((mkRat (202287) 1000000))⟩,
    ⟨139, true, ((mkRat (132839) 1000000))⟩,
    ⟨134, true, ((mkRat (205049) 1000000))⟩,
    ⟨348, true, ((mkRat (32341) 100000))⟩,
    ⟨49, true, ((mkRat (27017) 100000))⟩,
    ⟨16, true, ((mkRat (34349) 200000))⟩,
    ⟨236, true, ((mkRat (130051) 1000000))⟩,
    ⟨346, true, ((mkRat (156741) 1000000))⟩,
    ⟨139, true, ((mkRat (199523) 1000000))⟩,
    ⟨369, true, ((mkRat (24681) 200000))⟩,
    ⟨389, true, ((mkRat (43607) 250000))⟩,
    ⟨679, true, ((mkRat (5947) 50000))⟩,
    ⟨478, true, ((mkRat (77537) 500000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (213679) 500000))⟩,
    ⟨39, true, ((mkRat (142237) 250000))⟩,
    ⟨79, true, ((mkRat (15247) 50000))⟩,
    ⟨123, true, ((mkRat (316051) 1000000))⟩,
    ⟨348, true, ((mkRat (90107) 250000))⟩,
    ⟨469, true, ((mkRat (27743) 250000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨146, true, ((mkRat (17) 160))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨79, false, ((mkRat (460487) 1000000))⟩,
    ⟨479, true, ((mkRat (72327) 500000))⟩,
    ⟨49, false, ((mkRat (461777) 1000000))⟩,
    ⟨27, true, ((mkRat (92577) 250000))⟩,
    ⟨36, true, ((mkRat (262497) 1000000))⟩,
    ⟨134, true, ((mkRat (209687) 1000000))⟩,
    ⟨16, true, ((mkRat (192921) 1000000))⟩,
    ⟨236, true, ((mkRat (35939) 250000))⟩,
    ⟨346, true, ((mkRat (180097) 1000000))⟩,
    ⟨369, true, ((mkRat (79367) 500000))⟩,
    ⟨389, true, ((mkRat (204661) 1000000))⟩,
    ⟨679, true, ((mkRat (129441) 1000000))⟩,
    ⟨689, true, ((mkRat (1459) 15625))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨39, true, ((mkRat (289697) 500000))⟩,
    ⟨79, true, ((mkRat (315441) 1000000))⟩,
    ⟨89, true, ((mkRat (17461) 62500))⟩,
    ⟨123, true, ((mkRat (82439) 250000))⟩,
    ⟨348, true, ((mkRat (390661) 1000000))⟩,
    ⟨469, true, ((mkRat (55973) 500000))⟩,
    ⟨146, true, ((mkRat (106983) 1000000))⟩,
    ⟨36, true, ((mkRat (132303) 500000))⟩,
    ⟨479, true, ((mkRat (145203) 1000000))⟩,
    ⟨47, true, ((mkRat (148083) 200000))⟩,
    ⟨49, false, ((mkRat (450727) 1000000))⟩,
    ⟨27, true, ((mkRat (371211) 1000000))⟩,
    ⟨134, true, ((mkRat (53707) 250000))⟩,
    ⟨236, true, ((mkRat (72619) 500000))⟩,
    ⟨346, true, ((mkRat (182177) 1000000))⟩,
    ⟨369, true, ((mkRat (16231) 100000))⟩,
    ⟨389, true, ((mkRat (109639) 500000))⟩,
    ⟨679, true, ((mkRat (26403) 200000))⟩,
    ⟨689, true, ((mkRat (96873) 1000000))⟩,
    ⟨39, true, ((mkRat (147611) 250000))⟩,
    ⟨79, true, ((mkRat (63603) 200000))⟩,
    ⟨89, true, ((mkRat (282873) 1000000))⟩,
    ⟨123, true, ((mkRat (165619) 500000))⟩,
    ⟨348, true, ((mkRat (202639) 500000))⟩,
    ⟨146, true, ((mkRat (107599) 1000000))⟩,
    ⟨49, false, ((mkRat (448153) 1000000))⟩,
    ⟨36, true, ((mkRat (133419) 500000))⟩,
    ⟨47, true, ((mkRat (742989) 1000000))⟩,
    ⟨27, true, ((mkRat (371453) 1000000))⟩,
    ⟨134, true, ((mkRat (108031) 500000))⟩,
    ⟨236, true, ((mkRat (145413) 1000000))⟩,
    ⟨346, true, ((mkRat (36611) 200000))⟩,
    ⟨369, true, ((mkRat (163131) 1000000))⟩,
    ⟨389, true, ((mkRat (112741) 500000))⟩,
    ⟨679, true, ((mkRat (132771) 1000000))⟩,
    ⟨689, true, ((mkRat (99141) 1000000))⟩,
    ⟨39, true, ((mkRat (296509) 500000))⟩,
    ⟨79, true, ((mkRat (318771) 1000000))⟩,
    ⟨89, true, ((mkRat (285141) 1000000))⟩,
    ⟨123, true, ((mkRat (331413) 1000000))⟩,
    ⟨348, true, ((mkRat (205741) 500000))⟩,
    ⟨146, true, ((mkRat (107747) 1000000))⟩,
    ⟨49, false, ((mkRat (447397) 1000000))⟩,
    ⟨36, true, ((mkRat (133679) 500000))⟩,
    ⟨48, false, ((mkRat (835791) 1000000))⟩,
    ⟨47, true, ((mkRat (148749) 200000))⟩,
    ⟨27, true, ((mkRat (92881) 250000))⟩,
    ⟨46, true, ((mkRat (210007) 1000000))⟩,
    ⟨134, true, ((mkRat (216427) 1000000))⟩,
    ⟨236, true, ((mkRat (145437) 1000000))⟩,
    ⟨346, true, ((mkRat (91643) 500000))⟩,
    ⟨369, true, ((mkRat (40841) 250000))⟩,
    ⟨389, true, ((mkRat (56997) 250000))⟩,
    ⟨679, true, ((mkRat (26597) 200000))⟩,
    ⟨689, true, ((mkRat (10021) 100000))⟩,
    ⟨38, true, ((mkRat (261931) 500000))⟩,
    ⟨39, true, ((mkRat (296887) 500000))⟩,
    ⟨79, true, ((mkRat (63797) 200000))⟩,
    ⟨123, true, ((mkRat (331437) 1000000))⟩,
    ⟨348, true, ((mkRat (103497) 250000))⟩,
    ⟨468, true, ((mkRat (76289) 250000))⟩,
    ⟨146, true, ((mkRat (10779) 100000))⟩,
    ⟨49, false, ((mkRat (447183) 1000000))⟩,
    ⟨368, true, ((mkRat (59333) 250000))⟩,
    ⟨36, true, ((mkRat (267511) 1000000))⟩,
    ⟨47, true, ((mkRat (743959) 1000000))⟩,
    ⟨367, true, ((mkRat (105833) 250000))⟩,
    ⟨27, true, ((mkRat (46443) 125000))⟩,
    ⟨368, true, ((mkRat (47633) 200000))⟩,
    ⟨134, true, ((mkRat (21653) 100000))⟩,
    ⟨236, true, ((mkRat (72721) 500000))⟩,
    ⟨346, true, ((mkRat (183353) 1000000))⟩,
    ⟨369, true, ((mkRat (16343) 100000))⟩,
    ⟨389, true, ((mkRat (114481) 500000))⟩,
    ⟨679, true, ((mkRat (66523) 500000))⟩,
    ⟨39, true, ((mkRat (148497) 250000))⟩,
    ⟨79, true, ((mkRat (159523) 500000))⟩,
    ⟨123, true, ((mkRat (165721) 500000))⟩,
    ⟨348, true, ((mkRat (207481) 500000))⟩,
    ⟨367, true, ((mkRat (84833) 200000))⟩,
    ⟨146, true, ((mkRat (107803) 1000000))⟩,
    ⟨49, false, ((mkRat (223561) 500000))⟩,
    ⟨36, true, ((mkRat (133777) 500000))⟩,
    ⟨368, true, ((mkRat (29889) 125000))⟩,
    ⟨47, true, ((mkRat (37201) 50000))⟩,
    ⟨367, true, ((mkRat (53139) 125000))⟩,
    ⟨27, true, ((mkRat (7431) 20000))⟩,
    ⟨368, true, ((mkRat (119799) 500000))⟩,
    ⟨134, true, ((mkRat (2707) 12500))⟩,
    ⟨236, true, ((mkRat (145443) 1000000))⟩,
    ⟨346, true, ((mkRat (183373) 1000000))⟩,
    ⟨369, true, ((mkRat (3269) 20000))⟩,
    ⟨389, true, ((mkRat (22933) 100000))⟩,
    ⟨679, true, ((mkRat (16633) 125000))⟩,
    ⟨39, true, ((mkRat (594049) 1000000))⟩,
    ⟨79, true, ((mkRat (39883) 125000))⟩,
    ⟨123, true, ((mkRat (331443) 1000000))⟩,
    ⟨348, true, ((mkRat (41533) 100000))⟩,
    ⟨367, true, ((mkRat (212799) 500000))⟩,
    ⟨146, true, ((mkRat (53903) 500000))⟩,
    ⟨49, false, ((mkRat (6986) 15625))⟩,
    ⟨36, true, ((mkRat (133783) 500000))⟩,
    ⟨368, true, ((mkRat (60011) 250000))⟩,
    ⟨47, true, ((mkRat (372019) 500000))⟩,
    ⟨367, true, ((mkRat (106511) 250000))⟩,
    ⟨27, true, ((mkRat (11611) 31250))⟩,
    ⟨368, true, ((mkRat (120137) 500000))⟩,
    ⟨134, true, ((mkRat (216569) 1000000))⟩,
    ⟨346, true, ((mkRat (91689) 500000))⟩,
    ⟨369, true, ((mkRat (32691) 200000))⟩,
    ⟨389, true, ((mkRat (229467) 1000000))⟩,
    ⟨679, true, ((mkRat (133069) 1000000))⟩,
    ⟨39, true, ((mkRat (594067) 1000000))⟩,
    ⟨79, true, ((mkRat (319069) 1000000))⟩,
    ⟨348, true, ((mkRat (415467) 1000000))⟩,
    ⟨367, true, ((mkRat (213137) 500000))⟩,
    ⟨146, true, ((mkRat (107807) 1000000))⟩,
    ⟨49, false, ((mkRat (447099) 1000000))⟩,
    ⟨36, true, ((mkRat (26757) 100000))⟩,
    ⟨368, true, ((mkRat (48093) 200000))⟩,
    ⟨47, true, ((mkRat (744043) 1000000))⟩,
    ⟨367, true, ((mkRat (85293) 200000))⟩,
    ⟨234, true, ((mkRat (139201) 500000))⟩,
    ⟨368, true, ((mkRat (240563) 1000000))⟩,
    ⟨134, true, ((mkRat (216571) 1000000))⟩,
    ⟨346, true, ((mkRat (183379) 1000000))⟩,
    ⟨139, true, ((mkRat (221213) 1000000))⟩,
    ⟨369, true, ((mkRat (2554) 15625))⟩,
    ⟨389, true, ((mkRat (114759) 500000))⟩,
    ⟨679, true, ((mkRat (13307) 100000))⟩,
    ⟨39, true, ((mkRat (74259) 125000))⟩,
    ⟨79, true, ((mkRat (31907) 100000))⟩,
    ⟨348, true, ((mkRat (207759) 500000))⟩,
    ⟨367, true, ((mkRat (426563) 1000000))⟩,
    ⟨379, true, ((mkRat (207759) 500000))⟩,
    ⟨146, true, ((mkRat (3369) 31250))⟩,
    ⟨49, false, ((mkRat (223549) 500000))⟩,
    ⟨36, true, ((mkRat (267571) 1000000))⟩,
    ⟨368, true, ((mkRat (240641) 1000000))⟩,
    ⟨29, true, ((mkRat (287449) 1000000))⟩,
    ⟨47, true, ((mkRat (186011) 250000))⟩,
    ⟨137, true, ((mkRat (729731) 1000000))⟩,
    ⟨367, true, ((mkRat (426641) 1000000))⟩,
    ⟨26, true, ((mkRat (133091) 1000000))⟩,
    ⟨368, true, ((mkRat (240681) 1000000))⟩,
    ⟨134, true, ((mkRat (54143) 250000))⟩,
    ⟨16, true, ((mkRat (203351) 1000000))⟩,
    ⟨346, true, ((mkRat (9169) 50000))⟩,
    ⟨389, true, ((mkRat (7173) 31250))⟩,
    ⟨679, true, ((mkRat (133071) 1000000))⟩,
    ⟨13, true, ((mkRat (281961) 500000))⟩,
    ⟨348, true, ((mkRat (25971) 62500))⟩,
    ⟨367, true, ((mkRat (426681) 1000000))⟩,
    ⟨379, true, ((mkRat (25971) 62500))⟩,
    ⟨467, true, ((mkRat (19511) 50000))⟩]
theorem mmmm_node_rmmpmmStage0Records_eq : mmmm_node_rmmpmmStage0Records = mmmm_node_rmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpmmStage0Area0_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area1_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area2_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area3_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area4_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area5_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area6_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area7_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area8_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area9_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area10_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area11_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area12_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area13_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area14_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area15_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area16_checked :
    mmmm_node_rmmpmmStage0.area.checkSlice .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records (192,5) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Area_checked :
    mmmm_node_rmmpmmStage0.area.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 5)] mmmm_node_rmmpmmStage0Records_eq (by decide +kernel) mmmm_node_rmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmmStage0Area0_checked, mmmm_node_rmmpmmStage0Area1_checked, mmmm_node_rmmpmmStage0Area2_checked, mmmm_node_rmmpmmStage0Area3_checked, mmmm_node_rmmpmmStage0Area4_checked, mmmm_node_rmmpmmStage0Area5_checked, mmmm_node_rmmpmmStage0Area6_checked, mmmm_node_rmmpmmStage0Area7_checked, mmmm_node_rmmpmmStage0Area8_checked, mmmm_node_rmmpmmStage0Area9_checked, mmmm_node_rmmpmmStage0Area10_checked, mmmm_node_rmmpmmStage0Area11_checked, mmmm_node_rmmpmmStage0Area12_checked, mmmm_node_rmmpmmStage0Area13_checked, mmmm_node_rmmpmmStage0Area14_checked, mmmm_node_rmmpmmStage0Area15_checked, mmmm_node_rmmpmmStage0Area16_checked]

theorem mmmm_node_rmmpmmStage0Factors0_checked :
    (listSlice mmmm_node_rmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Factors1_checked :
    (listSlice mmmm_node_rmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Factors2_checked :
    (listSlice mmmm_node_rmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Factors_checked : mmmm_node_rmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmmStage0Factors0_checked, mmmm_node_rmmpmmStage0Factors1_checked, mmmm_node_rmmpmmStage0Factors2_checked]

def mmmm_node_rmmpmmStage0CutData1 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmpmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (156687) 1000000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmpmmStage0Cut1_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0CutData1 = some mmmm_node_rmmpmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData2 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmpmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44361) 200000), (mkRat (525153) 1000000)), ((mkRat (156687) 1000000), (mkRat (565731) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (740041) 1000000), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (205959) 250000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmpmmStage0Cut2_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox1 mmmm_node_rmmpmmStage0CutData2 = some mmmm_node_rmmpmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData3 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmpmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (44361) 200000), (mkRat (525153) 1000000)), ((mkRat (156687) 1000000), (mkRat (565731) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (740041) 1000000), (mkRat (112063) 125000)), ((mkRat (667373) 1000000), (mkRat (205959) 250000)), ((mkRat (379977) 1000000), (mkRat (134389) 250000)), ((mkRat (41711) 62500), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut3_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox2 mmmm_node_rmmpmmStage0CutData3 = some mmmm_node_rmmpmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData4 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmpmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (245923) 1000000), (mkRat (525153) 1000000)), ((mkRat (73129) 250000), (mkRat (560531) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (761693) 1000000), (mkRat (112063) 125000)), ((mkRat (667373) 1000000), (mkRat (205959) 250000)), ((mkRat (379977) 1000000), (mkRat (134389) 250000)), ((mkRat (41711) 62500), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut4_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox3 mmmm_node_rmmpmmStage0CutData4 = some mmmm_node_rmmpmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData5 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmpmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (57133) 62500)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (6843) 62500), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (245923) 1000000), (mkRat (525153) 1000000)), ((mkRat (73129) 250000), (mkRat (560531) 1000000)), ((mkRat (880759) 1000000), 1), ((mkRat (220457) 250000), 1), ((mkRat (761693) 1000000), (mkRat (112063) 125000)), ((mkRat (667373) 1000000), (mkRat (205959) 250000)), ((mkRat (379977) 1000000), (mkRat (134389) 250000)), ((mkRat (41711) 62500), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut5_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox4 mmmm_node_rmmpmmStage0CutData5 = some mmmm_node_rmmpmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData6 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmpmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (57133) 62500)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (6843) 62500), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (245923) 1000000), (mkRat (520859) 1000000)), ((mkRat (73129) 250000), (mkRat (560531) 1000000)), ((mkRat (880759) 1000000), 1), ((mkRat (220457) 250000), 1), ((mkRat (761693) 1000000), (mkRat (447783) 500000)), ((mkRat (168857) 250000), (mkRat (205959) 250000)), ((mkRat (38617) 100000), (mkRat (4267) 8000)), ((mkRat (41711) 62500), (mkRat (821313) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut6_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox5 mmmm_node_rmmpmmStage0CutData6 = some mmmm_node_rmmpmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData7 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmpmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (57133) 62500)), ((mkRat (408503) 1000000), (mkRat (849403) 1000000)), ((mkRat (6843) 62500), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (129713) 500000), (mkRat (520859) 1000000)), ((mkRat (309861) 1000000), (mkRat (560531) 1000000)), ((mkRat (880759) 1000000), 1), ((mkRat (220457) 250000), 1), ((mkRat (761693) 1000000), (mkRat (447783) 500000)), ((mkRat (168857) 250000), (mkRat (821683) 1000000)), ((mkRat (38617) 100000), (mkRat (4267) 8000)), ((mkRat (168857) 250000), (mkRat (51233) 62500))]
theorem mmmm_node_rmmpmmStage0Cut7_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox6 mmmm_node_rmmpmmStage0CutData7 = some mmmm_node_rmmpmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData8 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmpmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (57133) 62500)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (129713) 500000), (mkRat (520859) 1000000)), ((mkRat (309861) 1000000), (mkRat (13961) 25000)), ((mkRat (880759) 1000000), 1), ((mkRat (220457) 250000), 1), ((mkRat (76251) 100000), (mkRat (447783) 500000)), ((mkRat (168857) 250000), (mkRat (821683) 1000000)), ((mkRat (38617) 100000), (mkRat (4267) 8000)), ((mkRat (168857) 250000), (mkRat (51233) 62500))]
theorem mmmm_node_rmmpmmStage0Cut8_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox7 mmmm_node_rmmpmmStage0CutData8 = some mmmm_node_rmmpmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData9 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmpmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (457027) 500000)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (129713) 500000), (mkRat (520859) 1000000)), ((mkRat (309861) 1000000), (mkRat (13961) 25000)), ((mkRat (440531) 500000), 1), ((mkRat (882089) 1000000), 1), ((mkRat (76251) 100000), (mkRat (447783) 500000)), ((mkRat (675619) 1000000), (mkRat (821683) 1000000)), ((mkRat (388011) 1000000), (mkRat (4267) 8000)), ((mkRat (168857) 250000), (mkRat (51233) 62500))]
theorem mmmm_node_rmmpmmStage0Cut9_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox8 mmmm_node_rmmpmmStage0CutData9 = some mmmm_node_rmmpmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData10 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmpmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (457027) 500000)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10647) 40000), (mkRat (520859) 1000000)), ((mkRat (80459) 250000), (mkRat (13961) 25000)), ((mkRat (440531) 500000), 1), ((mkRat (882089) 1000000), 1), ((mkRat (76251) 100000), (mkRat (447783) 500000)), ((mkRat (675619) 1000000), (mkRat (820921) 1000000)), ((mkRat (388011) 1000000), (mkRat (4267) 8000)), ((mkRat (675619) 1000000), (mkRat (818541) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut10_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox9 mmmm_node_rmmpmmStage0CutData10 = some mmmm_node_rmmpmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmpmmStage0CutData11 : List Cut := (mmmm_node_rmmpmmStage0.coordinate.updates.drop 50).take 2
def mmmm_node_rmmpmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (457027) 500000)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10647) 40000), (mkRat (520859) 1000000)), ((mkRat (80459) 250000), (mkRat (13951) 25000)), ((mkRat (440531) 500000), 1), ((mkRat (882089) 1000000), 1), ((mkRat (381367) 500000), (mkRat (447783) 500000)), ((mkRat (675619) 1000000), (mkRat (820921) 1000000)), ((mkRat (388011) 1000000), (mkRat (4267) 8000)), ((mkRat (675619) 1000000), (mkRat (818541) 1000000))]
theorem mmmm_node_rmmpmmStage0Cut11_checked : fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0CutBox10 mmmm_node_rmmpmmStage0CutData11 = some mmmm_node_rmmpmmStage0CutBox11 := by
  decide +kernel

theorem mmmm_node_rmmpmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0.coordinate.updates = some mmmm_node_rmmpmmStage0.coordinate.final := by
  let chunks := (mmmm_node_rmmpmmStage0CutData1 ++ (mmmm_node_rmmpmmStage0CutData2 ++ (mmmm_node_rmmpmmStage0CutData3 ++ (mmmm_node_rmmpmmStage0CutData4 ++ (mmmm_node_rmmpmmStage0CutData5 ++ (mmmm_node_rmmpmmStage0CutData6 ++ (mmmm_node_rmmpmmStage0CutData7 ++ (mmmm_node_rmmpmmStage0CutData8 ++ (mmmm_node_rmmpmmStage0CutData9 ++ (mmmm_node_rmmpmmStage0CutData10 ++ (mmmm_node_rmmpmmStage0CutData11)))))))))))
  have hUpdates : chunks = mmmm_node_rmmpmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmpmmStage0CutBox11 = mmmm_node_rmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0Input updates = some mmmm_node_rmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmpmmStage0Cut10_checked (mmmm_node_rmmpmmStage0Cut11_checked))))))))))))

theorem mmmm_node_rmmpmmStage0Coordinate_checked :
    mmmm_node_rmmpmmStage0.coordinate.check .mmmm mmmm_node_rmmpmmStage0Input mmmm_node_rmmpmmStage0Facts4 mmmm_node_rmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmpmmStage0Factors_checked mmmm_node_rmmpmmStage0Cuts_checked

theorem mmmm_node_rmmpmmStage0_checked : mmmm_node_rmmpmmStage0.check .mmmm mmmm_node_rmmpmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmpmmStage0Signs_checked mmmm_node_rmmpmmStage0Area_checked (mmmm_node_rmmpmmStage0Records_eq ▸ mmmm_node_rmmpmmStage0Coordinate_checked)

def mmmm_node_rmmpmmEndInput : Box := [((mkRat (347) 500), (mkRat (457027) 500000)), ((mkRat (408503) 1000000), (mkRat (53051) 62500)), ((mkRat (6843) 62500), (mkRat (227399) 1000000)), ((mkRat (12717) 125000), (mkRat (110337) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (10647) 40000), (mkRat (520859) 1000000)), ((mkRat (80459) 250000), (mkRat (13951) 25000)), ((mkRat (440531) 500000), 1), ((mkRat (882089) 1000000), 1), ((mkRat (381367) 500000), (mkRat (447783) 500000)), ((mkRat (675619) 1000000), (mkRat (820921) 1000000)), ((mkRat (388011) 1000000), (mkRat (4267) 8000)), ((mkRat (675619) 1000000), (mkRat (818541) 1000000))]

def mmmm_node_rmmpmmEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmpmmEndSignData1 : List SignStep := (mmmm_node_rmmpmmEnd.signs.drop 0).take 8
def mmmm_node_rmmpmmEndFacts1 : List SFact := mmmm_node_rmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmEndFacts0
theorem mmmm_node_rmmpmmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts0 mmmm_node_rmmpmmEndSignData1 = some mmmm_node_rmmpmmEndFacts1 := by
  decide +kernel

def mmmm_node_rmmpmmEndSignData2 : List SignStep := (mmmm_node_rmmpmmEnd.signs.drop 8).take 8
def mmmm_node_rmmpmmEndFacts2 : List SFact := mmmm_node_rmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmEndFacts1
theorem mmmm_node_rmmpmmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts1 mmmm_node_rmmpmmEndSignData2 = some mmmm_node_rmmpmmEndFacts2 := by
  decide +kernel

def mmmm_node_rmmpmmEndSignData3 : List SignStep := (mmmm_node_rmmpmmEnd.signs.drop 16).take 8
def mmmm_node_rmmpmmEndFacts3 : List SFact := mmmm_node_rmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmEndFacts2
theorem mmmm_node_rmmpmmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts2 mmmm_node_rmmpmmEndSignData3 = some mmmm_node_rmmpmmEndFacts3 := by
  decide +kernel

def mmmm_node_rmmpmmEndSignData4 : List SignStep := (mmmm_node_rmmpmmEnd.signs.drop 24).take 7
def mmmm_node_rmmpmmEndFacts4 : List SFact := mmmm_node_rmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpmmEndFacts3
theorem mmmm_node_rmmpmmEndSigns4_checked :
    replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts3 mmmm_node_rmmpmmEndSignData4 = some mmmm_node_rmmpmmEndFacts4 := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts0 mmmm_node_rmmpmmEnd.signs = some mmmm_node_rmmpmmEndFacts4 := by
  change replaySigns .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts0 (mmmm_node_rmmpmmEndSignData1 ++ (mmmm_node_rmmpmmEndSignData2 ++ (mmmm_node_rmmpmmEndSignData3 ++ (mmmm_node_rmmpmmEndSignData4)))) = some mmmm_node_rmmpmmEndFacts4
  simp only [replaySigns_append, mmmm_node_rmmpmmEndSigns1_checked, mmmm_node_rmmpmmEndSigns2_checked, mmmm_node_rmmpmmEndSigns3_checked, mmmm_node_rmmpmmEndSigns4_checked, Option.bind_some]

theorem mmmm_node_rmmpmmEndSeeds0_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds1_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds2_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds3_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds4_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds5_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds6_checked :
    (listSlice mmmm_node_rmmpmmEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndSeeds_checked : mmmm_node_rmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmmEndSeeds0_checked, mmmm_node_rmmpmmEndSeeds1_checked, mmmm_node_rmmpmmEndSeeds2_checked, mmmm_node_rmmpmmEndSeeds3_checked, mmmm_node_rmmpmmEndSeeds4_checked, mmmm_node_rmmpmmEndSeeds5_checked, mmmm_node_rmmpmmEndSeeds6_checked]

def mmmm_node_rmmpmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (141750541) 500000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨26, true, ((mkRat (32867742877) 250000000000))⟩,
    ⟨28, true, ((mkRat (275992388357) 1000000000000))⟩,
    ⟨34, true, ((mkRat (474909476537) 500000000000))⟩,
    ⟨38, true, ((mkRat (235984093583) 500000000000))⟩,
    ⟨39, true, ((mkRat (4434640467) 8000000000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (618616581) 6250000000))⟩,
    ⟨247, true, ((mkRat (293161574319) 500000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (457027) 500000))⟩,
    ⟨17, false, ((mkRat (457027) 500000))⟩,
    ⟨18, false, ((mkRat (204648921141) 250000000000))⟩,
    ⟨37, false, ((mkRat (28235446367) 31250000000))⟩,
    ⟨39, false, ((mkRat (48503653227) 62500000000))⟩,
    ⟨47, false, ((mkRat (113782474187) 125000000000))⟩,
    ⟨48, false, ((mkRat (103353903177) 125000000000))⟩,
    ⟨79, false, ((mkRat (476280765021) 1000000000000))⟩,
    ⟨127, false, ((mkRat (30843948123) 31250000000))⟩,
    ⟨137, false, ((mkRat (55657) 62500))⟩,
    ⟨138, false, ((mkRat (10162344903) 15625000000))⟩,
    ⟨289, false, ((mkRat (83310258631) 200000000000))⟩,
    ⟨347, false, ((mkRat (6249334931) 7812500000))⟩,
    ⟨348, false, ((mkRat (68256865263) 125000000000))⟩,
    ⟨19, false, ((mkRat (111649) 250000))⟩,
    ⟨37, true, ((mkRat (41123) 62500))⟩,
    ⟨49, false, ((mkRat (28427) 62500))⟩,
    ⟨36, true, ((mkRat (59179) 250000))⟩,
    ⟨134, true, ((mkRat (81943) 500000))⟩,
    ⟨234, true, ((mkRat (235647) 1000000))⟩,
    ⟨134, true, ((mkRat (106613) 500000))⟩,
    ⟨49, true, ((mkRat (139981) 500000))⟩,
    ⟨489, false, ((mkRat (193533) 1000000))⟩,
    ⟨479, true, ((mkRat (27387) 250000))⟩,
    ⟨249, true, ((mkRat (100439) 1000000))⟩,
    ⟨178, true, ((mkRat (28573) 200000))⟩,
    ⟨478, true, ((mkRat (28573) 200000))⟩,
    ⟨289, true, ((mkRat (267889) 1000000))⟩,
    ⟨129, true, ((mkRat (35399) 200000))⟩,
    ⟨16, true, ((mkRat (55953) 250000))⟩,
    ⟨346, true, ((mkRat (159249) 1000000))⟩,
    ⟨139, true, ((mkRat (203483) 1000000))⟩,
    ⟨68, true, ((mkRat (100867) 1000000))⟩,
    ⟨679, true, ((mkRat (1197) 10000))⟩,
    ⟨49, true, ((mkRat (62863) 200000))⟩,
    ⟨19, true, ((mkRat (97227) 250000))⟩,
    ⟨348, true, ((mkRat (475519) 1000000))⟩,
    ⟨89, true, ((mkRat (57419) 200000))⟩,
    ⟨179, true, ((mkRat (178843) 1000000))⟩,
    ⟨689, true, ((mkRat (25121) 250000))⟩,
    ⟨479, true, ((mkRat (35867) 200000))⟩,
    ⟨478, true, ((mkRat (162633) 1000000))⟩,
    ⟨79, false, ((mkRat (346303) 1000000))⟩,
    ⟨18, true, ((mkRat (769003) 1000000))⟩,
    ⟨47, true, ((mkRat (15453) 20000))⟩,
    ⟨79, true, ((mkRat (3057) 10000))⟩,
    ⟨89, true, ((mkRat (294351) 1000000))⟩,
    ⟨78, true, ((mkRat (105373) 1000000))⟩,
    ⟨469, true, ((mkRat (115517) 1000000))⟩,
    ⟨89, true, ((mkRat (151011) 500000))⟩,
    ⟨49, false, ((mkRat (393523) 1000000))⟩,
    ⟨79, false, ((mkRat (5092) 15625))⟩,
    ⟨479, true, ((mkRat (6353) 31250))⟩,
    ⟨469, false, ((mkRat (55453) 500000))⟩]
theorem mmmm_node_rmmpmmEndRecords_eq : mmmm_node_rmmpmmEndRecords = mmmm_node_rmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpmmEndArea0_checked :
    mmmm_node_rmmpmmEnd.area.checkSlice .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 mmmm_node_rmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndArea1_checked :
    mmmm_node_rmmpmmEnd.area.checkSlice .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 mmmm_node_rmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndArea2_checked :
    mmmm_node_rmmpmmEnd.area.checkSlice .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 mmmm_node_rmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndArea3_checked :
    mmmm_node_rmmpmmEnd.area.checkSlice .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 mmmm_node_rmmpmmEndRecords (36,4) = true := by
  decide +kernel

theorem mmmm_node_rmmpmmEndArea_checked :
    mmmm_node_rmmpmmEnd.area.check .mmmm mmmm_node_rmmpmmEndInput mmmm_node_rmmpmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 4)] mmmm_node_rmmpmmEndRecords_eq (by decide +kernel) mmmm_node_rmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpmmEndArea0_checked, mmmm_node_rmmpmmEndArea1_checked, mmmm_node_rmmpmmEndArea2_checked, mmmm_node_rmmpmmEndArea3_checked]

theorem mmmm_node_rmmpmmEnd_checked : mmmm_node_rmmpmmEnd.check .mmmm mmmm_node_rmmpmmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  apply AreaLeaf.check_of_parts mmmm_node_rmmpmmEndSigns_checked mmmm_node_rmmpmmEndArea_checked
  rw [← mmmm_node_rmmpmmEndRecords_eq]
  decide +kernel

def mmmm_node_rmmpmm : Branch :=
  .refine mmmm_node_rmmpmmStage0 (.area mmmm_node_rmmpmmEnd)

theorem mmmm_node_rmmpmm_checked : mmmm_node_rmmpmm.check .mmmm [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))] (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  change mmmm_node_rmmpmmStage0.check .mmmm mmmm_node_rmmpmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) && (mmmm_node_rmmpmmEnd.check .mmmm mmmm_node_rmmpmmEndInput (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))) = true
  rw [mmmm_node_rmmpmmStage0_checked, mmmm_node_rmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
