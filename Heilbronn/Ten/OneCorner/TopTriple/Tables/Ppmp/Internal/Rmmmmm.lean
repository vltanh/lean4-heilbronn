module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(0, 1, 4), [], 6, ((0, 4, 6), false)⟩ false ((mkRat (10940837993) 50000000000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (14200010743) 125000000000))),
    (.floor (0, 2, 8) true, ((mkRat (67633813941) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (33700586741) 50000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (215371053337) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (37029505677) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [50, 37, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 10, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (7101) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 33, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [34, 66, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 24, 35, 19, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (101963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (75817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 13, 39, 9, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (155221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [67, 14, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 8⟩), [32, 29, 35, 21, 55], ⟨areaIndex (2, 7, 8), true, ((mkRat (101963) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [19, 15, 22, 8, 20, 10, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (30573) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 7), [20, 17, 28, 8, 21, 15, 47], ⟨areaIndex (2, 6, 7), true, ((mkRat (12203) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [70, 2, 13, 22, 10, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (101249) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 30, 67, 3, 66, 27, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (143073) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [9, 42, 67, 16, 66, 38, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (117241) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 13, 36, 10, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (61703) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 9, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (12329) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [70, 9, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (252777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [71, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (39137) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [73, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (77073) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [74, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (35453) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 76, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (329073) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [71, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (315313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 77, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (303241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [45, 22, 65, 2, 9, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (59541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 22, 65, 2, 79, 26, 85], ⟨areaIndex (4, 6, 8), true, ((mkRat (27027) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 75, 15, 2, 7, 83, 72], ⟨areaIndex (2, 6, 7), true, ((mkRat (6243) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 87, 11, 65, 78, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (111501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 88, 15, 11, 66, 67, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (2147) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [53, 73, 22, 20, 45, 4], ⟨areaIndex (0, 3, 6), false, ((mkRat (343193) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 73, 22, 20, 54, 68], ⟨areaIndex (2, 6, 8), false, ((mkRat (609681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [53, 73, 22, 20, 55, 59], ⟨areaIndex (3, 6, 7), false, ((mkRat (6468) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 8, true⟩, [53, 73, 22, 20, 56, 60], ⟨areaIndex (3, 6, 8), false, ((mkRat (86233) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [57, 44, 31, 30, 22, 91, 86], ⟨areaIndex (3, 6, 9), true, ((mkRat (24637) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [62, 41, 37, 71, 22, 25, 75], ⟨areaIndex (1, 6, 9), true, ((mkRat (94651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [95, 43, 37, 96, 69, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (12613) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 66, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (44257) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 69, 23, 84], ⟨areaIndex (1, 3, 9), true, ((mkRat (18271) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 87, 91, 86], ⟨areaIndex (3, 6, 9), true, ((mkRat (144807) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [97, 2, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (280651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 99, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (67507) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [88, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (64227) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [89, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (15543) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 100, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (41521) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 101, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (330807) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 90, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (297501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 66, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (117847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 103, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (183919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 67, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (189117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 67, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [85, 112, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (8907) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 106, 35, 82, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (117031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 106, 35, 82, 60], ⟨areaIndex (1, 3, 7), true, ((mkRat (25133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [85, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (39031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [111, 104, 85, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (188221) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [113, 104, 39, 9, 51], ⟨areaIndex (3, 4, 8), true, ((mkRat (51) 160))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [113, 81, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (68221) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [82, 15, 22, 8, 20, 103, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (26367) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [118, 2, 104, 22, 103, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (27711) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 30, 113, 102, 112, 98, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (73611) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 104, 36, 103, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (1627) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (12809) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [120, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (63567) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 122, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (166611) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [119, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (161221) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [107, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (7619) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [108, 93], ⟨areaIndex (2, 7, 8), true, ((mkRat (60099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [45, 22, 110, 2, 104, 26, 127], ⟨areaIndex (4, 6, 8), true, ((mkRat (27413) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 121, 15, 2, 109, 105, 129], ⟨areaIndex (2, 6, 7), true, ((mkRat (70433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 128, 11, 110, 123, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (113603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 130, 15, 11, 112, 113, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (54731) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 120, 22, 20, 54, 114], ⟨areaIndex (2, 6, 8), false, ((mkRat (303801) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 120, 22, 20, 26, 117, 127], ⟨areaIndex (4, 6, 8), true, ((mkRat (34449) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 112, 103], ⟨areaIndex (0, 3, 9), true, ((mkRat (364001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 116, 115, 126], ⟨areaIndex (1, 3, 9), true, ((mkRat (152541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 128, 133, 107], ⟨areaIndex (3, 6, 9), true, ((mkRat (3791) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 136, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (550001) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [135, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (80949) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [131, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (163433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 137, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (338541) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 138, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (8441) 25000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 132, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (299603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 112, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (120189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 139, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (46287) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 113, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (190417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 113, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (4711) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [127, 148, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (71993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 142, 35, 125, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (5997) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 142, 35, 125, 60], ⟨areaIndex (1, 3, 7), true, ((mkRat (10303) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [127, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (78503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [147, 140, 127, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (24003) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [149, 124, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (34493) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [125, 15, 22, 8, 20, 139, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (134131) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [127, 2, 140, 22, 139, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (899) 8000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 140, 36, 139, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (131067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [154, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (64351) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [155, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (320131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [154, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (80993) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [143, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (62211) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [144, 134], ⟨areaIndex (2, 7, 8), true, ((mkRat (15207) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 156, 15, 2, 145, 141, 162], ⟨areaIndex (2, 6, 7), true, ((mkRat (72357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 161, 11, 146, 157, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (7141) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 135, 15, 11, 148, 149, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (109887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 155, 22, 20, 54, 150], ⟨areaIndex (2, 6, 8), false, ((mkRat (607201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 155, 22, 20, 26, 153, 160], ⟨areaIndex (4, 6, 8), true, ((mkRat (34633) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 148, 139], ⟨areaIndex (0, 3, 9), true, ((mkRat (366453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 152, 151, 142], ⟨areaIndex (1, 3, 9), true, ((mkRat (155257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 161, 165, 143], ⟨areaIndex (3, 6, 9), true, ((mkRat (76799) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 168, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (552453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [167, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (81133) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [163, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (165357) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 169, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (341257) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 170, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (169799) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 164, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (9383) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 148, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (30151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 171, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (46363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 149, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (95337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 149, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (37739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [160, 180, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (72149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 174, 35, 159, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (15107) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 174, 35, 159, 60], ⟨areaIndex (1, 3, 7), true, ((mkRat (103817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [160, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (31439) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [179, 172, 160, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (38573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [181, 158, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (69151) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [159, 15, 22, 8, 20, 171, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (134691) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [160, 2, 172, 22, 171, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (112819) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 172, 36, 171, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (262593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [186, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (64417) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [187, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (320691) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [186, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (162151) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [175, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (125143) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [176, 166], ⟨areaIndex (2, 7, 8), true, ((mkRat (122039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 188, 15, 2, 177, 173, 194], ⟨areaIndex (2, 6, 7), true, ((mkRat (145529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 193, 11, 178, 189, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (57219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 167, 15, 11, 180, 181, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (5501) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 187, 22, 20, 54, 182], ⟨areaIndex (2, 6, 8), false, ((mkRat (303537) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 187, 22, 20, 26, 185, 192], ⟨areaIndex (4, 6, 8), true, ((mkRat (69347) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 180, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (183513) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 184, 183, 174], ⟨areaIndex (1, 3, 9), true, ((mkRat (39071) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 193, 197, 175], ⟨areaIndex (3, 6, 9), true, ((mkRat (154167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 200, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (276513) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [199, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (162347) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [195, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (331529) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 201, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (85571) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 202, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (340167) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 196, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (150219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 180, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (60343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 203, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (185523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 181, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (190729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 181, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (151) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [192, 212, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (72183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 206, 35, 191, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (60573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 206, 35, 191, 60], ⟨areaIndex (1, 3, 7), true, ((mkRat (52033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [192, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (39309) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [211, 204, 192, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (193047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [213, 190, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (69187) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [191, 15, 22, 8, 20, 203, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (16853) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [192, 2, 204, 22, 203, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (112919) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 204, 36, 203, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (262699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [218, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (322157) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [219, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (40103) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [218, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (162187) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [207, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (125353) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [208, 198], ⟨areaIndex (2, 7, 8), true, ((mkRat (2443) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 220, 15, 2, 209, 205, 226], ⟨areaIndex (2, 6, 7), true, ((mkRat (145701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 225, 11, 210, 221, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (114487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 199, 15, 11, 212, 213, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (110049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 219, 22, 20, 54, 214], ⟨areaIndex (2, 6, 8), false, ((mkRat (303517) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 219, 22, 20, 26, 217, 224], ⟨areaIndex (4, 6, 8), true, ((mkRat (138729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 212, 203], ⟨areaIndex (0, 3, 9), true, ((mkRat (183579) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 216, 215, 206], ⟨areaIndex (1, 3, 9), true, ((mkRat (31327) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 225, 229, 207], ⟨areaIndex (3, 6, 9), true, ((mkRat (77163) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 232, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (276579) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [231, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (324729) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [227, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (331701) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 233, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (68527) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 234, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (170163) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 228, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (300487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 212, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (120703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 235, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (185539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 213, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (190741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 213, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (151009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [224, 244, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (7219) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 238, 35, 223, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (60617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 238, 35, 223, 60], ⟨areaIndex (1, 3, 7), true, ((mkRat (52071) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [224, 1, 26, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (31449) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [243, 236, 224, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (193087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [245, 222, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (138389) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [223, 15, 22, 8, 20, 235, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (16857) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [224, 2, 236, 22, 235, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (112941) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 236, 36, 235, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (262723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [250, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (80543) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [251, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (40107) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [250, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (324389) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [239, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (125411) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [240, 230], ⟨areaIndex (2, 7, 8), true, ((mkRat (61091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 252, 15, 2, 241, 237, 258], ⟨areaIndex (2, 6, 7), true, ((mkRat (72869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 257, 11, 242, 253, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (229) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 231, 15, 11, 244, 245, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (22011) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 251, 22, 20, 54, 246], ⟨areaIndex (2, 6, 8), false, ((mkRat (303511) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 251, 22, 20, 26, 249, 256], ⟨areaIndex (4, 6, 8), true, ((mkRat (8671) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 244, 235], ⟨areaIndex (0, 3, 9), true, ((mkRat (367187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 44, 41, 40, 248, 247, 238], ⟨areaIndex (1, 3, 9), true, ((mkRat (156749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 257, 261, 239], ⟨areaIndex (3, 6, 9), true, ((mkRat (154369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 264, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (553187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [263, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (5074) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [259, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (165869) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [37, 265, 31], ⟨areaIndex (1, 3, 8), true, ((mkRat (342749) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 266, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (340369) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 260, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (601) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 244, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (120707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 267, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (92771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 245, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (190743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 245, 4, 58], ⟨areaIndex (0, 3, 7), true, ((mkRat (151011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [256, 276, 35, 9, 50], ⟨areaIndex (3, 4, 7), true, ((mkRat (2256) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [32, 270, 35, 255, 55], ⟨areaIndex (2, 3, 8), true, ((mkRat (121261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [275, 268, 256, 5, 48], ⟨areaIndex (2, 4, 8), true, ((mkRat (38619) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [277, 254, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (17299) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [255, 15, 22, 8, 20, 267, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (134863) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [256, 2, 268, 22, 267, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (56473) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 268, 36, 267, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (32841) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [280, 9, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (12887) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [281, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (320863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [280, 37, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (40549) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [271, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (125427) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [272, 262], ⟨areaIndex (2, 7, 8), true, ((mkRat (12219) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 282, 15, 2, 273, 269, 288], ⟨areaIndex (2, 6, 7), true, ((mkRat (145747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 287, 11, 274, 283, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (114503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [52, 263, 15, 11, 276, 277, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (110057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 7, true⟩, [53, 281, 22, 20, 46, 273, 276], ⟨areaIndex (0, 6, 7), false, ((mkRat (330863) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 2, 8, true⟩, [53, 281, 22, 20, 54, 278], ⟨areaIndex (2, 6, 8), false, ((mkRat (303509) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [53, 281, 22, 20, 26, 279, 286], ⟨areaIndex (4, 6, 8), true, ((mkRat (69369) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 276, 267], ⟨areaIndex (0, 3, 9), true, ((mkRat (183597) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 287, 291, 271], ⟨areaIndex (3, 6, 9), true, ((mkRat (154381) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 295, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (276597) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [294, 11, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (162369) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [289, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (331747) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 296, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (340381) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 290, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (300503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 12, 5, 276, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (30177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 297, 11, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (185543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [32, 9, 277, 4, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (23843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [277, 284, 40, 9, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (138393) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [285, 15, 22, 8, 20, 297, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (8429) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [286, 2, 298, 22, 297, 25, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (112947) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 44, 298, 36, 297, 40, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (26273) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [308, 18, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (44873) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [306, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (10027) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [300, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (15679) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (8, 7, 3, 2, 6) false)) ⟨areaIndex (6, 7, 8), areaIndex (2, 6, 8), areaIndex (2, 7, 8), (mkRat (1023) 1000)⟩, [301, 293], ⟨areaIndex (2, 7, 8), true, ((mkRat (122193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 2, 7, false⟩, [47, 307, 15, 2, 302, 299, 312], ⟨areaIndex (2, 6, 7), true, ((mkRat (145749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [48, 311, 11, 303, 308, 36, 40], ⟨areaIndex (6, 7, 9), true, ((mkRat (22901) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 44, 41, 40, 9, 276, 297], ⟨areaIndex (0, 3, 9), true, ((mkRat (73439) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 44, 41, 40, 311, 291, 300], ⟨areaIndex (3, 6, 9), true, ((mkRat (9649) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [37, 315, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (110639) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [313, 20, 28], ⟨areaIndex (1, 2, 7), true, ((mkRat (331749) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [37, 316, 43], ⟨areaIndex (3, 6, 8), true, ((mkRat (10637) 31250))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [44, 314, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (60101) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [310, 15, 22, 8, 20, 317, 47], ⟨areaIndex (2, 3, 6), true, ((mkRat (26973) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [320, 0, 309, 20, 15, 318, 54], ⟨areaIndex (0, 6, 7), true, ((mkRat (141277) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 294, 304, 15, 5, 319, 48], ⟨areaIndex (2, 6, 8), true, ((mkRat (33583) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [321, 20, 22], ⟨areaIndex (1, 2, 3), true, ((mkRat (64173) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 32 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 324 (1, 2, 3) true, [((mkRat (-64173) 200000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 35 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 39 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 291 (3, 6, 7) false, [((mkRat (-110057) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 294 (4, 6, 8) true, [((mkRat (-69369) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 36 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 305 (3, 4, 9) false, [((mkRat (-1138393) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 322 (0, 6, 7) false, [((mkRat (-141277) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 15 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 22 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 323 (2, 6, 8) false, [((mkRat (-33583) 200000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 319 (3, 6, 8) false, [((mkRat (-10637) 31250), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 11 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (2849) 5000)), ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 39, (mkRat (279) 1000)⟩, ⟨.record 298, (mkRat (162369) 500000)⟩, ⟨.record 276, (mkRat (151011) 1000000)⟩, ⟨.record 61, (mkRat (11500019431) 25000000000)⟩, ⟨.record 9, (mkRat (189421607373) 200000000000)⟩, ⟨.record 51, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 48, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-196812841) 100000000), []), ((mkRat (196812841) 100000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-196812841) 100000000), [3, 9]), ((mkRat (196812841) 100000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (5481) 10000), (mkRat (3049) 10000)), ⟨.record 35, (mkRat (93) 1000)⟩, ⟨.record 320, (mkRat (60101) 200000)⟩, ⟨.record 15, (mkRat (93) 1000)⟩, ⟨.record 276, (mkRat (151011) 1000000)⟩, ⟨.record 94, (mkRat (6468) 15625)⟩, ⟨.record 303, (mkRat (185543) 1000000)⟩, ⟨.record 292, (mkRat (330863) 500000)⟩⟩, false, ⟨.record 92, (mkRat (343193) 500000)⟩⟩, [((mkRat (134073241) 100000000), [2, 6]), ((mkRat (-343193) 500000), [2, 8]), ((mkRat (-134073241) 100000000), [6, 9]), ((mkRat (-134073241) 100000000), [7]), ((mkRat (134073241) 100000000), [7, 8]), ((mkRat (343193) 500000), [9])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (440301) 500000))⟩,
    ⟨4, 9, true, ((mkRat (285333) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨5, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨5, 10, true, ((mkRat (121673) 250000))⟩,
    ⟨6, 0, false, ((mkRat (193127) 200000))⟩,
    ⟨7, 7, true, ((mkRat (105609) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (785139) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (166447) 200000))⟩,
    ⟨10, 12, false, ((mkRat (102151) 125000))⟩,
    ⟨11, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (47617) 125000))⟩,
    ⟨12, 13, true, ((mkRat (438561) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (10667) 62500))⟩,
    ⟨14, 7, true, ((mkRat (19941) 100000))⟩,
    ⟨15, 7, false, ((mkRat (398601) 500000))⟩,
    ⟨16, 6, false, ((mkRat (350027) 500000))⟩,
    ⟨17, 6, false, ((mkRat (600591) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (112203) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (116659) 500000))⟩,
    ⟨19, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (33967) 50000))⟩,
    ⟨21, 8, true, ((mkRat (195407) 250000))⟩,
    ⟨22, 6, false, ((mkRat (511949) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (398597) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (105609) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (880453) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (143393) 500000))⟩,
    ⟨4, 10, false, ((mkRat (816713) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (306361) 500000))⟩,
    ⟨5, 10, true, ((mkRat (487487) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (965501) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (816609) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (217727) 250000))⟩,
    ⟨12, 12, true, ((mkRat (38147) 100000))⟩,
    ⟨12, 13, true, ((mkRat (440251) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (207201) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (197587) 250000))⟩,
    ⟨18, 6, true, ((mkRat (112953) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (225339) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (681003) 1000000))⟩,
    ⟨21, 8, true, ((mkRat (782183) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (105627) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (412711) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (96323) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (880431) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (57417) 200000))⟩,
    ⟨4, 10, false, ((mkRat (816603) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (612651) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (243837) 500000))⟩,
    ⟨6, 0, false, ((mkRat (192857) 200000))⟩,
    ⟨10, 12, false, ((mkRat (816577) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (217721) 250000))⟩,
    ⟨12, 12, true, ((mkRat (381519) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (88061) 200000))⟩,
    ⟨14, 7, true, ((mkRat (208083) 1000000))⟩,
    ⟨15, 7, false, ((mkRat (788721) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (113043) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (2333) 10000))⟩,
    ⟨19, 3, false, ((mkRat (56331) 250000))⟩,
    ⟨20, 11, true, ((mkRat (85137) 125000))⟩,
    ⟨21, 8, true, ((mkRat (782231) 1000000))⟩],
    [((mkRat (412711) 1000000), (mkRat (192857) 200000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (96323) 1000000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]⟩⟩

def ppmp_node_rmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-886452983) 10000000000)),
    .box (0, 3, 9) true ((mkRat (-2497975859) 10000000000)),
    .box (0, 4, 6) false ((mkRat (16168692651) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-11580495849) 62500000000)),
    .box (2, 6, 7) false ((mkRat (-1038249747) 100000000000)),
    .box (2, 7, 9) true ((mkRat (8715989661) 100000000000)),
    .box (3, 6, 8) false ((mkRat (2764343829) 40000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (398597) 1000000))),
    (.floor (0, 2, 8) true, ((mkRat (33935352789) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (2368579777) 2500000000))),
    (.floor (0, 3, 8) true, ((mkRat (4905825201) 10000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (161046506519) 250000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (192857) 200000))),
    (.cap (0, 1, 7) false .box, ((mkRat (192857) 200000))),
    (.cap (0, 1, 8) false .box, ((mkRat (157487604771) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989825690479) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (530026286163) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (474244229201) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (194469422309) 200000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93874723749) 125000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (134583314391) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (31689) 62500))),
    (.cap (2, 3, 4) true .box, ((mkRat (3359617621) 5000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (65585608167) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (28636620453) 62500000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (16104974611) 25000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (2567492081) 5000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [36, 23, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (762489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 11, 6, 7, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (44519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 19, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (36001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [20, 48, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (27051) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [20, 0, 17, 5, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (243) 1600))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [49, 9, 25, 5, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (15533) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [49, 10, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (64713) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [14, 11, 16, 4, 15, 6, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (61477) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [5, 28, 49, 12, 48, 24, 37], ⟨areaIndex (3, 6, 9), true, ((mkRat (58663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [51, 5, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (309603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [51, 5, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (253547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [52, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (4912) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [53, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (154477) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [52, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (157713) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [23, 54, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (151663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [31, 16, 47, 1, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (119421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [31, 16, 47, 1, 55, 17, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (135341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 62, 11, 7, 48, 49, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (3357) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 3, true⟩, [39, 53, 16, 15, 31, 2], ⟨areaIndex (0, 3, 6), false, ((mkRat (21403) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 3, 7, true⟩, [39, 53, 16, 15, 40, 42], ⟨areaIndex (3, 6, 7), false, ((mkRat (2061) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 48, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (44409) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 61, 63, 60], ⟨areaIndex (3, 6, 9), true, ((mkRat (36269) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 66, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (67659) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (321341) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 67, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (82769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 11, 68, 7, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (92177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 49, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (189971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 49, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (149853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [59, 73, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (14273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [72, 69, 59, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (188693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [74, 57, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (68381) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [58, 11, 16, 4, 15, 68, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (66239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [76, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (40213) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [77, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (159239) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [76, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (161381) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [70, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (3831) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [31, 16, 71, 1, 69, 17, 80], ⟨areaIndex (4, 6, 8), true, ((mkRat (137181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 82, 11, 7, 73, 74, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (109543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 77, 16, 15, 17, 75, 80], ⟨areaIndex (4, 6, 8), true, ((mkRat (137979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 73, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (365193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 81, 83, 70], ⟨areaIndex (3, 6, 9), true, ((mkRat (38007) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 85, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (551193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [84, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (323979) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 86, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (84507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 74, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (191283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 74, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (150887) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [80, 91, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (144241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [90, 88, 80, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (192583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [92, 78, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (138339) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [79, 11, 16, 4, 15, 87, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (5391) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [94, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (323281) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [95, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (12831) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [94, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (324339) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [89, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (62583) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 84, 11, 7, 91, 92, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (5499) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 95, 16, 15, 17, 93, 98], ⟨areaIndex (4, 6, 8), true, ((mkRat (69367) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 91, 87], ⟨areaIndex (0, 3, 9), true, ((mkRat (367649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 99, 100, 89], ⟨areaIndex (3, 6, 9), true, ((mkRat (9627) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 102, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (553649) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [101, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (162367) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 103, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (5313) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 92, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (47887) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 92, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (18887) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [98, 108, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (36141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [107, 105, 98, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (3869) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [109, 96, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (3467) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [97, 11, 16, 4, 15, 104, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (16917) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [111, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (161811) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [112, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (40167) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [111, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (8117) 25000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [106, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (31477) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 101, 11, 7, 108, 109, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (110117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 112, 16, 15, 17, 110, 115], ⟨areaIndex (4, 6, 8), true, ((mkRat (138901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 108, 104], ⟨areaIndex (0, 3, 9), true, ((mkRat (368227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 116, 117, 106], ⟨areaIndex (3, 6, 9), true, ((mkRat (19327) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 119, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (554227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [118, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (324901) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 120, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (42577) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 109, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (47901) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 109, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (151141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [115, 125, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (144633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [124, 122, 115, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (96819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [126, 113, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (69377) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [114, 11, 16, 4, 15, 121, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (135471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [128, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (20231) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [129, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (321471) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [128, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (162377) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [123, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (31531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 118, 11, 7, 125, 126, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (110147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 129, 16, 15, 17, 127, 132], ⟨areaIndex (4, 6, 8), true, ((mkRat (69469) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 125, 121], ⟨areaIndex (0, 3, 9), true, ((mkRat (9209) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 133, 134, 123], ⟨areaIndex (3, 6, 9), true, ((mkRat (7739) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 136, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (13859) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [135, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (162469) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 137, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (17039) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 126, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (2994) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 126, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (151151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [132, 142, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (144649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [141, 139, 132, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (193679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 130, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (13877) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [131, 11, 16, 4, 15, 138, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (67751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [145, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (5058) 15625))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [146, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (160751) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [145, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (32477) 100000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [140, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (25237) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 135, 11, 7, 142, 143, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (55077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 146, 16, 15, 17, 144, 149], ⟨areaIndex (4, 6, 8), true, ((mkRat (27789) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 142, 138], ⟨areaIndex (0, 3, 9), true, ((mkRat (368391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 150, 151, 140], ⟨areaIndex (3, 6, 9), true, ((mkRat (77413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 153, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (554391) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [152, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (64989) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 154, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (170413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [2, 8, 3, 142, 34], ⟨areaIndex (0, 2, 7), true, ((mkRat (7587) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 143, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (191619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 143, 2, 41], ⟨areaIndex (0, 3, 7), true, ((mkRat (151153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 160, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (36163) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [159, 156, 149, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (24211) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [161, 147, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (69387) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [148, 11, 16, 4, 15, 155, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (13551) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 5, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (80929) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [164, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (32151) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [163, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (162387) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [157, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (63101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [38, 152, 11, 7, 160, 161, 21], ⟨areaIndex (3, 6, 7), true, ((mkRat (22031) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 0, 7, true⟩, [39, 164, 16, 15, 32, 158, 160], ⟨areaIndex (0, 6, 7), false, ((mkRat (330041) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 164, 16, 15, 17, 162, 167], ⟨areaIndex (4, 6, 8), true, ((mkRat (138947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 30, 27, 26, 5, 160, 155], ⟨areaIndex (0, 3, 9), true, ((mkRat (184199) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 168, 169, 157], ⟨areaIndex (3, 6, 9), true, ((mkRat (77419) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [23, 172, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (277199) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [171, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (324947) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 173, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (170419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [5, 11, 174, 7, 38], ⟨areaIndex (0, 3, 6), true, ((mkRat (185979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 5, 161, 2, 35], ⟨areaIndex (2, 3, 4), true, ((mkRat (9581) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [167, 160, 21, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (144653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [178, 175, 167, 3, 34], ⟨areaIndex (2, 4, 8), true, ((mkRat (19369) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [179, 165, 26, 5, 37], ⟨areaIndex (3, 4, 9), true, ((mkRat (5551) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [166, 11, 16, 4, 15, 174, 33], ⟨areaIndex (2, 3, 6), true, ((mkRat (16939) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 30, 175, 22, 174, 26, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (263723) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [182, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (40189) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [181, 23, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (12991) 40000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [176, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (126207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 8, true⟩, [39, 182, 16, 15, 17, 180, 185], ⟨areaIndex (4, 6, 8), true, ((mkRat (34737) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 30, 27, 26, 186, 169, 176], ⟨areaIndex (3, 6, 9), true, ((mkRat (154841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [187, 7, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (81237) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [23, 188, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (340841) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 6, 1, 4, 8) false)) ⟨areaIndex (3, 6, 8), areaIndex (3, 4, 8), areaIndex (3, 4, 6), (mkRat (1023) 1000)⟩, [190, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (1972) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [34, 191, 7, 177, 183, 22, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (7173) 62500))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [30, 192, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (9399) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 184 (1, 2, 3) true, [((mkRat (-40189) 125000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 22 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 181 (3, 4, 9) false, [((mkRat (-45551) 40000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 16 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 7 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (57) 100)), ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (279) 1000)⟩, ⟨.record 189, (mkRat (81237) 250000)⟩, ⟨.record 160, (mkRat (151153) 1000000)⟩, ⟨.record 43, (mkRat (28636620453) 62500000000)⟩, ⟨.record 5, (mkRat (2368579777) 2500000000)⟩, ⟨.record 37, (mkRat (194469422309) 200000000000)⟩⟩, false, ⟨.record 34, (mkRat (989825690479) 1000000000000)⟩⟩, [((mkRat (-196868961) 100000000), []), ((mkRat (196868961) 100000000), [2, 3]), ((mkRat (-989825690479) 1000000000000), [2, 8]), ((mkRat (-196868961) 100000000), [3, 9]), ((mkRat (196868961) 100000000), [8]), ((mkRat (989825690479) 1000000000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (1371) 2500), (mkRat (3049) 10000)), ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 193, (mkRat (9399) 31250)⟩, ⟨.record 11, (mkRat (93) 1000)⟩, ⟨.record 160, (mkRat (151153) 1000000)⟩, ⟨.record 65, (mkRat (2061) 5000)⟩, ⟨.record 177, (mkRat (185979) 1000000)⟩, ⟨.record 170, (mkRat (330041) 500000)⟩⟩, false, ⟨.record 64, (mkRat (21403) 31250)⟩⟩, [((mkRat (33535681) 25000000), [2, 6]), ((mkRat (-21403) 31250), [2, 8]), ((mkRat (-33535681) 25000000), [6, 9]), ((mkRat (-33535681) 25000000), [7]), ((mkRat (33535681) 25000000), [7, 8]), ((mkRat (21403) 31250), [9])]⟩],
    [⟨0, 1, true, ((mkRat (99657) 250000))⟩,
    ⟨1, 0, true, ((mkRat (206369) 500000))⟩,
    ⟨1, 3, true, ((mkRat (24111) 250000))⟩,
    ⟨2, 1, false, ((mkRat (35173) 40000))⟩,
    ⟨3, 9, true, ((mkRat (17947) 62500))⟩,
    ⟨3, 10, false, ((mkRat (816577) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (153143) 250000))⟩,
    ⟨4, 10, true, ((mkRat (487831) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (12053) 12500))⟩,
    ⟨6, 12, false, ((mkRat (816549) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (435429) 500000))⟩,
    ⟨8, 12, true, ((mkRat (95519) 250000))⟩,
    ⟨8, 13, true, ((mkRat (440801) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (208177) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (788613) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (113077) 1000000))⟩,
    ⟨12, 2, false, ((mkRat (233197) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (1703) 2500))⟩,
    ⟨14, 8, true, ((mkRat (391227) 500000))⟩,
    ⟨15, 6, false, ((mkRat (510573) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (99701) 250000))⟩,
    ⟨0, 2, true, ((mkRat (52881) 500000))⟩,
    ⟨2, 1, false, ((mkRat (439597) 500000))⟩,
    ⟨3, 9, true, ((mkRat (143671) 500000))⟩,
    ⟨3, 10, false, ((mkRat (1633) 2000))⟩,
    ⟨4, 9, false, ((mkRat (612531) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (7624) 15625))⟩,
    ⟨5, 0, false, ((mkRat (241049) 250000))⟩,
    ⟨6, 12, false, ((mkRat (163297) 200000))⟩,
    ⟨7, 13, false, ((mkRat (217711) 250000))⟩,
    ⟨8, 12, true, ((mkRat (382133) 1000000))⟩,
    ⟨8, 13, true, ((mkRat (110243) 250000))⟩,
    ⟨9, 7, true, ((mkRat (2603) 12500))⟩,
    ⟨10, 7, false, ((mkRat (788537) 1000000))⟩,
    ⟨12, 3, false, ((mkRat (225207) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (681377) 1000000))⟩,
    ⟨14, 8, true, ((mkRat (391257) 500000))⟩,
    ⟨0, 2, true, ((mkRat (52889) 500000))⟩,
    ⟨1, 0, true, ((mkRat (412953) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (57479) 200000))⟩,
    ⟨3, 10, false, ((mkRat (816479) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (612519) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (97593) 200000))⟩,
    ⟨5, 0, false, ((mkRat (964071) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (32659) 40000))⟩,
    ⟨8, 13, true, ((mkRat (220497) 500000))⟩,
    ⟨9, 7, true, ((mkRat (208269) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (394213) 500000))⟩,
    ⟨12, 3, false, ((mkRat (225193) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (170351) 250000))⟩,
    ⟨14, 8, true, ((mkRat (195631) 250000))⟩],
    [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))]⟩⟩

def ppmp_node_rmmmmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmmmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmmmStage0SignData1 : List SignStep := (ppmp_node_rmmmmmStage0.signs.drop 0).take 8
def ppmp_node_rmmmmmStage0Facts1 : List SFact := ppmp_node_rmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage0Facts0
theorem ppmp_node_rmmmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts0 ppmp_node_rmmmmmStage0SignData1 = some ppmp_node_rmmmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmmStage0SignData2 : List SignStep := (ppmp_node_rmmmmmStage0.signs.drop 8).take 8
def ppmp_node_rmmmmmStage0Facts2 : List SFact := ppmp_node_rmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage0Facts1
theorem ppmp_node_rmmmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts1 ppmp_node_rmmmmmStage0SignData2 = some ppmp_node_rmmmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmmStage0SignData3 : List SignStep := (ppmp_node_rmmmmmStage0.signs.drop 16).take 7
def ppmp_node_rmmmmmStage0Facts3 : List SFact := ppmp_node_rmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage0Facts2
theorem ppmp_node_rmmmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts2 ppmp_node_rmmmmmStage0SignData3 = some ppmp_node_rmmmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts0 ppmp_node_rmmmmmStage0.signs = some ppmp_node_rmmmmmStage0Facts3 := by
  let chunks := ppmp_node_rmmmmmStage0SignData1 ++ (ppmp_node_rmmmmmStage0SignData2 ++ (ppmp_node_rmmmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts0 steps = some ppmp_node_rmmmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmmStage0Signs2_checked (ppmp_node_rmmmmmStage0Signs3_checked)))

theorem ppmp_node_rmmmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds7_checked :
    (listSlice ppmp_node_rmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Seeds_checked : ppmp_node_rmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage0Seeds0_checked, ppmp_node_rmmmmmStage0Seeds1_checked, ppmp_node_rmmmmmStage0Seeds2_checked, ppmp_node_rmmmmmStage0Seeds3_checked, ppmp_node_rmmmmmStage0Seeds4_checked, ppmp_node_rmmmmmStage0Seeds5_checked, ppmp_node_rmmmmmStage0Seeds6_checked, ppmp_node_rmmmmmStage0Seeds7_checked]

def ppmp_node_rmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (14200010743) 125000000000))⟩,
    ⟨28, true, ((mkRat (67633813941) 250000000000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨17, false, ((mkRat (241429) 250000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨123, false, ((mkRat (33700586741) 50000000000))⟩,
    ⟨128, false, ((mkRat (215371053337) 250000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨238, false, ((mkRat (37029505677) 62500000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨36, true, ((mkRat (7101) 40000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨238, true, ((mkRat (101963) 1000000))⟩,
    ⟨134, true, ((mkRat (75817) 500000))⟩,
    ⟨348, true, ((mkRat (155221) 500000))⟩,
    ⟨349, true, ((mkRat (129313) 1000000))⟩,
    ⟨278, true, ((mkRat (101963) 1000000))⟩,
    ⟨236, true, ((mkRat (30573) 250000))⟩,
    ⟨267, true, ((mkRat (12203) 125000))⟩,
    ⟨168, true, ((mkRat (101249) 1000000))⟩,
    ⟨139, true, ((mkRat (143073) 1000000))⟩,
    ⟨369, true, ((mkRat (117241) 1000000))⟩,
    ⟨79, true, ((mkRat (61703) 250000))⟩,
    ⟨48, true, ((mkRat (12329) 40000))⟩,
    ⟨38, true, ((mkRat (252777) 500000))⟩,
    ⟨49, true, ((mkRat (39137) 125000))⟩,
    ⟨123, true, ((mkRat (77073) 250000))⟩,
    ⟨127, true, ((mkRat (35453) 125000))⟩,
    ⟨138, true, ((mkRat (329073) 1000000))⟩,
    ⟨348, true, ((mkRat (315313) 1000000))⟩,
    ⟨368, true, ((mkRat (303241) 1000000))⟩,
    ⟨346, true, ((mkRat (59541) 500000))⟩,
    ⟨468, true, ((mkRat (27027) 200000))⟩,
    ⟨267, true, ((mkRat (6243) 50000))⟩,
    ⟨679, true, ((mkRat (111501) 1000000))⟩,
    ⟨367, true, ((mkRat (2147) 20000))⟩,
    ⟨36, false, ((mkRat (343193) 500000))⟩,
    ⟨268, false, ((mkRat (609681) 1000000))⟩,
    ⟨367, false, ((mkRat (6468) 15625))⟩,
    ⟨368, false, ((mkRat (86233) 125000))⟩,
    ⟨369, true, ((mkRat (24637) 200000))⟩,
    ⟨169, true, ((mkRat (94651) 1000000))⟩,
    ⟨149, true, ((mkRat (12613) 125000))⟩,
    ⟨39, true, ((mkRat (44257) 125000))⟩,
    ⟨139, true, ((mkRat (18271) 125000))⟩,
    ⟨369, true, ((mkRat (144807) 1000000))⟩,
    ⟨19, true, ((mkRat (280651) 1000000))⟩,
    ⟨38, true, ((mkRat (67507) 125000))⟩,
    ⟨48, true, ((mkRat (64227) 200000))⟩,
    ⟨127, true, ((mkRat (15543) 50000))⟩,
    ⟨138, true, ((mkRat (41521) 125000))⟩,
    ⟨368, true, ((mkRat (330807) 1000000))⟩,
    ⟨678, true, ((mkRat (297501) 1000000))⟩,
    ⟨27, true, ((mkRat (117847) 1000000))⟩,
    ⟨36, true, ((mkRat (183919) 1000000))⟩,
    ⟨234, true, ((mkRat (189117) 1000000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (8907) 62500))⟩,
    ⟨238, true, ((mkRat (117031) 1000000))⟩,
    ⟨137, true, ((mkRat (25133) 250000))⟩,
    ⟨134, true, ((mkRat (39031) 250000))⟩,
    ⟨248, true, ((mkRat (188221) 1000000))⟩,
    ⟨348, true, ((mkRat (51) 160))⟩,
    ⟨349, true, ((mkRat (68221) 500000))⟩,
    ⟨236, true, ((mkRat (26367) 200000))⟩,
    ⟨168, true, ((mkRat (27711) 250000))⟩,
    ⟨139, true, ((mkRat (73611) 500000))⟩,
    ⟨79, true, ((mkRat (1627) 6250))⟩,
    ⟨49, true, ((mkRat (12809) 40000))⟩,
    ⟨123, true, ((mkRat (63567) 200000))⟩,
    ⟨138, true, ((mkRat (166611) 500000))⟩,
    ⟨348, true, ((mkRat (161221) 500000))⟩,
    ⟨346, true, ((mkRat (7619) 62500))⟩,
    ⟨278, true, ((mkRat (60099) 500000))⟩,
    ⟨468, true, ((mkRat (27413) 200000))⟩,
    ⟨267, true, ((mkRat (70433) 500000))⟩,
    ⟨679, true, ((mkRat (113603) 1000000))⟩,
    ⟨367, true, ((mkRat (54731) 500000))⟩,
    ⟨268, false, ((mkRat (303801) 500000))⟩,
    ⟨468, true, ((mkRat (34449) 250000))⟩,
    ⟨39, true, ((mkRat (364001) 1000000))⟩,
    ⟨139, true, ((mkRat (152541) 1000000))⟩,
    ⟨369, true, ((mkRat (3791) 25000))⟩,
    ⟨38, true, ((mkRat (550001) 1000000))⟩,
    ⟨48, true, ((mkRat (80949) 250000))⟩,
    ⟨127, true, ((mkRat (163433) 500000))⟩,
    ⟨138, true, ((mkRat (338541) 1000000))⟩,
    ⟨368, true, ((mkRat (8441) 25000))⟩,
    ⟨678, true, ((mkRat (299603) 1000000))⟩,
    ⟨27, true, ((mkRat (120189) 1000000))⟩,
    ⟨36, true, ((mkRat (46287) 250000))⟩,
    ⟨234, true, ((mkRat (190417) 1000000))⟩,
    ⟨37, true, ((mkRat (4711) 31250))⟩,
    ⟨347, true, ((mkRat (71993) 500000))⟩,
    ⟨238, true, ((mkRat (5997) 50000))⟩,
    ⟨137, true, ((mkRat (10303) 100000))⟩,
    ⟨134, true, ((mkRat (78503) 500000))⟩,
    ⟨248, true, ((mkRat (24003) 125000))⟩,
    ⟨349, true, ((mkRat (34493) 250000))⟩,
    ⟨236, true, ((mkRat (134131) 1000000))⟩,
    ⟨168, true, ((mkRat (899) 8000))⟩,
    ⟨79, true, ((mkRat (131067) 500000))⟩,
    ⟨49, true, ((mkRat (64351) 200000))⟩,
    ⟨123, true, ((mkRat (320131) 1000000))⟩,
    ⟨348, true, ((mkRat (80993) 250000))⟩,
    ⟨346, true, ((mkRat (62211) 500000))⟩,
    ⟨278, true, ((mkRat (15207) 125000))⟩,
    ⟨267, true, ((mkRat (72357) 500000))⟩,
    ⟨679, true, ((mkRat (7141) 62500))⟩,
    ⟨367, true, ((mkRat (109887) 1000000))⟩,
    ⟨268, false, ((mkRat (607201) 1000000))⟩,
    ⟨468, true, ((mkRat (34633) 250000))⟩,
    ⟨39, true, ((mkRat (366453) 1000000))⟩,
    ⟨139, true, ((mkRat (155257) 1000000))⟩,
    ⟨369, true, ((mkRat (76799) 500000))⟩,
    ⟨38, true, ((mkRat (552453) 1000000))⟩,
    ⟨48, true, ((mkRat (81133) 250000))⟩,
    ⟨127, true, ((mkRat (165357) 500000))⟩,
    ⟨138, true, ((mkRat (341257) 1000000))⟩,
    ⟨368, true, ((mkRat (169799) 500000))⟩,
    ⟨678, true, ((mkRat (9383) 31250))⟩,
    ⟨27, true, ((mkRat (30151) 250000))⟩,
    ⟨36, true, ((mkRat (46363) 250000))⟩,
    ⟨234, true, ((mkRat (95337) 500000))⟩,
    ⟨37, true, ((mkRat (37739) 250000))⟩,
    ⟨347, true, ((mkRat (72149) 500000))⟩,
    ⟨238, true, ((mkRat (15107) 125000))⟩,
    ⟨137, true, ((mkRat (103817) 1000000))⟩,
    ⟨134, true, ((mkRat (31439) 200000))⟩,
    ⟨248, true, ((mkRat (38573) 200000))⟩,
    ⟨349, true, ((mkRat (69151) 500000))⟩,
    ⟨236, true, ((mkRat (134691) 1000000))⟩,
    ⟨168, true, ((mkRat (112819) 1000000))⟩,
    ⟨79, true, ((mkRat (262593) 1000000))⟩,
    ⟨49, true, ((mkRat (64417) 200000))⟩,
    ⟨123, true, ((mkRat (320691) 1000000))⟩,
    ⟨348, true, ((mkRat (162151) 500000))⟩,
    ⟨346, true, ((mkRat (125143) 1000000))⟩,
    ⟨278, true, ((mkRat (122039) 1000000))⟩,
    ⟨267, true, ((mkRat (145529) 1000000))⟩,
    ⟨679, true, ((mkRat (57219) 500000))⟩,
    ⟨367, true, ((mkRat (5501) 50000))⟩,
    ⟨268, false, ((mkRat (303537) 500000))⟩,
    ⟨468, true, ((mkRat (69347) 500000))⟩,
    ⟨39, true, ((mkRat (183513) 500000))⟩,
    ⟨139, true, ((mkRat (39071) 250000))⟩,
    ⟨369, true, ((mkRat (154167) 1000000))⟩,
    ⟨38, true, ((mkRat (276513) 500000))⟩,
    ⟨48, true, ((mkRat (162347) 500000))⟩,
    ⟨127, true, ((mkRat (331529) 1000000))⟩,
    ⟨138, true, ((mkRat (85571) 250000))⟩,
    ⟨368, true, ((mkRat (340167) 1000000))⟩,
    ⟨678, true, ((mkRat (150219) 500000))⟩,
    ⟨27, true, ((mkRat (60343) 500000))⟩,
    ⟨36, true, ((mkRat (185523) 1000000))⟩,
    ⟨234, true, ((mkRat (190729) 1000000))⟩,
    ⟨37, true, ((mkRat (151) 1000))⟩,
    ⟨347, true, ((mkRat (72183) 500000))⟩,
    ⟨238, true, ((mkRat (60573) 500000))⟩,
    ⟨137, true, ((mkRat (52033) 500000))⟩,
    ⟨134, true, ((mkRat (39309) 250000))⟩,
    ⟨248, true, ((mkRat (193047) 1000000))⟩,
    ⟨349, true, ((mkRat (69187) 500000))⟩,
    ⟨236, true, ((mkRat (16853) 125000))⟩,
    ⟨168, true, ((mkRat (112919) 1000000))⟩,
    ⟨79, true, ((mkRat (262699) 1000000))⟩,
    ⟨49, true, ((mkRat (322157) 1000000))⟩,
    ⟨123, true, ((mkRat (40103) 125000))⟩,
    ⟨348, true, ((mkRat (162187) 500000))⟩,
    ⟨346, true, ((mkRat (125353) 1000000))⟩,
    ⟨278, true, ((mkRat (2443) 20000))⟩,
    ⟨267, true, ((mkRat (145701) 1000000))⟩,
    ⟨679, true, ((mkRat (114487) 1000000))⟩,
    ⟨367, true, ((mkRat (110049) 1000000))⟩,
    ⟨268, false, ((mkRat (303517) 500000))⟩,
    ⟨468, true, ((mkRat (138729) 1000000))⟩,
    ⟨39, true, ((mkRat (183579) 500000))⟩,
    ⟨139, true, ((mkRat (31327) 200000))⟩,
    ⟨369, true, ((mkRat (77163) 500000))⟩,
    ⟨38, true, ((mkRat (276579) 500000))⟩,
    ⟨48, true, ((mkRat (324729) 1000000))⟩,
    ⟨127, true, ((mkRat (331701) 1000000))⟩,
    ⟨138, true, ((mkRat (68527) 200000))⟩,
    ⟨368, true, ((mkRat (170163) 500000))⟩,
    ⟨678, true, ((mkRat (300487) 1000000))⟩,
    ⟨27, true, ((mkRat (120703) 1000000))⟩,
    ⟨36, true, ((mkRat (185539) 1000000))⟩,
    ⟨234, true, ((mkRat (190741) 1000000))⟩,
    ⟨37, true, ((mkRat (151009) 1000000))⟩,
    ⟨347, true, ((mkRat (7219) 50000))⟩,
    ⟨238, true, ((mkRat (60617) 500000))⟩,
    ⟨137, true, ((mkRat (52071) 500000))⟩,
    ⟨134, true, ((mkRat (31449) 200000))⟩,
    ⟨248, true, ((mkRat (193087) 1000000))⟩,
    ⟨349, true, ((mkRat (138389) 1000000))⟩,
    ⟨236, true, ((mkRat (16857) 125000))⟩,
    ⟨168, true, ((mkRat (112941) 1000000))⟩,
    ⟨79, true, ((mkRat (262723) 1000000))⟩,
    ⟨49, true, ((mkRat (80543) 250000))⟩,
    ⟨123, true, ((mkRat (40107) 125000))⟩,
    ⟨348, true, ((mkRat (324389) 1000000))⟩,
    ⟨346, true, ((mkRat (125411) 1000000))⟩,
    ⟨278, true, ((mkRat (61091) 500000))⟩,
    ⟨267, true, ((mkRat (72869) 500000))⟩,
    ⟨679, true, ((mkRat (229) 2000))⟩,
    ⟨367, true, ((mkRat (22011) 200000))⟩,
    ⟨268, false, ((mkRat (303511) 500000))⟩,
    ⟨468, true, ((mkRat (8671) 62500))⟩,
    ⟨39, true, ((mkRat (367187) 1000000))⟩,
    ⟨139, true, ((mkRat (156749) 1000000))⟩,
    ⟨369, true, ((mkRat (154369) 1000000))⟩,
    ⟨38, true, ((mkRat (553187) 1000000))⟩,
    ⟨48, true, ((mkRat (5074) 15625))⟩,
    ⟨127, true, ((mkRat (165869) 500000))⟩,
    ⟨138, true, ((mkRat (342749) 1000000))⟩,
    ⟨368, true, ((mkRat (340369) 1000000))⟩,
    ⟨678, true, ((mkRat (601) 2000))⟩,
    ⟨27, true, ((mkRat (120707) 1000000))⟩,
    ⟨36, true, ((mkRat (92771) 500000))⟩,
    ⟨234, true, ((mkRat (190743) 1000000))⟩,
    ⟨37, true, ((mkRat (151011) 1000000))⟩,
    ⟨347, true, ((mkRat (2256) 15625))⟩,
    ⟨238, true, ((mkRat (121261) 1000000))⟩,
    ⟨248, true, ((mkRat (38619) 200000))⟩,
    ⟨349, true, ((mkRat (17299) 125000))⟩,
    ⟨236, true, ((mkRat (134863) 1000000))⟩,
    ⟨168, true, ((mkRat (56473) 500000))⟩,
    ⟨79, true, ((mkRat (32841) 125000))⟩,
    ⟨49, true, ((mkRat (12887) 40000))⟩,
    ⟨123, true, ((mkRat (320863) 1000000))⟩,
    ⟨348, true, ((mkRat (40549) 125000))⟩,
    ⟨346, true, ((mkRat (125427) 1000000))⟩,
    ⟨278, true, ((mkRat (12219) 100000))⟩,
    ⟨267, true, ((mkRat (145747) 1000000))⟩,
    ⟨679, true, ((mkRat (114503) 1000000))⟩,
    ⟨367, true, ((mkRat (110057) 1000000))⟩,
    ⟨67, false, ((mkRat (330863) 500000))⟩,
    ⟨268, false, ((mkRat (303509) 500000))⟩,
    ⟨468, true, ((mkRat (69369) 500000))⟩,
    ⟨39, true, ((mkRat (183597) 500000))⟩,
    ⟨369, true, ((mkRat (154381) 1000000))⟩,
    ⟨38, true, ((mkRat (276597) 500000))⟩,
    ⟨48, true, ((mkRat (162369) 500000))⟩,
    ⟨127, true, ((mkRat (331747) 1000000))⟩,
    ⟨368, true, ((mkRat (340381) 1000000))⟩,
    ⟨678, true, ((mkRat (300503) 1000000))⟩,
    ⟨27, true, ((mkRat (30177) 250000))⟩,
    ⟨36, true, ((mkRat (185543) 1000000))⟩,
    ⟨234, true, ((mkRat (23843) 125000))⟩,
    ⟨349, true, ((mkRat (138393) 1000000))⟩,
    ⟨236, true, ((mkRat (8429) 62500))⟩,
    ⟨168, true, ((mkRat (112947) 1000000))⟩,
    ⟨79, true, ((mkRat (26273) 100000))⟩,
    ⟨78, true, ((mkRat (44873) 100000))⟩,
    ⟨123, true, ((mkRat (10027) 31250))⟩,
    ⟨346, true, ((mkRat (15679) 125000))⟩,
    ⟨278, true, ((mkRat (122193) 1000000))⟩,
    ⟨267, true, ((mkRat (145749) 1000000))⟩,
    ⟨679, true, ((mkRat (22901) 200000))⟩,
    ⟨39, true, ((mkRat (73439) 200000))⟩,
    ⟨369, true, ((mkRat (9649) 62500))⟩,
    ⟨38, true, ((mkRat (110639) 200000))⟩,
    ⟨127, true, ((mkRat (331749) 1000000))⟩,
    ⟨368, true, ((mkRat (10637) 31250))⟩,
    ⟨678, true, ((mkRat (60101) 200000))⟩,
    ⟨236, true, ((mkRat (26973) 200000))⟩,
    ⟨67, true, ((mkRat (141277) 1000000))⟩,
    ⟨268, true, ((mkRat (33583) 200000))⟩,
    ⟨123, true, ((mkRat (64173) 200000))⟩]
theorem ppmp_node_rmmmmmStage0Records_eq : ppmp_node_rmmmmmStage0Records = ppmp_node_rmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmmStage0Area0_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area1_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area2_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area3_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area4_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area5_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area6_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area7_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area8_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area9_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area10_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area11_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area12_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area13_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area14_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area15_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area16_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area17_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area18_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area19_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area20_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area21_checked :
    ppmp_node_rmmmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records (252,9) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Area_checked :
    ppmp_node_rmmmmmStage0.area.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 9)] ppmp_node_rmmmmmStage0Records_eq (by decide +kernel) ppmp_node_rmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage0Area0_checked, ppmp_node_rmmmmmStage0Area1_checked, ppmp_node_rmmmmmStage0Area2_checked, ppmp_node_rmmmmmStage0Area3_checked, ppmp_node_rmmmmmStage0Area4_checked, ppmp_node_rmmmmmStage0Area5_checked, ppmp_node_rmmmmmStage0Area6_checked, ppmp_node_rmmmmmStage0Area7_checked, ppmp_node_rmmmmmStage0Area8_checked, ppmp_node_rmmmmmStage0Area9_checked, ppmp_node_rmmmmmStage0Area10_checked, ppmp_node_rmmmmmStage0Area11_checked, ppmp_node_rmmmmmStage0Area12_checked, ppmp_node_rmmmmmStage0Area13_checked, ppmp_node_rmmmmmStage0Area14_checked, ppmp_node_rmmmmmStage0Area15_checked, ppmp_node_rmmmmmStage0Area16_checked, ppmp_node_rmmmmmStage0Area17_checked, ppmp_node_rmmmmmStage0Area18_checked, ppmp_node_rmmmmmStage0Area19_checked, ppmp_node_rmmmmmStage0Area20_checked, ppmp_node_rmmmmmStage0Area21_checked]

theorem ppmp_node_rmmmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmmStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Factors_checked : ppmp_node_rmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage0Factors0_checked, ppmp_node_rmmmmmStage0Factors1_checked, ppmp_node_rmmmmmStage0Factors2_checked]

def ppmp_node_rmmmmmStage0CutData1 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmmStage0CutBox1 : Box := [((mkRat (410441) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0CutData1 = some ppmp_node_rmmmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData2 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (440301) 500000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox1 ppmp_node_rmmmmmStage0CutData2 = some ppmp_node_rmmmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData3 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (440301) 500000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (785139) 1000000)), ((mkRat (105609) 1000000), (mkRat (166447) 200000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (102151) 125000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox2 ppmp_node_rmmmmmStage0CutData3 = some ppmp_node_rmmmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData4 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (440301) 500000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (785139) 1000000)), ((mkRat (19941) 100000), (mkRat (166447) 200000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox3 ppmp_node_rmmmmmStage0CutData4 = some ppmp_node_rmmmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData5 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (440301) 500000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112203) 1000000), (mkRat (600591) 1000000)), ((mkRat (19941) 100000), (mkRat (398601) 500000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox4 ppmp_node_rmmmmmStage0CutData5 = some ppmp_node_rmmmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData6 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (398597) 1000000), (mkRat (440301) 500000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112203) 1000000), (mkRat (511949) 1000000)), ((mkRat (19941) 100000), (mkRat (398601) 500000)), ((mkRat (195407) 250000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (33967) 50000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox5 ppmp_node_rmmmmmStage0CutData6 = some ppmp_node_rmmmmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData7 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmmStage0CutBox7 : Box := [((mkRat (410543) 1000000), (mkRat (193127) 200000)), ((mkRat (398597) 1000000), (mkRat (880453) 1000000)), ((mkRat (105609) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112203) 1000000), (mkRat (511949) 1000000)), ((mkRat (19941) 100000), (mkRat (398601) 500000)), ((mkRat (195407) 250000), 1), ((mkRat (143393) 500000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (816713) 1000000)), ((mkRat (33967) 50000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox6 ppmp_node_rmmmmmStage0CutData7 = some ppmp_node_rmmmmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData8 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmmStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (965501) 1000000)), ((mkRat (398597) 1000000), (mkRat (880453) 1000000)), ((mkRat (105609) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112203) 1000000), (mkRat (511949) 1000000)), ((mkRat (19941) 100000), (mkRat (398601) 500000)), ((mkRat (195407) 250000), 1), ((mkRat (143393) 500000), (mkRat (306361) 500000)), ((mkRat (487487) 1000000), (mkRat (816713) 1000000)), ((mkRat (33967) 50000), 1), ((mkRat (47617) 125000), (mkRat (816609) 1000000)), ((mkRat (438561) 1000000), (mkRat (217727) 250000))]
theorem ppmp_node_rmmmmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox7 ppmp_node_rmmmmmStage0CutData8 = some ppmp_node_rmmmmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData9 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmmStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (965501) 1000000)), ((mkRat (398597) 1000000), (mkRat (880453) 1000000)), ((mkRat (105609) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112953) 1000000), (mkRat (511949) 1000000)), ((mkRat (207201) 1000000), (mkRat (197587) 250000)), ((mkRat (195407) 250000), 1), ((mkRat (143393) 500000), (mkRat (306361) 500000)), ((mkRat (487487) 1000000), (mkRat (816713) 1000000)), ((mkRat (33967) 50000), 1), ((mkRat (38147) 100000), (mkRat (816609) 1000000)), ((mkRat (440251) 1000000), (mkRat (217727) 250000))]
theorem ppmp_node_rmmmmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox8 ppmp_node_rmmmmmStage0CutData9 = some ppmp_node_rmmmmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData10 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmmStage0CutBox10 : Box := [((mkRat (412711) 1000000), (mkRat (965501) 1000000)), ((mkRat (398597) 1000000), (mkRat (880453) 1000000)), ((mkRat (105627) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (225339) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112953) 1000000), (mkRat (511949) 1000000)), ((mkRat (207201) 1000000), (mkRat (197587) 250000)), ((mkRat (782183) 1000000), 1), ((mkRat (143393) 500000), (mkRat (306361) 500000)), ((mkRat (487487) 1000000), (mkRat (816713) 1000000)), ((mkRat (681003) 1000000), 1), ((mkRat (38147) 100000), (mkRat (816609) 1000000)), ((mkRat (440251) 1000000), (mkRat (217727) 250000))]
theorem ppmp_node_rmmmmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox9 ppmp_node_rmmmmmStage0CutData10 = some ppmp_node_rmmmmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData11 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmmStage0CutBox11 : Box := [((mkRat (412711) 1000000), (mkRat (965501) 1000000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (116659) 500000)), ((mkRat (96323) 1000000), (mkRat (225339) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112953) 1000000), (mkRat (511949) 1000000)), ((mkRat (207201) 1000000), (mkRat (197587) 250000)), ((mkRat (782183) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (487487) 1000000), (mkRat (816603) 1000000)), ((mkRat (681003) 1000000), 1), ((mkRat (38147) 100000), (mkRat (816609) 1000000)), ((mkRat (440251) 1000000), (mkRat (217727) 250000))]
theorem ppmp_node_rmmmmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox10 ppmp_node_rmmmmmStage0CutData11 = some ppmp_node_rmmmmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData12 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmmmStage0CutBox12 : Box := [((mkRat (412711) 1000000), (mkRat (192857) 200000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (116659) 500000)), ((mkRat (96323) 1000000), (mkRat (225339) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (112953) 1000000), (mkRat (511949) 1000000)), ((mkRat (207201) 1000000), (mkRat (197587) 250000)), ((mkRat (782183) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (681003) 1000000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (440251) 1000000), (mkRat (217721) 250000))]
theorem ppmp_node_rmmmmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox11 ppmp_node_rmmmmmStage0CutData12 = some ppmp_node_rmmmmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData13 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmmmStage0CutBox13 : Box := [((mkRat (412711) 1000000), (mkRat (192857) 200000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (96323) 1000000), (mkRat (225339) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782183) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (681003) 1000000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]
theorem ppmp_node_rmmmmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox12 ppmp_node_rmmmmmStage0CutData13 = some ppmp_node_rmmmmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmmmmmStage0CutData14 : List Cut := (ppmp_node_rmmmmmStage0.coordinate.updates.drop 65).take 3
def ppmp_node_rmmmmmStage0CutBox14 : Box := [((mkRat (412711) 1000000), (mkRat (192857) 200000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (96323) 1000000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]
theorem ppmp_node_rmmmmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0CutBox13 ppmp_node_rmmmmmStage0CutData14 = some ppmp_node_rmmmmmStage0CutBox14 := by
  decide +kernel

theorem ppmp_node_rmmmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0.coordinate.updates = some ppmp_node_rmmmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmmStage0CutData1 ++ (ppmp_node_rmmmmmStage0CutData2 ++ (ppmp_node_rmmmmmStage0CutData3 ++ (ppmp_node_rmmmmmStage0CutData4 ++ (ppmp_node_rmmmmmStage0CutData5 ++ (ppmp_node_rmmmmmStage0CutData6 ++ (ppmp_node_rmmmmmStage0CutData7 ++ (ppmp_node_rmmmmmStage0CutData8 ++ (ppmp_node_rmmmmmStage0CutData9 ++ (ppmp_node_rmmmmmStage0CutData10 ++ (ppmp_node_rmmmmmStage0CutData11 ++ (ppmp_node_rmmmmmStage0CutData12 ++ (ppmp_node_rmmmmmStage0CutData13 ++ (ppmp_node_rmmmmmStage0CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmmStage0CutBox14 = ppmp_node_rmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0Input updates = some ppmp_node_rmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmmmmmStage0Cut13_checked (ppmp_node_rmmmmmStage0Cut14_checked)))))))))))))))

theorem ppmp_node_rmmmmmStage0Coordinate_checked :
    ppmp_node_rmmmmmStage0.coordinate.check .ppmp ppmp_node_rmmmmmStage0Input ppmp_node_rmmmmmStage0Facts3 ppmp_node_rmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmmStage0Factors_checked ppmp_node_rmmmmmStage0Cuts_checked

theorem ppmp_node_rmmmmmStage0_checked : ppmp_node_rmmmmmStage0.check .ppmp ppmp_node_rmmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmmStage0Signs_checked ppmp_node_rmmmmmStage0Area_checked (ppmp_node_rmmmmmStage0Records_eq ▸ ppmp_node_rmmmmmStage0Coordinate_checked)

def ppmp_node_rmmmmmStage1Input : Box := [((mkRat (412711) 1000000), (mkRat (192857) 200000)), ((mkRat (398597) 1000000), (mkRat (880431) 1000000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (96323) 1000000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (57417) 200000), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]

def ppmp_node_rmmmmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmmmStage1SignData1 : List SignStep := (ppmp_node_rmmmmmStage1.signs.drop 0).take 8
def ppmp_node_rmmmmmStage1Facts1 : List SFact := ppmp_node_rmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage1Facts0
theorem ppmp_node_rmmmmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts0 ppmp_node_rmmmmmStage1SignData1 = some ppmp_node_rmmmmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rmmmmmStage1SignData2 : List SignStep := (ppmp_node_rmmmmmStage1.signs.drop 8).take 8
def ppmp_node_rmmmmmStage1Facts2 : List SFact := ppmp_node_rmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage1Facts1
theorem ppmp_node_rmmmmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts1 ppmp_node_rmmmmmStage1SignData2 = some ppmp_node_rmmmmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rmmmmmStage1SignData3 : List SignStep := (ppmp_node_rmmmmmStage1.signs.drop 16).take 7
def ppmp_node_rmmmmmStage1Facts3 : List SFact := ppmp_node_rmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmmStage1Facts2
theorem ppmp_node_rmmmmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts2 ppmp_node_rmmmmmStage1SignData3 = some ppmp_node_rmmmmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts0 ppmp_node_rmmmmmStage1.signs = some ppmp_node_rmmmmmStage1Facts3 := by
  let chunks := ppmp_node_rmmmmmStage1SignData1 ++ (ppmp_node_rmmmmmStage1SignData2 ++ (ppmp_node_rmmmmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts0 steps = some ppmp_node_rmmmmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmmStage1Signs1_checked (replaySigns_compose ppmp_node_rmmmmmStage1Signs2_checked (ppmp_node_rmmmmmStage1Signs3_checked)))

theorem ppmp_node_rmmmmmStage1Seeds0_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds1_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds2_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds3_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds4_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds5_checked :
    (listSlice ppmp_node_rmmmmmStage1.area.seeds (40,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Seeds_checked : ppmp_node_rmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage1Seeds0_checked, ppmp_node_rmmmmmStage1Seeds1_checked, ppmp_node_rmmmmmStage1Seeds2_checked, ppmp_node_rmmmmmStage1Seeds3_checked, ppmp_node_rmmmmmStage1Seeds4_checked, ppmp_node_rmmmmmStage1Seeds5_checked]

def ppmp_node_rmmmmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (398597) 1000000))⟩,
    ⟨28, true, ((mkRat (33935352789) 125000000000))⟩,
    ⟨34, true, ((mkRat (2368579777) 2500000000))⟩,
    ⟨38, true, ((mkRat (4905825201) 10000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (161046506519) 250000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (192857) 200000))⟩,
    ⟨17, false, ((mkRat (192857) 200000))⟩,
    ⟨18, false, ((mkRat (157487604771) 200000000000))⟩,
    ⟨34, false, ((mkRat (989825690479) 1000000000000))⟩,
    ⟨37, false, ((mkRat (530026286163) 1000000000000))⟩,
    ⟨38, false, ((mkRat (474244229201) 500000000000))⟩,
    ⟨47, false, ((mkRat (194469422309) 200000000000))⟩,
    ⟨48, false, ((mkRat (93874723749) 125000000000))⟩,
    ⟨123, false, ((mkRat (134583314391) 200000000000))⟩,
    ⟨137, false, ((mkRat (31689) 62500))⟩,
    ⟨234, false, ((mkRat (3359617621) 5000000000))⟩,
    ⟨237, false, ((mkRat (65585608167) 200000000000))⟩,
    ⟨347, false, ((mkRat (28636620453) 62500000000))⟩,
    ⟨348, false, ((mkRat (16104974611) 25000000000))⟩,
    ⟨478, false, ((mkRat (2567492081) 5000000000))⟩,
    ⟨39, false, ((mkRat (762489) 1000000))⟩,
    ⟨36, true, ((mkRat (44519) 250000))⟩,
    ⟨37, true, ((mkRat (36001) 250000))⟩,
    ⟨347, true, ((mkRat (27051) 200000))⟩,
    ⟨134, true, ((mkRat (243) 1600))⟩,
    ⟨348, true, ((mkRat (15533) 50000))⟩,
    ⟨349, true, ((mkRat (64713) 500000))⟩,
    ⟨236, true, ((mkRat (61477) 500000))⟩,
    ⟨369, true, ((mkRat (58663) 500000))⟩,
    ⟨48, true, ((mkRat (309603) 1000000))⟩,
    ⟨38, true, ((mkRat (253547) 500000))⟩,
    ⟨49, true, ((mkRat (4912) 15625))⟩,
    ⟨123, true, ((mkRat (154477) 500000))⟩,
    ⟨348, true, ((mkRat (157713) 500000))⟩,
    ⟨368, true, ((mkRat (151663) 500000))⟩,
    ⟨346, true, ((mkRat (119421) 1000000))⟩,
    ⟨468, true, ((mkRat (135341) 1000000))⟩,
    ⟨367, true, ((mkRat (3357) 31250))⟩,
    ⟨36, false, ((mkRat (21403) 31250))⟩,
    ⟨367, false, ((mkRat (2061) 5000))⟩,
    ⟨39, true, ((mkRat (44409) 125000))⟩,
    ⟨369, true, ((mkRat (36269) 250000))⟩,
    ⟨38, true, ((mkRat (67659) 125000))⟩,
    ⟨48, true, ((mkRat (321341) 1000000))⟩,
    ⟨368, true, ((mkRat (82769) 250000))⟩,
    ⟨36, true, ((mkRat (92177) 500000))⟩,
    ⟨234, true, ((mkRat (189971) 1000000))⟩,
    ⟨37, true, ((mkRat (149853) 1000000))⟩,
    ⟨347, true, ((mkRat (14273) 100000))⟩,
    ⟨248, true, ((mkRat (188693) 1000000))⟩,
    ⟨349, true, ((mkRat (68381) 500000))⟩,
    ⟨236, true, ((mkRat (66239) 500000))⟩,
    ⟨49, true, ((mkRat (40213) 125000))⟩,
    ⟨123, true, ((mkRat (159239) 500000))⟩,
    ⟨348, true, ((mkRat (161381) 500000))⟩,
    ⟨346, true, ((mkRat (3831) 31250))⟩,
    ⟨468, true, ((mkRat (137181) 1000000))⟩,
    ⟨367, true, ((mkRat (109543) 1000000))⟩,
    ⟨468, true, ((mkRat (137979) 1000000))⟩,
    ⟨39, true, ((mkRat (365193) 1000000))⟩,
    ⟨369, true, ((mkRat (38007) 250000))⟩,
    ⟨38, true, ((mkRat (551193) 1000000))⟩,
    ⟨48, true, ((mkRat (323979) 1000000))⟩,
    ⟨368, true, ((mkRat (84507) 250000))⟩,
    ⟨234, true, ((mkRat (191283) 1000000))⟩,
    ⟨37, true, ((mkRat (150887) 1000000))⟩,
    ⟨347, true, ((mkRat (144241) 1000000))⟩,
    ⟨248, true, ((mkRat (192583) 1000000))⟩,
    ⟨349, true, ((mkRat (138339) 1000000))⟩,
    ⟨236, true, ((mkRat (5391) 40000))⟩,
    ⟨49, true, ((mkRat (323281) 1000000))⟩,
    ⟨123, true, ((mkRat (12831) 40000))⟩,
    ⟨348, true, ((mkRat (324339) 1000000))⟩,
    ⟨346, true, ((mkRat (62583) 500000))⟩,
    ⟨367, true, ((mkRat (5499) 50000))⟩,
    ⟨468, true, ((mkRat (69367) 500000))⟩,
    ⟨39, true, ((mkRat (367649) 1000000))⟩,
    ⟨369, true, ((mkRat (9627) 62500))⟩,
    ⟨38, true, ((mkRat (553649) 1000000))⟩,
    ⟨48, true, ((mkRat (162367) 500000))⟩,
    ⟨368, true, ((mkRat (5313) 15625))⟩,
    ⟨234, true, ((mkRat (47887) 250000))⟩,
    ⟨37, true, ((mkRat (18887) 125000))⟩,
    ⟨347, true, ((mkRat (36141) 250000))⟩,
    ⟨248, true, ((mkRat (3869) 20000))⟩,
    ⟨349, true, ((mkRat (3467) 25000))⟩,
    ⟨236, true, ((mkRat (16917) 125000))⟩,
    ⟨49, true, ((mkRat (161811) 500000))⟩,
    ⟨123, true, ((mkRat (40167) 125000))⟩,
    ⟨348, true, ((mkRat (8117) 25000))⟩,
    ⟨346, true, ((mkRat (31477) 250000))⟩,
    ⟨367, true, ((mkRat (110117) 1000000))⟩,
    ⟨468, true, ((mkRat (138901) 1000000))⟩,
    ⟨39, true, ((mkRat (368227) 1000000))⟩,
    ⟨369, true, ((mkRat (19327) 125000))⟩,
    ⟨38, true, ((mkRat (554227) 1000000))⟩,
    ⟨48, true, ((mkRat (324901) 1000000))⟩,
    ⟨368, true, ((mkRat (42577) 125000))⟩,
    ⟨234, true, ((mkRat (47901) 250000))⟩,
    ⟨37, true, ((mkRat (151141) 1000000))⟩,
    ⟨347, true, ((mkRat (144633) 1000000))⟩,
    ⟨248, true, ((mkRat (96819) 500000))⟩,
    ⟨349, true, ((mkRat (69377) 500000))⟩,
    ⟨236, true, ((mkRat (135471) 1000000))⟩,
    ⟨49, true, ((mkRat (20231) 62500))⟩,
    ⟨123, true, ((mkRat (321471) 1000000))⟩,
    ⟨348, true, ((mkRat (162377) 500000))⟩,
    ⟨346, true, ((mkRat (31531) 250000))⟩,
    ⟨367, true, ((mkRat (110147) 1000000))⟩,
    ⟨468, true, ((mkRat (69469) 500000))⟩,
    ⟨39, true, ((mkRat (9209) 25000))⟩,
    ⟨369, true, ((mkRat (7739) 50000))⟩,
    ⟨38, true, ((mkRat (13859) 25000))⟩,
    ⟨48, true, ((mkRat (162469) 500000))⟩,
    ⟨368, true, ((mkRat (17039) 50000))⟩,
    ⟨234, true, ((mkRat (2994) 15625))⟩,
    ⟨37, true, ((mkRat (151151) 1000000))⟩,
    ⟨347, true, ((mkRat (144649) 1000000))⟩,
    ⟨248, true, ((mkRat (193679) 1000000))⟩,
    ⟨349, true, ((mkRat (13877) 100000))⟩,
    ⟨236, true, ((mkRat (67751) 500000))⟩,
    ⟨49, true, ((mkRat (5058) 15625))⟩,
    ⟨123, true, ((mkRat (160751) 500000))⟩,
    ⟨348, true, ((mkRat (32477) 100000))⟩,
    ⟨346, true, ((mkRat (25237) 200000))⟩,
    ⟨367, true, ((mkRat (55077) 500000))⟩,
    ⟨468, true, ((mkRat (27789) 200000))⟩,
    ⟨39, true, ((mkRat (368391) 1000000))⟩,
    ⟨369, true, ((mkRat (77413) 500000))⟩,
    ⟨38, true, ((mkRat (554391) 1000000))⟩,
    ⟨48, true, ((mkRat (64989) 200000))⟩,
    ⟨368, true, ((mkRat (170413) 500000))⟩,
    ⟨27, true, ((mkRat (7587) 62500))⟩,
    ⟨234, true, ((mkRat (191619) 1000000))⟩,
    ⟨37, true, ((mkRat (151153) 1000000))⟩,
    ⟨347, true, ((mkRat (36163) 250000))⟩,
    ⟨248, true, ((mkRat (24211) 125000))⟩,
    ⟨349, true, ((mkRat (69387) 500000))⟩,
    ⟨236, true, ((mkRat (13551) 100000))⟩,
    ⟨49, true, ((mkRat (80929) 250000))⟩,
    ⟨123, true, ((mkRat (32151) 100000))⟩,
    ⟨348, true, ((mkRat (162387) 500000))⟩,
    ⟨346, true, ((mkRat (63101) 500000))⟩,
    ⟨367, true, ((mkRat (22031) 200000))⟩,
    ⟨67, false, ((mkRat (330041) 500000))⟩,
    ⟨468, true, ((mkRat (138947) 1000000))⟩,
    ⟨39, true, ((mkRat (184199) 500000))⟩,
    ⟨369, true, ((mkRat (77419) 500000))⟩,
    ⟨38, true, ((mkRat (277199) 500000))⟩,
    ⟨48, true, ((mkRat (324947) 1000000))⟩,
    ⟨368, true, ((mkRat (170419) 500000))⟩,
    ⟨36, true, ((mkRat (185979) 1000000))⟩,
    ⟨234, true, ((mkRat (9581) 50000))⟩,
    ⟨347, true, ((mkRat (144653) 1000000))⟩,
    ⟨248, true, ((mkRat (19369) 100000))⟩,
    ⟨349, true, ((mkRat (5551) 40000))⟩,
    ⟨236, true, ((mkRat (16939) 125000))⟩,
    ⟨79, true, ((mkRat (263723) 1000000))⟩,
    ⟨123, true, ((mkRat (40189) 125000))⟩,
    ⟨348, true, ((mkRat (12991) 40000))⟩,
    ⟨346, true, ((mkRat (126207) 1000000))⟩,
    ⟨468, true, ((mkRat (34737) 250000))⟩,
    ⟨369, true, ((mkRat (154841) 1000000))⟩,
    ⟨48, true, ((mkRat (81237) 250000))⟩,
    ⟨368, true, ((mkRat (340841) 1000000))⟩,
    ⟨346, true, ((mkRat (1972) 15625))⟩,
    ⟨679, true, ((mkRat (7173) 62500))⟩,
    ⟨678, true, ((mkRat (9399) 31250))⟩]
theorem ppmp_node_rmmmmmStage1Records_eq : ppmp_node_rmmmmmStage1Records = ppmp_node_rmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmmStage1Area0_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area1_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area2_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area3_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area4_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area5_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area6_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area7_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area8_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area9_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area10_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area11_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area12_checked :
    ppmp_node_rmmmmmStage1.area.checkSlice .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records (144,4) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Area_checked :
    ppmp_node_rmmmmmStage1.area.check .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 4)] ppmp_node_rmmmmmStage1Records_eq (by decide +kernel) ppmp_node_rmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage1Area0_checked, ppmp_node_rmmmmmStage1Area1_checked, ppmp_node_rmmmmmStage1Area2_checked, ppmp_node_rmmmmmStage1Area3_checked, ppmp_node_rmmmmmStage1Area4_checked, ppmp_node_rmmmmmStage1Area5_checked, ppmp_node_rmmmmmStage1Area6_checked, ppmp_node_rmmmmmStage1Area7_checked, ppmp_node_rmmmmmStage1Area8_checked, ppmp_node_rmmmmmStage1Area9_checked, ppmp_node_rmmmmmStage1Area10_checked, ppmp_node_rmmmmmStage1Area11_checked, ppmp_node_rmmmmmStage1Area12_checked]

theorem ppmp_node_rmmmmmStage1Factors0_checked :
    (listSlice ppmp_node_rmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Factors1_checked :
    (listSlice ppmp_node_rmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Factors_checked : ppmp_node_rmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmmStage1Factors0_checked, ppmp_node_rmmmmmStage1Factors1_checked]

def ppmp_node_rmmmmmStage1CutData1 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmmStage1CutBox1 : Box := [((mkRat (206369) 500000), (mkRat (192857) 200000)), ((mkRat (99657) 250000), (mkRat (35173) 40000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (17947) 62500), (mkRat (612651) 1000000)), ((mkRat (243837) 500000), (mkRat (816603) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (381519) 1000000), (mkRat (816577) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]
theorem ppmp_node_rmmmmmStage1Cut1_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1CutData1 = some ppmp_node_rmmmmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData2 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmmStage1CutBox2 : Box := [((mkRat (206369) 500000), (mkRat (12053) 12500)), ((mkRat (99657) 250000), (mkRat (35173) 40000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208083) 1000000), (mkRat (788721) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (17947) 62500), (mkRat (153143) 250000)), ((mkRat (487831) 1000000), (mkRat (816577) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (381519) 1000000), (mkRat (816549) 1000000)), ((mkRat (88061) 200000), (mkRat (217721) 250000))]
theorem ppmp_node_rmmmmmStage1Cut2_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox1 ppmp_node_rmmmmmStage1CutData2 = some ppmp_node_rmmmmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData3 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmmStage1CutBox3 : Box := [((mkRat (206369) 500000), (mkRat (12053) 12500)), ((mkRat (99657) 250000), (mkRat (35173) 40000)), ((mkRat (105627) 1000000), (mkRat (2333) 10000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113043) 1000000), (mkRat (511949) 1000000)), ((mkRat (208177) 1000000), (mkRat (788613) 1000000)), ((mkRat (782231) 1000000), 1), ((mkRat (17947) 62500), (mkRat (153143) 250000)), ((mkRat (487831) 1000000), (mkRat (816577) 1000000)), ((mkRat (85137) 125000), 1), ((mkRat (95519) 250000), (mkRat (816549) 1000000)), ((mkRat (440801) 1000000), (mkRat (435429) 500000))]
theorem ppmp_node_rmmmmmStage1Cut3_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox2 ppmp_node_rmmmmmStage1CutData3 = some ppmp_node_rmmmmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData4 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmmStage1CutBox4 : Box := [((mkRat (206369) 500000), (mkRat (12053) 12500)), ((mkRat (99657) 250000), (mkRat (35173) 40000)), ((mkRat (105627) 1000000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208177) 1000000), (mkRat (788613) 1000000)), ((mkRat (391227) 500000), 1), ((mkRat (17947) 62500), (mkRat (153143) 250000)), ((mkRat (487831) 1000000), (mkRat (816577) 1000000)), ((mkRat (1703) 2500), 1), ((mkRat (95519) 250000), (mkRat (816549) 1000000)), ((mkRat (440801) 1000000), (mkRat (435429) 500000))]
theorem ppmp_node_rmmmmmStage1Cut4_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox3 ppmp_node_rmmmmmStage1CutData4 = some ppmp_node_rmmmmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData5 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmmStage1CutBox5 : Box := [((mkRat (206369) 500000), (mkRat (12053) 12500)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52881) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208177) 1000000), (mkRat (788613) 1000000)), ((mkRat (391227) 500000), 1), ((mkRat (143671) 500000), (mkRat (153143) 250000)), ((mkRat (487831) 1000000), (mkRat (1633) 2000)), ((mkRat (1703) 2500), 1), ((mkRat (95519) 250000), (mkRat (816549) 1000000)), ((mkRat (440801) 1000000), (mkRat (435429) 500000))]
theorem ppmp_node_rmmmmmStage1Cut5_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox4 ppmp_node_rmmmmmStage1CutData5 = some ppmp_node_rmmmmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData6 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmmStage1CutBox6 : Box := [((mkRat (206369) 500000), (mkRat (241049) 250000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52881) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (56331) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208177) 1000000), (mkRat (788613) 1000000)), ((mkRat (391227) 500000), 1), ((mkRat (143671) 500000), (mkRat (612531) 1000000)), ((mkRat (7624) 15625), (mkRat (1633) 2000)), ((mkRat (1703) 2500), 1), ((mkRat (95519) 250000), (mkRat (163297) 200000)), ((mkRat (440801) 1000000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut6_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox5 ppmp_node_rmmmmmStage1CutData6 = some ppmp_node_rmmmmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData7 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmmStage1CutBox7 : Box := [((mkRat (206369) 500000), (mkRat (241049) 250000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52881) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225207) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (2603) 12500), (mkRat (788537) 1000000)), ((mkRat (391227) 500000), 1), ((mkRat (143671) 500000), (mkRat (612531) 1000000)), ((mkRat (7624) 15625), (mkRat (1633) 2000)), ((mkRat (1703) 2500), 1), ((mkRat (382133) 1000000), (mkRat (163297) 200000)), ((mkRat (110243) 250000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut7_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox6 ppmp_node_rmmmmmStage1CutData7 = some ppmp_node_rmmmmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData8 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmmStage1CutBox8 : Box := [((mkRat (412953) 1000000), (mkRat (241049) 250000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225207) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (2603) 12500), (mkRat (788537) 1000000)), ((mkRat (391257) 500000), 1), ((mkRat (57479) 200000), (mkRat (612531) 1000000)), ((mkRat (7624) 15625), (mkRat (1633) 2000)), ((mkRat (681377) 1000000), 1), ((mkRat (382133) 1000000), (mkRat (163297) 200000)), ((mkRat (110243) 250000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut8_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox7 ppmp_node_rmmmmmStage1CutData8 = some ppmp_node_rmmmmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData9 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmmStage1CutBox9 : Box := [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225207) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (2603) 12500), (mkRat (788537) 1000000)), ((mkRat (391257) 500000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (681377) 1000000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (110243) 250000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut9_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox8 ppmp_node_rmmmmmStage1CutData9 = some ppmp_node_rmmmmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData10 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmmStage1CutBox10 : Box := [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (391257) 500000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut10_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox9 ppmp_node_rmmmmmStage1CutData10 = some ppmp_node_rmmmmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmmStage1CutData11 : List Cut := (ppmp_node_rmmmmmStage1.coordinate.updates.drop 50).take 1
def ppmp_node_rmmmmmStage1CutBox11 : Box := [((mkRat (412953) 1000000), (mkRat (964071) 1000000)), ((mkRat (99701) 250000), (mkRat (439597) 500000)), ((mkRat (52889) 500000), (mkRat (233197) 1000000)), ((mkRat (24111) 250000), (mkRat (225193) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (113077) 1000000), (mkRat (510573) 1000000)), ((mkRat (208269) 1000000), (mkRat (394213) 500000)), ((mkRat (195631) 250000), 1), ((mkRat (57479) 200000), (mkRat (612519) 1000000)), ((mkRat (97593) 200000), (mkRat (816479) 1000000)), ((mkRat (170351) 250000), 1), ((mkRat (382133) 1000000), (mkRat (32659) 40000)), ((mkRat (220497) 500000), (mkRat (217711) 250000))]
theorem ppmp_node_rmmmmmStage1Cut11_checked : fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1CutBox10 ppmp_node_rmmmmmStage1CutData11 = some ppmp_node_rmmmmmStage1CutBox11 := by
  decide +kernel

theorem ppmp_node_rmmmmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1.coordinate.updates = some ppmp_node_rmmmmmStage1.coordinate.final := by
  let chunks := ppmp_node_rmmmmmStage1CutData1 ++ (ppmp_node_rmmmmmStage1CutData2 ++ (ppmp_node_rmmmmmStage1CutData3 ++ (ppmp_node_rmmmmmStage1CutData4 ++ (ppmp_node_rmmmmmStage1CutData5 ++ (ppmp_node_rmmmmmStage1CutData6 ++ (ppmp_node_rmmmmmStage1CutData7 ++ (ppmp_node_rmmmmmStage1CutData8 ++ (ppmp_node_rmmmmmStage1CutData9 ++ (ppmp_node_rmmmmmStage1CutData10 ++ (ppmp_node_rmmmmmStage1CutData11))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmmStage1CutBox11 = ppmp_node_rmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1Input updates = some ppmp_node_rmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmmStage1Cut10_checked (ppmp_node_rmmmmmStage1Cut11_checked))))))))))))

theorem ppmp_node_rmmmmmStage1Coordinate_checked :
    ppmp_node_rmmmmmStage1.coordinate.check .ppmp ppmp_node_rmmmmmStage1Input ppmp_node_rmmmmmStage1Facts3 ppmp_node_rmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmmStage1Factors_checked ppmp_node_rmmmmmStage1Cuts_checked

theorem ppmp_node_rmmmmmStage1_checked : ppmp_node_rmmmmmStage1.check .ppmp ppmp_node_rmmmmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmmStage1Signs_checked ppmp_node_rmmmmmStage1Area_checked (ppmp_node_rmmmmmStage1Records_eq ▸ ppmp_node_rmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
