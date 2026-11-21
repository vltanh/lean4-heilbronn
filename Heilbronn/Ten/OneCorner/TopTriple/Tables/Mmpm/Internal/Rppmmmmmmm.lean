module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rppmmmmmmm in the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1172237133) 25000000000)),
    .box (0, 3, 8) true ((mkRat (-192779951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-475443039247) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-27847559177) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-119904071473) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-25562609359) 125000000000)),
    .box (0, 8, 9) true ((mkRat (68966182711) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-32619262083) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-30538469017) 250000000000)),
    .box (1, 3, 8) true ((mkRat (3390463509) 40000000000)),
    .box (1, 3, 9) true ((mkRat (1602431879) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-23639484523) 500000000000)),
    .box (1, 6, 9) true ((mkRat (6527023959) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-5994046721) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-568280491) 25000000000)),
    .box (2, 4, 9) false ((mkRat (3595254483) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-2448787711) 125000000000)),
    .box (3, 6, 8) false ((mkRat (18184367003) 200000000000)),
    .support ⟨(1, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(3, 6, 8), [], 4, ((4, 6, 8), true)⟩ 7 4 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 9), [], 4, ((4, 6, 9), true)⟩ 7 4 true,
    .capacity ⟨(2, 4, 9), [6], 8, ((2, 8, 9), true)⟩ false ((mkRat (27430111119) 50000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (171869548347) 1000000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (71244612681) 500000000000))),
    (.floor (0, 1, 7) false, ((mkRat (368508885213) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (52831798587) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (410277) 1000000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 9) true, ((mkRat (475443039247) 1000000000000))),
    (.floor (0, 4, 6) false, ((mkRat (27847559177) 125000000000))),
    (.floor (0, 4, 7) false, ((mkRat (657679) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (119904071473) 250000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (73219187117) 125000000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (47390421611) 62500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (24477835619) 40000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (167420776289) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (85542908763) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (155748110281) 250000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 7, 8) false .box, ((mkRat (148645594389) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (53904358121) 100000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (69532153193) 100000000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (27430111119) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (420895190621) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (107057223711) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (54212291237) 100000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (82701389719) 250000000000)))], #[⟨.relation (.fan (2, 4, 9) 6), [61, 29, 33], ⟨areaIndex (4, 6, 9), false, ((mkRat (362603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 7, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (116847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [30, 33, 29, 34, 61], ⟨areaIndex (2, 6, 7), true, ((mkRat (133413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [35, 40, 36, 38, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (34183) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [35, 1, 22, 8, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 25, 39, 22, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (101441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [40, 14, 41, 10, 63], ⟨areaIndex (0, 8, 9), true, ((mkRat (83811) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 11, 33, 8, 67, 45, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (112071) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [18, 73, 33, 4, 19, 15, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (2257) 20000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 73, 33, 14, 31, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (73529) 500000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [70, 25, 41, 21, 40, 22, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (144483) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 31, 42, 6, 73, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (114611) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [3, 77, 25, 8, 17, 71, 62], ⟨areaIndex (0, 1, 9), true, ((mkRat (49031) 250000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [21, 41, 39, 23, 25, 70, 65], ⟨areaIndex (1, 3, 9), true, ((mkRat (47593) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [5, 72, 26, 17, 6, 39, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (151511) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 13, 40, 9, 41, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (26707) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [71, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (5541) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [25, 79, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (95531) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 68, 78], ⟨areaIndex (0, 2, 9), true, ((mkRat (162229) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 8, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 8, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [77, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (128443) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [37, 74, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [33, 18, 75], ⟨areaIndex (1, 2, 9), true, ((mkRat (5977) 20000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 83, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (14841) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 76], ⟨areaIndex (2, 4, 9), true, ((mkRat (166529) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [72, 41, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (287441) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [59], ⟨areaIndex (2, 3, 7), true, ((mkRat (24733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 20, 74, 2, 8, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (58563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 32, 15, 68, 79, 90, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (154217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [46, 32, 15, 68, 88, 92, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (78567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 78, 68, 89, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (14769) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 95, 12, 74, 82, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (56807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [49, 38, 16, 89, 1, 71, 22], ⟨areaIndex (1, 4, 8), true, ((mkRat (50347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [50, 98, 15, 74, 87, 16], ⟨areaIndex (0, 6, 7), true, ((mkRat (25687) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [50, 98, 15, 74, 1, 71, 100], ⟨areaIndex (1, 4, 6), true, ((mkRat (26447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [50, 98, 15, 74, 84, 21, 91], ⟨areaIndex (1, 6, 7), true, ((mkRat (373651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 98, 15, 74, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (54539) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [55, 81, 25, 90, 44, 5, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (51053) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 104, 69, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (11029) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 81, 92, 0, 1, 84], ⟨areaIndex (0, 1, 9), true, ((mkRat (209101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 81, 92, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (320129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 81, 92, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (47461) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 97, 33, 29, 6, 85], ⟨areaIndex (0, 2, 6), true, ((mkRat (124553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [61, 97, 33, 29, 30, 81], ⟨areaIndex (2, 6, 7), true, ((mkRat (35833) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [61, 97, 33, 29, 94, 35, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (246681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 3, 4, false⟩, [62, 93, 38, 70, 62], ⟨areaIndex (3, 4, 8), false, ((mkRat (210443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [109, 43, 40, 38, 8, 86, 108], ⟨areaIndex (0, 4, 8), true, ((mkRat (65679) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [109, 43, 40, 38, 21, 80], ⟨areaIndex (1, 3, 8), true, ((mkRat (173293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [109, 43, 40, 38, 20, 103, 96], ⟨areaIndex (1, 6, 8), true, ((mkRat (159989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [109, 43, 40, 38, 27, 111, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (51431) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [109, 43, 40, 38, 35, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (164301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 6, false⟩, [65, 43, 41, 72, 106, 101, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (16303) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [65, 43, 41, 72, 71, 21, 115], ⟨areaIndex (1, 3, 9), true, ((mkRat (51829) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [65, 43, 41, 72, 102, 103, 116], ⟨areaIndex (1, 6, 9), true, ((mkRat (161881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [65, 43, 41, 72, 35, 118], ⟨areaIndex (3, 4, 9), true, ((mkRat (149797) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 2, 9) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (36467265889) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (130369139059) 250000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (20164) 15625)⟩, [39, 58], ⟨areaIndex (2, 7, 9), true, ((mkRat (8123) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (167420776289) 200000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (25562609359) 125000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (51847911297) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1402899306791) 1000000000000)⟩, [8, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (263927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 107, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (395101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 110, 119], ⟨areaIndex (0, 2, 9), true, ((mkRat (347977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [98, 74, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (323223) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 121], ⟨areaIndex (1, 2, 9), true, ((mkRat (347881) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 33, 97], ⟨areaIndex (2, 4, 9), true, ((mkRat (171567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 126, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (6427) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [30, 33, 29, 123, 61], ⟨areaIndex (2, 6, 7), true, ((mkRat (36297) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [122, 127, 40, 8, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (167377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [35, 20, 112, 71, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (118777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 120, 40, 21, 109], ⟨areaIndex (1, 3, 8), true, ((mkRat (186769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [129, 86, 72, 6, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (82103) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [132, 135, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (83743) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 124, 33, 8, 67, 45, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (30239) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 82, 33, 114, 129, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (11269) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 129, 99, 6, 82, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (148653) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [125, 136, 25, 8, 17, 71, 62], ⟨areaIndex (0, 1, 9), true, ((mkRat (212261) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 86, 40, 87, 41, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (280979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [25, 140, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (398261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 130, 139], ⟨areaIndex (0, 2, 9), true, ((mkRat (370193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [98, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (83027) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 138], ⟨areaIndex (2, 4, 9), true, ((mkRat (11447) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 117, 15, 130, 140, 128, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (166271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 139, 130, 144, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (61163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 133, 106, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (4623) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 91, 134, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (608247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 145, 0, 1, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (113191) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 145, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (347459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 145, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (444953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 138, 33, 29, 6, 143], ⟨areaIndex (0, 2, 6), true, ((mkRat (66153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [152, 43, 40, 38, 8, 86, 151], ⟨areaIndex (0, 4, 8), true, ((mkRat (555021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [152, 43, 40, 38, 21, 120], ⟨areaIndex (1, 3, 8), true, ((mkRat (199217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [152, 43, 40, 38, 27, 131, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (103907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [152, 43, 40, 38, 35, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (180059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [152, 43, 40, 38, 62, 66], ⟨areaIndex (4, 7, 8), false, ((mkRat (535497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [158, 43, 41, 72, 71, 21, 155], ⟨areaIndex (1, 3, 9), true, ((mkRat (53037) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 150, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (206191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 153, 139], ⟨areaIndex (0, 2, 9), true, ((mkRat (373959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [147, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (168141) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 146], ⟨areaIndex (1, 2, 9), true, ((mkRat (352271) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 157, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (132067) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 161, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (26589) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 159, 40, 21, 152], ⟨areaIndex (1, 3, 8), true, ((mkRat (1253) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [157, 151, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (44091) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 154, 145, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (190889) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 145, 148, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (15477) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 165, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (14577) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 165, 169], ⟨areaIndex (0, 2, 9), true, ((mkRat (76143) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 168], ⟨areaIndex (2, 4, 9), true, ((mkRat (376889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 156, 15, 165, 150, 163, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (84827) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 169, 165, 162, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (61419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [149, 174, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (110173) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 91, 166, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (608101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [59, 175, 170, 29, 0, 1, 160], ⟨areaIndex (0, 1, 6), true, ((mkRat (41189) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 175, 170, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (11109) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 172, 0, 1, 160], ⟨areaIndex (0, 1, 9), true, ((mkRat (235903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 172, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (356161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 172, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (435511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 168, 33, 29, 6, 171], ⟨areaIndex (0, 2, 6), true, ((mkRat (13409) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [181, 43, 40, 38, 8, 86, 180], ⟨areaIndex (0, 4, 8), true, ((mkRat (564507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [181, 43, 40, 38, 21, 159], ⟨areaIndex (1, 3, 8), true, ((mkRat (102413) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [181, 43, 40, 38, 27, 170, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (26067) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [181, 43, 40, 38, 35, 167], ⟨areaIndex (3, 4, 8), true, ((mkRat (185859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [164, 43, 41, 72, 71, 21, 184], ⟨areaIndex (1, 3, 9), true, ((mkRat (133797) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 179, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (421903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 182, 169], ⟨areaIndex (0, 2, 9), true, ((mkRat (19093) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [174, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (168397) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 173], ⟨areaIndex (1, 2, 9), true, ((mkRat (177827) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 186, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (130617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 189, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (33571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 187, 40, 21, 181], ⟨areaIndex (1, 3, 8), true, ((mkRat (10267) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [167, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (168069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [186, 180, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (18061) 100000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 183, 172, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (48519) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 172, 148, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (31237) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 193, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (36497) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [195, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (55421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 193, 198], ⟨areaIndex (0, 2, 9), true, ((mkRat (383469) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 200, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (148421) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 197], ⟨areaIndex (2, 4, 9), true, ((mkRat (95019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 20, 137, 177, 8, 195], ⟨areaIndex (3, 4, 6), true, ((mkRat (59391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 185, 15, 193, 179, 191, 200], ⟨areaIndex (1, 6, 9), true, ((mkRat (42993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 198, 193, 190, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (122901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 204, 178, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (14447) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [176, 206, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (55097) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 202, 194, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (304013) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [59, 208, 199, 29, 0, 1, 188], ⟨areaIndex (0, 1, 6), true, ((mkRat (165749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 208, 199, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (69441) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 203, 0, 1, 188], ⟨areaIndex (0, 1, 9), true, ((mkRat (48213) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 203, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (358781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 203, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (108167) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 197, 33, 29, 6, 201], ⟨areaIndex (0, 2, 6), true, ((mkRat (134557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [214, 43, 40, 38, 8, 86, 213], ⟨areaIndex (0, 4, 8), true, ((mkRat (567369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [214, 43, 40, 38, 21, 187], ⟨areaIndex (1, 3, 8), true, ((mkRat (20669) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [214, 43, 40, 38, 27, 199, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (104389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [214, 43, 40, 38, 35, 196], ⟨areaIndex (3, 4, 8), true, ((mkRat (187993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [192, 43, 41, 72, 195, 21, 217], ⟨areaIndex (1, 3, 9), true, ((mkRat (269183) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 212, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (85413) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 215, 198], ⟨areaIndex (0, 2, 9), true, ((mkRat (191871) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [206, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (336857) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 205], ⟨areaIndex (1, 2, 9), true, ((mkRat (89493) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 219, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (260167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 222, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (134603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 220, 40, 21, 214], ⟨areaIndex (1, 3, 8), true, ((mkRat (207031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [196, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (168703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [219, 213, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (7283) 40000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 216, 203, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (48759) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 203, 207, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (39153) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 226, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (3651) 25000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [228, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (27729) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 226, 231], ⟨areaIndex (0, 2, 9), true, ((mkRat (76843) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 233, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (74229) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 230], ⟨areaIndex (2, 4, 9), true, ((mkRat (95259) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 20, 137, 210, 8, 228], ⟨areaIndex (3, 4, 6), true, ((mkRat (59433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 218, 15, 226, 212, 224, 233], ⟨areaIndex (1, 6, 9), true, ((mkRat (34667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 231, 226, 223, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (122909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 237, 211, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (14449) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [209, 239, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (440801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 235, 227, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (151983) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 241, 232, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (11111) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 236, 0, 1, 221], ⟨areaIndex (0, 1, 9), true, ((mkRat (121803) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 236, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (35957) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 236, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (107953) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 230, 33, 29, 6, 234], ⟨areaIndex (0, 2, 6), true, ((mkRat (134683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [246, 43, 40, 38, 8, 86, 245], ⟨areaIndex (0, 4, 8), true, ((mkRat (71029) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [246, 43, 40, 38, 21, 220], ⟨areaIndex (1, 3, 8), true, ((mkRat (103721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [246, 43, 40, 38, 27, 232, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (104423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [246, 43, 40, 38, 35, 229], ⟨areaIndex (3, 4, 8), true, ((mkRat (188681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [225, 43, 41, 72, 228, 21, 249], ⟨areaIndex (1, 3, 9), true, ((mkRat (135071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 244, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (214803) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 247, 231], ⟨areaIndex (0, 2, 9), true, ((mkRat (76859) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [239, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (67373) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 238], ⟨areaIndex (1, 2, 9), true, ((mkRat (71867) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 251, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (259823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 254, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (134697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [35, 20, 112, 228, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (59503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 252, 40, 21, 246], ⟨areaIndex (1, 3, 8), true, ((mkRat (6489) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [229, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (84461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [251, 245, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (182537) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 248, 236, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (97663) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 236, 240, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (627) 4000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 258, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (29211) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [261, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (110941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 258, 264], ⟨areaIndex (0, 2, 9), true, ((mkRat (384447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 266, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (296941) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 263], ⟨areaIndex (2, 4, 9), true, ((mkRat (190663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 250, 15, 258, 244, 256, 266], ⟨areaIndex (1, 6, 9), true, ((mkRat (43507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 33, 264, 258, 255, 28, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (12291) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 259, 243, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (57809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [242, 271, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (17633) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 268, 260, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (6079) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 273, 265, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (138893) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 269, 0, 1, 253], ⟨areaIndex (0, 1, 9), true, ((mkRat (30599) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 269, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (359809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 269, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (431553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 263, 33, 29, 6, 267], ⟨areaIndex (0, 2, 6), true, ((mkRat (67361) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [278, 43, 40, 38, 8, 86, 277], ⟨areaIndex (0, 4, 8), true, ((mkRat (568493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [278, 43, 40, 38, 21, 252], ⟨areaIndex (1, 3, 8), true, ((mkRat (207773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [278, 43, 40, 38, 27, 265, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (104433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [278, 43, 40, 38, 35, 262], ⟨areaIndex (3, 4, 8), true, ((mkRat (94447) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [257, 43, 41, 72, 261, 21, 281], ⟨areaIndex (1, 3, 9), true, ((mkRat (135239) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 276, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (53849) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 279, 264], ⟨areaIndex (0, 2, 9), true, ((mkRat (48059) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [271, 137, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (168433) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 270], ⟨areaIndex (1, 2, 9), true, ((mkRat (90007) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 283, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (519433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 286, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (134727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [35, 20, 112, 261, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (59533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [262, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (16899) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [283, 277, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (4567) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 280, 269, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (195413) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 269, 272, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (39201) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 290, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (7303) 50000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [292, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (110949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 290, 295], ⟨areaIndex (0, 2, 9), true, ((mkRat (384531) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 294], ⟨areaIndex (2, 4, 9), true, ((mkRat (381413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 282, 15, 290, 276, 288, 297], ⟨areaIndex (1, 6, 9), true, ((mkRat (174357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 291, 275, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (11563) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [274, 271, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (440833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [59, 302, 296, 29, 6, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (27779) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 299, 0, 1, 285], ⟨areaIndex (0, 1, 9), true, ((mkRat (15333) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 299, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (8997) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 299, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (17259) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 294, 33, 29, 6, 298], ⟨areaIndex (0, 2, 6), true, ((mkRat (134737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [306, 43, 40, 38, 8, 86, 305], ⟨areaIndex (0, 4, 8), true, ((mkRat (568571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [306, 43, 40, 38, 21, 284], ⟨areaIndex (1, 3, 8), true, ((mkRat (207883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [306, 43, 40, 38, 27, 296, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (26109) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [306, 43, 40, 38, 35, 293], ⟨areaIndex (3, 4, 8), true, ((mkRat (188959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [289, 43, 41, 72, 292, 21, 309], ⟨areaIndex (1, 3, 9), true, ((mkRat (270583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 304, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (13479) 31250))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 307, 295], ⟨areaIndex (0, 2, 9), true, ((mkRat (384541) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 300], ⟨areaIndex (1, 2, 9), true, ((mkRat (360357) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 8), [62, 311, 38], ⟨areaIndex (4, 7, 8), false, ((mkRat (64921) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 314, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (67369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [35, 20, 112, 292, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (23817) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 312, 40, 21, 306], ⟨areaIndex (1, 3, 8), true, ((mkRat (41581) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [293, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (42253) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [311, 305, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (182723) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 308, 299, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (195439) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 299, 301, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (156823) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 317, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (73031) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [320, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (13869) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 317, 323], ⟨areaIndex (0, 2, 9), true, ((mkRat (384561) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 325, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (37119) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 322], ⟨areaIndex (2, 4, 9), true, ((mkRat (381439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 310, 15, 317, 304, 315, 325], ⟨areaIndex (1, 6, 9), true, ((mkRat (43627) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 318, 303, 137, 141, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (115633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 327, 319, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (303943) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 328, 0, 1, 313], ⟨areaIndex (0, 1, 9), true, ((mkRat (122783) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 328, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (179951) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 328, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (107863) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 322, 33, 29, 6, 326], ⟨areaIndex (0, 2, 6), true, ((mkRat (67371) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [334, 43, 40, 38, 8, 86, 333], ⟨areaIndex (0, 4, 8), true, ((mkRat (113719) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [334, 43, 40, 38, 21, 312], ⟨areaIndex (1, 3, 8), true, ((mkRat (207917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [334, 43, 40, 38, 27, 324, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (104437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [334, 43, 40, 38, 35, 321], ⟨areaIndex (3, 4, 8), true, ((mkRat (94489) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [316, 43, 41, 72, 320, 21, 337], ⟨areaIndex (1, 3, 9), true, ((mkRat (270617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 332, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (215783) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 18, 329], ⟨areaIndex (1, 2, 9), true, ((mkRat (90127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [35, 20, 112, 320, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (119091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 340, 40, 21, 334], ⟨areaIndex (1, 3, 8), true, ((mkRat (51981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [321, 1, 24, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (84509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [339, 333, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (11421) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 336, 328, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (195447) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 328, 330, 6, 141, 29, 60], ⟨areaIndex (0, 6, 9), true, ((mkRat (39207) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [86, 33, 72, 335, 17, 29, 54], ⟨areaIndex (2, 6, 7), true, ((mkRat (146063) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [345, 43, 22, 40, 21, 41, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (110953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 335, 348], ⟨areaIndex (0, 2, 9), true, ((mkRat (38457) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [25, 350, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (296953) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [27, 29, 343], ⟨areaIndex (2, 3, 4), true, ((mkRat (305091) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 347], ⟨areaIndex (2, 4, 9), true, ((mkRat (381447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [331, 271, 15, 137, 86, 35, 93], ⟨areaIndex (4, 6, 7), true, ((mkRat (440837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [55, 123, 25, 342, 44, 5, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (816253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [56, 38, 352, 344, 44, 49], ⟨areaIndex (0, 3, 8), false, ((mkRat (121577) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 39, 25, 340, 345, 62], ⟨areaIndex (3, 4, 9), false, ((mkRat (414291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [59, 72, 123, 354, 0, 1, 341], ⟨areaIndex (0, 1, 9), true, ((mkRat (24567) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 354, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (89977) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 354, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (86289) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [61, 347, 33, 29, 6, 351], ⟨areaIndex (0, 2, 6), true, ((mkRat (134743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [361, 43, 40, 38, 8, 86, 360], ⟨areaIndex (0, 4, 8), true, ((mkRat (284301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [361, 43, 40, 38, 35, 346], ⟨areaIndex (3, 4, 8), true, ((mkRat (23623) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [25, 359, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (43167) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 362, 348], ⟨areaIndex (0, 2, 9), true, ((mkRat (384571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [87, 15, 137, 16, 357], ⟨areaIndex (0, 6, 7), true, ((mkRat (130653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 366, 33, 6, 61], ⟨areaIndex (0, 2, 6), true, ((mkRat (16843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [364, 360, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (182739) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 141, 33, 363, 354, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (3909) 20000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [353, 43, 30, 40, 94, 41, 62], ⟨areaIndex (2, 8, 9), true, ((mkRat (2036) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [349, 368, 367], ⟨areaIndex (0, 2, 7), true, ((mkRat (20573) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [338, 368, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (332181) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 370], ⟨areaIndex (2, 4, 9), true, ((mkRat (7629) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [59, 72, 123, 374, 6, 86], ⟨areaIndex (0, 4, 9), true, ((mkRat (359911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [59, 72, 123, 374, 58, 62], ⟨areaIndex (3, 7, 9), false, ((mkRat (215721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [376, 43, 40, 38, 35, 369], ⟨areaIndex (3, 4, 8), true, ((mkRat (94493) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 372 (0, 2, 7) true, [((mkRat (-20573) 50000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 365 (0, 1, 7) false, [((mkRat (-43167) 100000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 368 (0, 2, 6) true, [((mkRat (-16843) 125000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 112 (3, 6, 7) false, [((mkRat (-246681) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 355 (4, 6, 7) true, [((mkRat (-440837) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 377 (3, 4, 8) false, [((mkRat (-594493) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 373 (0, 2, 8) true, [((mkRat (-332181) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 369 (3, 4, 9) false, [((mkRat (-1182739) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 137 (0, 3, 6) true, [((mkRat (-30239) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 374 (2, 4, 9) false, [((mkRat (-7629) 20000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 371 (2, 8, 9) true, [((mkRat (-2036) 15625), []), (1, [1, 11]), (-1, [1, 13]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (1451) 2500), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 287, (mkRat (168433) 500000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 41, (mkRat (93) 1000)⟩, ⟨.record 8, (mkRat (237376797059) 250000000000)⟩, ⟨.record 356, (mkRat (816253) 1000000)⟩, ⟨.record 375, (mkRat (359911) 1000000)⟩, ⟨.record 358, (mkRat (414291) 1000000)⟩⟩, true, ⟨.record 48, (mkRat (197804272609) 200000000000)⟩⟩, [((mkRat (-387457557059) 250000000000), []), ((mkRat (387457557059) 250000000000), [2, 3]), ((mkRat (-387457557059) 250000000000), [2, 12]), ((mkRat (-197804272609) 200000000000), [3, 13]), ((mkRat (197804272609) 200000000000), [12]), ((mkRat (387457557059) 250000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (5999) 10000)), ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 41, (mkRat (93) 1000)⟩, ⟨.record 375, (mkRat (359911) 1000000)⟩, ⟨.record 287, (mkRat (168433) 500000)⟩, ⟨.record 113, (mkRat (210443) 500000)⟩, ⟨.record 8, (mkRat (237376797059) 250000000000)⟩, ⟨.record 53, (mkRat (85542908763) 100000000000)⟩⟩, false, ⟨.record 48, (mkRat (197804272609) 200000000000)⟩⟩, [((mkRat (-778726095303) 500000000000), []), ((mkRat (778726095303) 500000000000), [2, 3]), ((mkRat (-197804272609) 200000000000), [2, 10]), ((mkRat (-778726095303) 500000000000), [3, 11]), ((mkRat (778726095303) 500000000000), [10]), ((mkRat (197804272609) 200000000000), [11])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (20573) 50000))⟩,
    ⟨1, 0, true, ((mkRat (43167) 100000))⟩,
    ⟨2, 7, true, ((mkRat (15643) 100000))⟩,
    ⟨3, 6, false, ((mkRat (723463) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (254631) 500000))⟩,
    ⟨5, 10, true, ((mkRat (635771) 1000000))⟩,
    ⟨5, 11, true, ((mkRat (210933) 500000))⟩,
    ⟨6, 1, true, ((mkRat (244241) 500000))⟩,
    ⟨7, 12, true, ((mkRat (427103) 1000000))⟩,
    ⟨8, 6, true, ((mkRat (192251) 500000))⟩,
    ⟨9, 7, true, ((mkRat (40617) 250000))⟩,
    ⟨10, 12, true, ((mkRat (529443) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (656137) 1000000))⟩,
    ⟨12, 0, true, ((mkRat (244241) 500000))⟩,
    ⟨13, 13, true, ((mkRat (66801) 100000))⟩,
    ⟨14, 10, true, ((mkRat (672439) 1000000))⟩,
    ⟨15, 10, true, ((mkRat (171351) 250000))⟩,
    ⟨15, 11, true, ((mkRat (5371) 12500))⟩],
    [((mkRat (244241) 500000), (mkRat (228639) 250000)), ((mkRat (244241) 500000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (192251) 500000), (mkRat (723463) 1000000)), ((mkRat (40617) 250000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (171351) 250000), (mkRat (895749) 1000000)), ((mkRat (5371) 12500), (mkRat (680027) 1000000)), ((mkRat (529443) 1000000), (mkRat (687233) 1000000)), ((mkRat (66801) 100000), (mkRat (440141) 500000))]⟩⟩

def mmpm_node_rppmmmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (2077148183) 1000000000000)),
    .box (0, 3, 8) true ((mkRat (-225949951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-511705039247) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-33930474869) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-133608821473) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-41752109359) 125000000000)),
    .box (0, 8, 9) true ((mkRat (9480269251) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-13073979391) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-13591921869) 50000000000)),
    .box (1, 3, 8) true ((mkRat (696231527) 50000000000)),
    .box (1, 3, 9) true ((mkRat (-23448445389) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-32490233271) 250000000000)),
    .box (1, 6, 8) true ((mkRat (18249929203) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-9053290611) 250000000000)),
    .box (1, 7, 8) false ((mkRat (-9645269371) 125000000000)),
    .box (2, 4, 8) false ((mkRat (-308618511) 3125000000)),
    .box (2, 4, 9) false ((mkRat (-2379413641) 25000000000)),
    .box (2, 7, 9) true ((mkRat (-6257518001) 100000000000)),
    .box (2, 8, 9) true ((mkRat (10009451881) 125000000000)),
    .box (3, 6, 8) false ((mkRat (37280330057) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (4244993533) 125000000000)),
    .box (4, 6, 8) true ((mkRat (34079587587) 500000000000)),
    .box (4, 6, 9) true ((mkRat (3901843357) 250000000000)),
    .box (6, 7, 9) true ((mkRat (6995261209) 100000000000)),
    .box (6, 8, 9) true ((mkRat (1478057491) 50000000000)),
    .support ⟨(6, 8, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (59653666081) 250000000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (46955576491) 250000000000))),
    (.floor (0, 1, 8) false, ((mkRat (41850939591) 125000000000))),
    (.floor (0, 1, 9) false, ((mkRat (129311687763) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (244241) 500000))),
    (.floor (0, 2, 9) true, ((mkRat (16315543041) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (511705039247) 1000000000000))),
    (.floor (0, 4, 6) false, ((mkRat (33930474869) 125000000000))),
    (.floor (0, 4, 7) false, ((mkRat (657679) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (133608821473) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (41752109359) 125000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (6736815599) 50000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (73219187117) 125000000000))),
    (.cap (0, 2, 9) true .box, ((mkRat (47390421611) 62500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (30301367857) 50000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (164624137301) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (10650701623) 12500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (61930506713) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (2, 3, 7) true .box, ((mkRat (93856396807) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (134059608693) 200000000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (53923967619) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (51847911297) 125000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (83950662699) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (6404073377) 12500000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (29823093287) 100000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [26, 4, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (444623) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [60, 30, 34], ⟨areaIndex (4, 6, 9), false, ((mkRat (8831) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 7, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (140523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [35, 40, 36, 38, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (87183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [35, 1, 24, 8, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [41, 1, 25, 13, 54], ⟨areaIndex (1, 4, 8), true, ((mkRat (4711) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [69, 14, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (17199) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 26, 39, 24, 56], ⟨areaIndex (4, 7, 9), true, ((mkRat (101441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [40, 14, 41, 10, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (94811) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [30, 10, 34, 8, 67, 45, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (15459) 125000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [19, 74, 34, 3, 21, 15, 46], ⟨areaIndex (1, 6, 9), true, ((mkRat (3189) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 74, 34, 13, 32, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (31851) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 32, 42, 6, 74, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (16599) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 9), [9, 34, 39, 68, 17, 28, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (136549) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [23, 41, 39, 71, 26, 69, 64], ⟨areaIndex (1, 3, 9), true, ((mkRat (10447) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [5, 73, 27, 17, 6, 39, 48], ⟨areaIndex (2, 7, 9), true, ((mkRat (173573) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 12, 40, 9, 41, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (26707) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [70, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (5541) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 68, 78], ⟨areaIndex (0, 2, 9), true, ((mkRat (73263) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 8, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 8, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [37, 75, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (38709) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [34, 19, 76], ⟨areaIndex (1, 2, 9), true, ((mkRat (7839) 25000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [26, 83, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (14841) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 77], ⟨areaIndex (2, 4, 9), true, ((mkRat (69051) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [73, 41, 43], ⟨areaIndex (4, 7, 8), true, ((mkRat (287441) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [58], ⟨areaIndex (2, 3, 7), true, ((mkRat (24733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 75, 2, 8, 70], ⟨areaIndex (3, 4, 6), true, ((mkRat (23851) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 33, 15, 68, 4, 88, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (6659) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [46, 33, 15, 68, 14, 90, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (42829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 78, 68, 87, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (4783) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 93, 11, 75, 82, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (113989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [49, 38, 16, 87, 1, 70, 24], ⟨areaIndex (1, 4, 8), true, ((mkRat (50347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [50, 96, 15, 75, 86, 16], ⟨areaIndex (0, 6, 7), true, ((mkRat (13147) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [50, 96, 15, 75, 1, 70, 98], ⟨areaIndex (1, 4, 6), true, ((mkRat (5303) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [50, 96, 15, 75, 66, 23, 89], ⟨areaIndex (1, 6, 7), true, ((mkRat (386933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 96, 15, 75, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (17553) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 102, 79, 30, 0, 1, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (40107) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 102, 79, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (78769) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 95, 34, 30, 6, 84], ⟨areaIndex (0, 2, 6), true, ((mkRat (73711) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [60, 95, 34, 30, 31, 81], ⟨areaIndex (2, 6, 7), true, ((mkRat (74813) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [60, 95, 34, 30, 92, 35, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (248817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [63, 43, 40, 38, 23, 80], ⟨areaIndex (1, 3, 8), true, ((mkRat (100027) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [63, 43, 40, 38, 22, 101, 94], ⟨areaIndex (1, 6, 8), true, ((mkRat (87201) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [63, 43, 40, 38, 28, 106, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (21109) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 72], ⟨areaIndex (3, 4, 8), true, ((mkRat (191867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [63, 43, 40, 38, 61, 65], ⟨areaIndex (4, 7, 8), false, ((mkRat (512321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 6, false⟩, [112, 43, 41, 73, 104, 99, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (17537) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 70, 23, 108], ⟨areaIndex (1, 3, 9), true, ((mkRat (269753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [112, 43, 41, 73, 100, 101, 109], ⟨areaIndex (1, 6, 9), true, ((mkRat (170577) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 9, 0, 2, 3), true, ((mkRat (38) 125), (mkRat (571) 1000), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 2, 9) true), ((mkRat (16315543041) 50000000000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true [8]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 7, 9) true .box), ((mkRat (28372515889) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 3, 9) true .box), ((mkRat (445857733711) 1000000000000))⟩⟩) ⟨areaIndex (3, 7, 9), areaIndex (2, 3, 7), areaIndex (2, 7, 9), (mkRat (1390041) 1000000)⟩, [39, 57], ⟨areaIndex (2, 7, 9), true, ((mkRat (23101) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (164624137301) 200000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (41752109359) 125000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (51847911297) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1416882501731) 1000000000000)⟩, [8, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (534487) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 9, 8, 3), false, ((mkRat (577) 1000), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 9) false), ((mkRat (41752109359) 125000000000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 4, 8) false .box), ((mkRat (10650701623) 12500000000))⟩, ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (420895190621) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 8), areaIndex (0, 4, 8), (mkRat (375419014599) 250000000000)⟩, [8, 50], ⟨areaIndex (0, 4, 8), true, ((mkRat (566317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 105, 113], ⟨areaIndex (0, 2, 9), true, ((mkRat (190359) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [30, 34, 95], ⟨areaIndex (2, 4, 9), true, ((mkRat (89329) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 119, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (74953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [30, 20, 106, 18, 58], ⟨areaIndex (1, 2, 6), true, ((mkRat (9429) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [31, 34, 30, 116, 60], ⟨areaIndex (2, 6, 7), true, ((mkRat (151563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 114, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (213527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [72, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (168413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [120, 85, 73, 6, 58], ⟨areaIndex (0, 4, 9), true, ((mkRat (174451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [111, 126, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (91101) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [30, 117, 34, 8, 67, 45, 60], ⟨areaIndex (0, 3, 6), true, ((mkRat (63801) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 82, 34, 118, 120, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (189047) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 120, 97, 6, 82, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (169699) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 43, 85, 40, 86, 41, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (280979) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [125, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (55441) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 121, 130], ⟨areaIndex (0, 2, 9), true, ((mkRat (82521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [96, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (340177) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [34, 122, 115], ⟨areaIndex (1, 2, 9), true, ((mkRat (357867) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 129], ⟨areaIndex (2, 4, 9), true, ((mkRat (375047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 103, 8, 125], ⟨areaIndex (3, 4, 6), true, ((mkRat (120051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 110, 15, 121, 4, 135, 132], ⟨areaIndex (1, 6, 9), true, ((mkRat (44179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 130, 121, 134, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (30829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 137, 104, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (115817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 139, 15, 128, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (441609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 141, 123, 30, 0, 1, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (100493) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 141, 123, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (316589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [58, 141, 123, 30, 18, 20], ⟨areaIndex (1, 2, 6), true, ((mkRat (4729) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 136, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (181739) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 129, 34, 30, 6, 133], ⟨areaIndex (0, 2, 6), true, ((mkRat (77703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 145], ⟨areaIndex (0, 4, 8), true, ((mkRat (576403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [63, 43, 40, 38, 28, 123, 34], ⟨areaIndex (2, 6, 8), true, ((mkRat (4239) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (19413) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 125, 23, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (272753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 146, 130], ⟨areaIndex (0, 2, 9), true, ((mkRat (83621) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [139, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (171959) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 138], ⟨areaIndex (1, 2, 9), true, ((mkRat (45537) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 151, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (78177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 150, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (13387) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [127, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (84973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [149, 145, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (3729) 20000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 147, 136, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (24459) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 136, 140, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (175421) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [156, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (5553) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 154, 159], ⟨areaIndex (0, 2, 9), true, ((mkRat (16991) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 158], ⟨areaIndex (2, 4, 9), true, ((mkRat (47709) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 142, 8, 156], ⟨areaIndex (3, 4, 6), true, ((mkRat (24053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 154, 4, 153, 160], ⟨areaIndex (1, 6, 9), true, ((mkRat (177963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 159, 154, 152, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (4951) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 163, 143, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (57929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 165, 15, 128, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (441951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 167, 123, 30, 0, 1, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (201041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 167, 123, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (12671) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [58, 73, 116, 162, 0, 1, 66], ⟨areaIndex (0, 1, 9), true, ((mkRat (258839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 162, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (92231) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 158, 34, 30, 6, 161], ⟨areaIndex (0, 2, 6), true, ((mkRat (2461) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 171], ⟨areaIndex (0, 4, 8), true, ((mkRat (144859) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 157], ⟨areaIndex (3, 4, 8), true, ((mkRat (195071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 156, 23, 155], ⟨areaIndex (1, 3, 9), true, ((mkRat (68459) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 170, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (444839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 172, 159], ⟨areaIndex (0, 2, 9), true, ((mkRat (17037) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [165, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (344377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 164], ⟨areaIndex (1, 2, 9), true, ((mkRat (365543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 177, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (157703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 175, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (6701) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [157, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (21323) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [174, 171, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (94049) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 173, 162, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (39441) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 162, 166, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (17637) 100000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [182, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (55567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 180, 185], ⟨areaIndex (0, 2, 9), true, ((mkRat (427073) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 184], ⟨areaIndex (2, 4, 9), true, ((mkRat (76641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 168, 8, 182], ⟨areaIndex (3, 4, 6), true, ((mkRat (60177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 180, 170, 179, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (178249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 185, 180, 178, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (123831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 189, 169, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (927) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 191, 15, 128, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (441993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 193, 123, 30, 0, 1, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (201071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 193, 123, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (158399) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [58, 73, 116, 188, 0, 1, 176], ⟨areaIndex (0, 1, 9), true, ((mkRat (259531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 188, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (74037) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 184, 34, 30, 6, 187], ⟨areaIndex (0, 2, 6), true, ((mkRat (157901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 197], ⟨areaIndex (0, 4, 8), true, ((mkRat (290069) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (48859) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 182, 23, 181], ⟨areaIndex (1, 3, 9), true, ((mkRat (6857) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 196, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (445531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 198, 185], ⟨areaIndex (0, 2, 9), true, ((mkRat (427271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [191, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (344433) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 190], ⟨areaIndex (1, 2, 9), true, ((mkRat (365829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 203, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (31587) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 201, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (21453) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [183, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (10677) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [200, 197, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (37709) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 199, 188, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (4939) 25000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 188, 192, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (44149) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [208, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (111163) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 206, 211], ⟨areaIndex (0, 2, 9), true, ((mkRat (427531) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 210], ⟨areaIndex (2, 4, 9), true, ((mkRat (9589) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 194, 8, 208], ⟨areaIndex (3, 4, 6), true, ((mkRat (120389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 206, 196, 205, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (178439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 211, 206, 204, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (61919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 215, 195, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (115881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 217, 15, 128, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (220999) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 219, 123, 30, 0, 1, 202], ⟨areaIndex (0, 1, 6), true, ((mkRat (201143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 219, 123, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (316801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [58, 73, 116, 214, 0, 1, 202], ⟨areaIndex (0, 1, 9), true, ((mkRat (129983) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 214, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (92619) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 210, 34, 30, 6, 213], ⟨areaIndex (0, 2, 6), true, ((mkRat (7899) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 223], ⟨areaIndex (0, 4, 8), true, ((mkRat (5803) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (39107) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 208, 23, 207], ⟨areaIndex (1, 3, 9), true, ((mkRat (274453) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 222, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (222983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 224, 211], ⟨areaIndex (0, 2, 9), true, ((mkRat (53447) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [217, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (8611) 25000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 216], ⟨areaIndex (1, 2, 9), true, ((mkRat (366019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 229, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (157987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 227, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (214569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [209, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (170899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [226, 223, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (37731) 200000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 225, 214, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (98821) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 214, 218, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (176649) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [234, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (111171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 232, 237], ⟨areaIndex (0, 2, 9), true, ((mkRat (106909) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 236], ⟨areaIndex (2, 4, 9), true, ((mkRat (191821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 220, 8, 234], ⟨areaIndex (3, 4, 6), true, ((mkRat (60199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 232, 222, 231, 238], ⟨areaIndex (1, 6, 9), true, ((mkRat (178553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [47, 34, 237, 232, 230, 29, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (123839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 241, 221, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (115883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [50, 243, 15, 128, 85, 35, 91], ⟨areaIndex (4, 6, 7), true, ((mkRat (441999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [58, 245, 123, 30, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (158401) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [58, 73, 116, 240, 0, 1, 228], ⟨areaIndex (0, 1, 9), true, ((mkRat (32523) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 240, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (23159) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 236, 34, 30, 6, 239], ⟨areaIndex (0, 2, 6), true, ((mkRat (78999) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 248], ⟨areaIndex (0, 4, 8), true, ((mkRat (290169) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 235], ⟨areaIndex (3, 4, 8), true, ((mkRat (195559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 234, 23, 233], ⟨areaIndex (1, 3, 9), true, ((mkRat (137251) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 247, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (55773) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 249, 237], ⟨areaIndex (0, 2, 9), true, ((mkRat (427647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [243, 128, 15], ⟨areaIndex (0, 3, 8), true, ((mkRat (344441) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 242], ⟨areaIndex (1, 2, 9), true, ((mkRat (366133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 254, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (79) 500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 252, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (10729) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [235, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (34183) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [251, 248, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (188681) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 250, 240, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (197661) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 240, 244, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (88331) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [259, 43, 24, 40, 23, 41, 61], ⟨areaIndex (1, 8, 9), true, ((mkRat (111173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 257, 262], ⟨areaIndex (0, 2, 9), true, ((mkRat (213831) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 261], ⟨areaIndex (2, 4, 9), true, ((mkRat (383661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 257, 247, 256, 263], ⟨areaIndex (1, 6, 9), true, ((mkRat (44653) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [58, 245, 123, 30, 0, 1, 253], ⟨areaIndex (0, 1, 6), true, ((mkRat (201211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [58, 73, 116, 265, 0, 1, 253], ⟨areaIndex (0, 1, 9), true, ((mkRat (65071) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 265, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (370559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 261, 34, 30, 6, 264], ⟨areaIndex (0, 2, 6), true, ((mkRat (79001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 269], ⟨areaIndex (0, 4, 8), true, ((mkRat (290173) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [63, 43, 40, 38, 35, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (39113) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 259, 23, 258], ⟨areaIndex (1, 3, 9), true, ((mkRat (137257) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [34, 270, 262], ⟨areaIndex (0, 2, 9), true, ((mkRat (26729) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 266], ⟨areaIndex (1, 2, 9), true, ((mkRat (22887) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [30, 274, 34, 6, 60], ⟨areaIndex (0, 2, 6), true, ((mkRat (158003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 273, 40, 23, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (107291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [260, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (170919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [272, 269, 41, 8, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (188687) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 271, 265, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (98833) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 280], ⟨areaIndex (2, 4, 9), true, ((mkRat (191833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 22, 128, 267, 8, 278], ⟨areaIndex (3, 4, 6), true, ((mkRat (120401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [46, 148, 15, 276, 268, 275, 263], ⟨areaIndex (1, 6, 9), true, ((mkRat (178639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [48, 282, 246, 128, 131, 40, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (28971) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [58, 73, 116, 281, 6, 85], ⟨areaIndex (0, 4, 9), true, ((mkRat (92641) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 4, true⟩, [63, 43, 40, 38, 8, 85, 285], ⟨areaIndex (0, 4, 8), true, ((mkRat (580349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [112, 43, 41, 73, 278, 23, 277], ⟨areaIndex (1, 3, 9), true, ((mkRat (274517) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [34, 144, 283], ⟨areaIndex (1, 2, 9), true, ((mkRat (366219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [279, 1, 25, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (4273) 25000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [30, 131, 34, 286, 281, 15, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (197667) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [15, 281, 284, 6, 131, 30, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (88333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [34, 276, 291], ⟨areaIndex (0, 2, 9), true, ((mkRat (427669) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [30, 34, 290], ⟨areaIndex (2, 4, 9), true, ((mkRat (383667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 0, 3, true⟩, [55, 116, 26, 288, 44, 5, 49], ⟨areaIndex (0, 3, 9), false, ((mkRat (408099) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 3, 4, false⟩, [56, 39, 26, 287, 289, 61], ⟨areaIndex (3, 4, 9), false, ((mkRat (6464) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [60, 290, 34, 30, 6, 292], ⟨areaIndex (0, 2, 6), true, ((mkRat (39501) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [148, 296, 15], ⟨areaIndex (0, 2, 8), true, ((mkRat (356979) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 296 (0, 2, 6) true, [((mkRat (-39501) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 107 (3, 6, 7) false, [((mkRat (-248817) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 245 (4, 6, 7) true, [((mkRat (-441999) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 297 (0, 2, 8) true, [((mkRat (-356979) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 30 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 34 (2, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 13]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 293 (2, 4, 9) false, [((mkRat (-383667) 1000000), []), (-1, [1]), (1, [1, 13]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 8, 9, 4), true, ((mkRat (1467) 2500), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 255, (mkRat (344441) 1000000)⟩, ⟨.record 40, (mkRat (93) 1000)⟩, ⟨.record 41, (mkRat (93) 1000)⟩, ⟨.record 8, (mkRat (237376797059) 250000000000)⟩, ⟨.record 294, (mkRat (408099) 500000)⟩, ⟨.record 285, (mkRat (92641) 250000)⟩, ⟨.record 295, (mkRat (6464) 15625)⟩⟩, true, ⟨.record 48, (mkRat (197804272609) 200000000000)⟩⟩, [((mkRat (-391290187059) 250000000000), []), ((mkRat (391290187059) 250000000000), [2, 3]), ((mkRat (-391290187059) 250000000000), [2, 12]), ((mkRat (-197804272609) 200000000000), [3, 13]), ((mkRat (197804272609) 200000000000), [12]), ((mkRat (391290187059) 250000000000), [13])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 7, true, ((mkRat (183433) 1000000))⟩,
    ⟨1, 6, false, ((mkRat (721069) 1000000))⟩,
    ⟨2, 7, false, ((mkRat (7937) 15625))⟩,
    ⟨3, 1, true, ((mkRat (131237) 250000))⟩,
    ⟨4, 6, true, ((mkRat (6296) 15625))⟩,
    ⟨5, 6, false, ((mkRat (359717) 500000))⟩,
    ⟨6, 12, true, ((mkRat (21441) 40000))⟩,
    ⟨7, 0, true, ((mkRat (131237) 250000))⟩,
    ⟨8, 13, true, ((mkRat (336073) 500000))⟩,
    ⟨9, 10, true, ((mkRat (43399) 62500))⟩,
    ⟨9, 11, true, ((mkRat (435173) 1000000))⟩],
    [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))]⟩⟩

def mmpm_node_rppmmmmmmmStage0Input : Box := [((mkRat (418911) 1000000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))

def mmpm_node_rppmmmmmmmStage0SignData1 : List SignStep := (mmpm_node_rppmmmmmmmStage0.signs.drop 0).take 8
def mmpm_node_rppmmmmmmmStage0Facts1 : List SFact := mmpm_node_rppmmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage0Facts0
theorem mmpm_node_rppmmmmmmmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts0 mmpm_node_rppmmmmmmmStage0SignData1 = some mmpm_node_rppmmmmmmmStage0Facts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0SignData2 : List SignStep := (mmpm_node_rppmmmmmmmStage0.signs.drop 8).take 8
def mmpm_node_rppmmmmmmmStage0Facts2 : List SFact := mmpm_node_rppmmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage0Facts1
theorem mmpm_node_rppmmmmmmmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts1 mmpm_node_rppmmmmmmmStage0SignData2 = some mmpm_node_rppmmmmmmmStage0Facts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0SignData3 : List SignStep := (mmpm_node_rppmmmmmmmStage0.signs.drop 16).take 8
def mmpm_node_rppmmmmmmmStage0Facts3 : List SFact := mmpm_node_rppmmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage0Facts2
theorem mmpm_node_rppmmmmmmmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts2 mmpm_node_rppmmmmmmmStage0SignData3 = some mmpm_node_rppmmmmmmmStage0Facts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0SignData4 : List SignStep := (mmpm_node_rppmmmmmmmStage0.signs.drop 24).take 4
def mmpm_node_rppmmmmmmmStage0Facts4 : List SFact := mmpm_node_rppmmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage0Facts3
theorem mmpm_node_rppmmmmmmmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts3 mmpm_node_rppmmmmmmmStage0SignData4 = some mmpm_node_rppmmmmmmmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts0 mmpm_node_rppmmmmmmmStage0.signs = some mmpm_node_rppmmmmmmmStage0Facts4 := by
  let chunks := mmpm_node_rppmmmmmmmStage0SignData1 ++ (mmpm_node_rppmmmmmmmStage0SignData2 ++ (mmpm_node_rppmmmmmmmStage0SignData3 ++ (mmpm_node_rppmmmmmmmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts0 steps = some mmpm_node_rppmmmmmmmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmmStage0Signs1_checked (replaySigns_compose mmpm_node_rppmmmmmmmStage0Signs2_checked (replaySigns_compose mmpm_node_rppmmmmmmmStage0Signs3_checked (mmpm_node_rppmmmmmmmStage0Signs4_checked))))

theorem mmpm_node_rppmmmmmmmStage0Seeds0_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds1_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds2_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds3_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds4_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds5_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds6_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds7_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds8_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Seeds_checked : mmpm_node_rppmmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage0Seeds0_checked, mmpm_node_rppmmmmmmmStage0Seeds1_checked, mmpm_node_rppmmmmmmmStage0Seeds2_checked, mmpm_node_rppmmmmmmmStage0Seeds3_checked, mmpm_node_rppmmmmmmmStage0Seeds4_checked, mmpm_node_rppmmmmmmmStage0Seeds5_checked, mmpm_node_rppmmmmmmmStage0Seeds6_checked, mmpm_node_rppmmmmmmmStage0Seeds7_checked, mmpm_node_rppmmmmmmmStage0Seeds8_checked]

def mmpm_node_rppmmmmmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (171869548347) 1000000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (71244612681) 500000000000))⟩,
    ⟨17, true, ((mkRat (368508885213) 1000000000000))⟩,
    ⟨18, true, ((mkRat (52831798587) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (410277) 1000000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨39, true, ((mkRat (475443039247) 1000000000000))⟩,
    ⟨46, true, ((mkRat (27847559177) 125000000000))⟩,
    ⟨47, true, ((mkRat (657679) 1000000))⟩,
    ⟨48, true, ((mkRat (119904071473) 250000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨28, false, ((mkRat (73219187117) 125000000000))⟩,
    ⟨29, false, ((mkRat (47390421611) 62500000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨38, false, ((mkRat (24477835619) 40000000000))⟩,
    ⟨39, false, ((mkRat (167420776289) 200000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (85542908763) 100000000000))⟩,
    ⟨49, false, ((mkRat (155748110281) 250000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨178, false, ((mkRat (148645594389) 250000000000))⟩,
    ⟨237, false, ((mkRat (53904358121) 100000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨248, false, ((mkRat (69532153193) 100000000000))⟩,
    ⟨249, false, ((mkRat (27430111119) 50000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨348, false, ((mkRat (420895190621) 1000000000000))⟩,
    ⟨379, false, ((mkRat (107057223711) 200000000000))⟩,
    ⟨478, false, ((mkRat (54212291237) 100000000000))⟩,
    ⟨479, false, ((mkRat (82701389719) 250000000000))⟩,
    ⟨469, false, ((mkRat (362603) 1000000))⟩,
    ⟨26, true, ((mkRat (116847) 1000000))⟩,
    ⟨267, true, ((mkRat (133413) 1000000))⟩,
    ⟨348, true, ((mkRat (34183) 250000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨479, true, ((mkRat (101441) 1000000))⟩,
    ⟨89, true, ((mkRat (83811) 500000))⟩,
    ⟨36, true, ((mkRat (112071) 1000000))⟩,
    ⟨169, true, ((mkRat (2257) 20000))⟩,
    ⟨469, true, ((mkRat (73529) 500000))⟩,
    ⟨349, true, ((mkRat (144483) 1000000))⟩,
    ⟨69, true, ((mkRat (114611) 1000000))⟩,
    ⟨19, true, ((mkRat (49031) 250000))⟩,
    ⟨139, true, ((mkRat (47593) 250000))⟩,
    ⟨279, true, ((mkRat (151511) 1000000))⟩,
    ⟨89, true, ((mkRat (26707) 100000))⟩,
    ⟨189, true, ((mkRat (5541) 50000))⟩,
    ⟨17, true, ((mkRat (95531) 250000))⟩,
    ⟨29, true, ((mkRat (162229) 500000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨49, true, ((mkRat (128443) 500000))⟩,
    ⟨38, true, ((mkRat (298071) 1000000))⟩,
    ⟨129, true, ((mkRat (5977) 20000))⟩,
    ⟨178, true, ((mkRat (14841) 50000))⟩,
    ⟨249, true, ((mkRat (166529) 500000))⟩,
    ⟨478, true, ((mkRat (287441) 1000000))⟩,
    ⟨237, true, ((mkRat (24733) 200000))⟩,
    ⟨346, true, ((mkRat (58563) 500000))⟩,
    ⟨169, true, ((mkRat (154217) 1000000))⟩,
    ⟨469, true, ((mkRat (78567) 500000))⟩,
    ⟨368, true, ((mkRat (14769) 125000))⟩,
    ⟨689, true, ((mkRat (56807) 500000))⟩,
    ⟨148, true, ((mkRat (50347) 500000))⟩,
    ⟨67, true, ((mkRat (25687) 200000))⟩,
    ⟨146, true, ((mkRat (26447) 250000))⟩,
    ⟨167, true, ((mkRat (373651) 1000000))⟩,
    ⟨467, true, ((mkRat (54539) 125000))⟩,
    ⟨39, false, ((mkRat (51053) 62500))⟩,
    ⟨46, true, ((mkRat (11029) 40000))⟩,
    ⟨19, true, ((mkRat (209101) 1000000))⟩,
    ⟨49, true, ((mkRat (320129) 1000000))⟩,
    ⟨379, false, ((mkRat (47461) 100000))⟩,
    ⟨26, true, ((mkRat (124553) 1000000))⟩,
    ⟨267, true, ((mkRat (35833) 250000))⟩,
    ⟨367, true, ((mkRat (246681) 1000000))⟩,
    ⟨348, false, ((mkRat (210443) 500000))⟩,
    ⟨48, true, ((mkRat (65679) 125000))⟩,
    ⟨138, true, ((mkRat (173293) 1000000))⟩,
    ⟨168, true, ((mkRat (159989) 1000000))⟩,
    ⟨268, true, ((mkRat (51431) 500000))⟩,
    ⟨348, true, ((mkRat (164301) 1000000))⟩,
    ⟨69, true, ((mkRat (16303) 125000))⟩,
    ⟨139, true, ((mkRat (51829) 200000))⟩,
    ⟨169, true, ((mkRat (161881) 1000000))⟩,
    ⟨349, true, ((mkRat (149797) 1000000))⟩,
    ⟨279, true, ((mkRat (8123) 50000))⟩,
    ⟨39, true, ((mkRat (263927) 500000))⟩,
    ⟨17, true, ((mkRat (395101) 1000000))⟩,
    ⟨29, true, ((mkRat (347977) 1000000))⟩,
    ⟨38, true, ((mkRat (323223) 1000000))⟩,
    ⟨129, true, ((mkRat (347881) 1000000))⟩,
    ⟨249, true, ((mkRat (171567) 500000))⟩,
    ⟨26, true, ((mkRat (6427) 50000))⟩,
    ⟨267, true, ((mkRat (36297) 250000))⟩,
    ⟨348, true, ((mkRat (167377) 1000000))⟩,
    ⟨346, true, ((mkRat (118777) 1000000))⟩,
    ⟨138, true, ((mkRat (186769) 1000000))⟩,
    ⟨49, true, ((mkRat (82103) 250000))⟩,
    ⟨349, true, ((mkRat (83743) 500000))⟩,
    ⟨36, true, ((mkRat (30239) 250000))⟩,
    ⟨469, true, ((mkRat (11269) 62500))⟩,
    ⟨69, true, ((mkRat (148653) 1000000))⟩,
    ⟨19, true, ((mkRat (212261) 1000000))⟩,
    ⟨89, true, ((mkRat (280979) 1000000))⟩,
    ⟨17, true, ((mkRat (398261) 1000000))⟩,
    ⟨29, true, ((mkRat (370193) 1000000))⟩,
    ⟨38, true, ((mkRat (83027) 250000))⟩,
    ⟨249, true, ((mkRat (11447) 31250))⟩,
    ⟨169, true, ((mkRat (166271) 1000000))⟩,
    ⟨368, true, ((mkRat (61163) 500000))⟩,
    ⟨689, true, ((mkRat (4623) 40000))⟩,
    ⟨38, false, ((mkRat (608247) 1000000))⟩,
    ⟨19, true, ((mkRat (113191) 500000))⟩,
    ⟨49, true, ((mkRat (347459) 1000000))⟩,
    ⟨379, false, ((mkRat (444953) 1000000))⟩,
    ⟨26, true, ((mkRat (66153) 500000))⟩,
    ⟨48, true, ((mkRat (555021) 1000000))⟩,
    ⟨138, true, ((mkRat (199217) 1000000))⟩,
    ⟨268, true, ((mkRat (103907) 1000000))⟩,
    ⟨348, true, ((mkRat (180059) 1000000))⟩,
    ⟨478, false, ((mkRat (535497) 1000000))⟩,
    ⟨139, true, ((mkRat (53037) 200000))⟩,
    ⟨17, true, ((mkRat (206191) 500000))⟩,
    ⟨29, true, ((mkRat (373959) 1000000))⟩,
    ⟨38, true, ((mkRat (168141) 500000))⟩,
    ⟨129, true, ((mkRat (352271) 1000000))⟩,
    ⟨478, false, ((mkRat (132067) 250000))⟩,
    ⟨26, true, ((mkRat (26589) 200000))⟩,
    ⟨138, true, ((mkRat (1253) 6250))⟩,
    ⟨349, true, ((mkRat (44091) 250000))⟩,
    ⟨469, true, ((mkRat (190889) 1000000))⟩,
    ⟨69, true, ((mkRat (15477) 100000))⟩,
    ⟨267, true, ((mkRat (14577) 100000))⟩,
    ⟨29, true, ((mkRat (76143) 200000))⟩,
    ⟨249, true, ((mkRat (376889) 1000000))⟩,
    ⟨169, true, ((mkRat (84827) 500000))⟩,
    ⟨368, true, ((mkRat (61419) 500000))⟩,
    ⟨467, true, ((mkRat (110173) 250000))⟩,
    ⟨38, false, ((mkRat (608101) 1000000))⟩,
    ⟨16, true, ((mkRat (41189) 250000))⟩,
    ⟨46, true, ((mkRat (11109) 40000))⟩,
    ⟨19, true, ((mkRat (235903) 1000000))⟩,
    ⟨49, true, ((mkRat (356161) 1000000))⟩,
    ⟨379, false, ((mkRat (435511) 1000000))⟩,
    ⟨26, true, ((mkRat (13409) 100000))⟩,
    ⟨48, true, ((mkRat (564507) 1000000))⟩,
    ⟨138, true, ((mkRat (102413) 500000))⟩,
    ⟨268, true, ((mkRat (26067) 250000))⟩,
    ⟨348, true, ((mkRat (185859) 1000000))⟩,
    ⟨139, true, ((mkRat (133797) 500000))⟩,
    ⟨17, true, ((mkRat (421903) 1000000))⟩,
    ⟨29, true, ((mkRat (19093) 50000))⟩,
    ⟨38, true, ((mkRat (168397) 500000))⟩,
    ⟨129, true, ((mkRat (177827) 500000))⟩,
    ⟨478, false, ((mkRat (130617) 250000))⟩,
    ⟨26, true, ((mkRat (33571) 250000))⟩,
    ⟨138, true, ((mkRat (10267) 50000))⟩,
    ⟨134, true, ((mkRat (168069) 1000000))⟩,
    ⟨349, true, ((mkRat (18061) 100000))⟩,
    ⟨469, true, ((mkRat (48519) 250000))⟩,
    ⟨69, true, ((mkRat (31237) 200000))⟩,
    ⟨267, true, ((mkRat (36497) 250000))⟩,
    ⟨189, true, ((mkRat (55421) 500000))⟩,
    ⟨29, true, ((mkRat (383469) 1000000))⟩,
    ⟨178, true, ((mkRat (148421) 500000))⟩,
    ⟨249, true, ((mkRat (95019) 250000))⟩,
    ⟨346, true, ((mkRat (59391) 500000))⟩,
    ⟨169, true, ((mkRat (42993) 250000))⟩,
    ⟨368, true, ((mkRat (122901) 1000000))⟩,
    ⟨689, true, ((mkRat (14447) 125000))⟩,
    ⟨467, true, ((mkRat (55097) 125000))⟩,
    ⟨38, false, ((mkRat (304013) 500000))⟩,
    ⟨16, true, ((mkRat (165749) 1000000))⟩,
    ⟨46, true, ((mkRat (69441) 250000))⟩,
    ⟨19, true, ((mkRat (48213) 200000))⟩,
    ⟨49, true, ((mkRat (358781) 1000000))⟩,
    ⟨379, false, ((mkRat (108167) 250000))⟩,
    ⟨26, true, ((mkRat (134557) 1000000))⟩,
    ⟨48, true, ((mkRat (567369) 1000000))⟩,
    ⟨138, true, ((mkRat (20669) 100000))⟩,
    ⟨268, true, ((mkRat (104389) 1000000))⟩,
    ⟨348, true, ((mkRat (187993) 1000000))⟩,
    ⟨139, true, ((mkRat (269183) 1000000))⟩,
    ⟨17, true, ((mkRat (85413) 200000))⟩,
    ⟨29, true, ((mkRat (191871) 500000))⟩,
    ⟨38, true, ((mkRat (336857) 1000000))⟩,
    ⟨129, true, ((mkRat (89493) 250000))⟩,
    ⟨478, false, ((mkRat (260167) 500000))⟩,
    ⟨26, true, ((mkRat (134603) 1000000))⟩,
    ⟨138, true, ((mkRat (207031) 1000000))⟩,
    ⟨134, true, ((mkRat (168703) 1000000))⟩,
    ⟨349, true, ((mkRat (7283) 40000))⟩,
    ⟨469, true, ((mkRat (48759) 250000))⟩,
    ⟨69, true, ((mkRat (39153) 250000))⟩,
    ⟨267, true, ((mkRat (3651) 25000))⟩,
    ⟨189, true, ((mkRat (27729) 250000))⟩,
    ⟨29, true, ((mkRat (76843) 200000))⟩,
    ⟨178, true, ((mkRat (74229) 250000))⟩,
    ⟨249, true, ((mkRat (95259) 250000))⟩,
    ⟨346, true, ((mkRat (59433) 500000))⟩,
    ⟨169, true, ((mkRat (34667) 200000))⟩,
    ⟨368, true, ((mkRat (122909) 1000000))⟩,
    ⟨689, true, ((mkRat (14449) 125000))⟩,
    ⟨467, true, ((mkRat (440801) 1000000))⟩,
    ⟨38, false, ((mkRat (151983) 250000))⟩,
    ⟨46, true, ((mkRat (11111) 40000))⟩,
    ⟨19, true, ((mkRat (121803) 500000))⟩,
    ⟨49, true, ((mkRat (35957) 100000))⟩,
    ⟨379, false, ((mkRat (107953) 250000))⟩,
    ⟨26, true, ((mkRat (134683) 1000000))⟩,
    ⟨48, true, ((mkRat (71029) 125000))⟩,
    ⟨138, true, ((mkRat (103721) 500000))⟩,
    ⟨268, true, ((mkRat (104423) 1000000))⟩,
    ⟨348, true, ((mkRat (188681) 1000000))⟩,
    ⟨139, true, ((mkRat (135071) 500000))⟩,
    ⟨17, true, ((mkRat (214803) 500000))⟩,
    ⟨29, true, ((mkRat (76859) 200000))⟩,
    ⟨38, true, ((mkRat (67373) 200000))⟩,
    ⟨129, true, ((mkRat (71867) 200000))⟩,
    ⟨478, false, ((mkRat (259823) 500000))⟩,
    ⟨26, true, ((mkRat (134697) 1000000))⟩,
    ⟨346, true, ((mkRat (59503) 500000))⟩,
    ⟨138, true, ((mkRat (6489) 31250))⟩,
    ⟨134, true, ((mkRat (84461) 500000))⟩,
    ⟨349, true, ((mkRat (182537) 1000000))⟩,
    ⟨469, true, ((mkRat (97663) 500000))⟩,
    ⟨69, true, ((mkRat (627) 4000))⟩,
    ⟨267, true, ((mkRat (29211) 200000))⟩,
    ⟨189, true, ((mkRat (110941) 1000000))⟩,
    ⟨29, true, ((mkRat (384447) 1000000))⟩,
    ⟨178, true, ((mkRat (296941) 1000000))⟩,
    ⟨249, true, ((mkRat (190663) 500000))⟩,
    ⟨169, true, ((mkRat (43507) 250000))⟩,
    ⟨368, true, ((mkRat (12291) 100000))⟩,
    ⟨689, true, ((mkRat (57809) 500000))⟩,
    ⟨467, true, ((mkRat (17633) 40000))⟩,
    ⟨38, false, ((mkRat (6079) 10000))⟩,
    ⟨46, true, ((mkRat (138893) 500000))⟩,
    ⟨19, true, ((mkRat (30599) 125000))⟩,
    ⟨49, true, ((mkRat (359809) 1000000))⟩,
    ⟨379, false, ((mkRat (431553) 1000000))⟩,
    ⟨26, true, ((mkRat (67361) 500000))⟩,
    ⟨48, true, ((mkRat (568493) 1000000))⟩,
    ⟨138, true, ((mkRat (207773) 1000000))⟩,
    ⟨268, true, ((mkRat (104433) 1000000))⟩,
    ⟨348, true, ((mkRat (94447) 500000))⟩,
    ⟨139, true, ((mkRat (135239) 500000))⟩,
    ⟨17, true, ((mkRat (53849) 125000))⟩,
    ⟨29, true, ((mkRat (48059) 125000))⟩,
    ⟨38, true, ((mkRat (168433) 500000))⟩,
    ⟨129, true, ((mkRat (90007) 250000))⟩,
    ⟨478, false, ((mkRat (519433) 1000000))⟩,
    ⟨26, true, ((mkRat (134727) 1000000))⟩,
    ⟨346, true, ((mkRat (59533) 500000))⟩,
    ⟨134, true, ((mkRat (16899) 100000))⟩,
    ⟨349, true, ((mkRat (4567) 25000))⟩,
    ⟨469, true, ((mkRat (195413) 1000000))⟩,
    ⟨69, true, ((mkRat (39201) 250000))⟩,
    ⟨267, true, ((mkRat (7303) 50000))⟩,
    ⟨189, true, ((mkRat (110949) 1000000))⟩,
    ⟨29, true, ((mkRat (384531) 1000000))⟩,
    ⟨249, true, ((mkRat (381413) 1000000))⟩,
    ⟨169, true, ((mkRat (174357) 1000000))⟩,
    ⟨689, true, ((mkRat (11563) 100000))⟩,
    ⟨467, true, ((mkRat (440833) 1000000))⟩,
    ⟨46, true, ((mkRat (27779) 100000))⟩,
    ⟨19, true, ((mkRat (15333) 62500))⟩,
    ⟨49, true, ((mkRat (8997) 25000))⟩,
    ⟨379, false, ((mkRat (17259) 40000))⟩,
    ⟨26, true, ((mkRat (134737) 1000000))⟩,
    ⟨48, true, ((mkRat (568571) 1000000))⟩,
    ⟨138, true, ((mkRat (207883) 1000000))⟩,
    ⟨268, true, ((mkRat (26109) 250000))⟩,
    ⟨348, true, ((mkRat (188959) 1000000))⟩,
    ⟨139, true, ((mkRat (270583) 1000000))⟩,
    ⟨17, true, ((mkRat (13479) 31250))⟩,
    ⟨29, true, ((mkRat (384541) 1000000))⟩,
    ⟨129, true, ((mkRat (360357) 1000000))⟩,
    ⟨478, false, ((mkRat (64921) 125000))⟩,
    ⟨26, true, ((mkRat (67369) 500000))⟩,
    ⟨346, true, ((mkRat (23817) 200000))⟩,
    ⟨138, true, ((mkRat (41581) 200000))⟩,
    ⟨134, true, ((mkRat (42253) 250000))⟩,
    ⟨349, true, ((mkRat (182723) 1000000))⟩,
    ⟨469, true, ((mkRat (195439) 1000000))⟩,
    ⟨69, true, ((mkRat (156823) 1000000))⟩,
    ⟨267, true, ((mkRat (73031) 500000))⟩,
    ⟨189, true, ((mkRat (13869) 125000))⟩,
    ⟨29, true, ((mkRat (384561) 1000000))⟩,
    ⟨178, true, ((mkRat (37119) 125000))⟩,
    ⟨249, true, ((mkRat (381439) 1000000))⟩,
    ⟨169, true, ((mkRat (43627) 250000))⟩,
    ⟨689, true, ((mkRat (115633) 1000000))⟩,
    ⟨38, false, ((mkRat (303943) 500000))⟩,
    ⟨19, true, ((mkRat (122783) 500000))⟩,
    ⟨49, true, ((mkRat (179951) 500000))⟩,
    ⟨379, false, ((mkRat (107863) 250000))⟩,
    ⟨26, true, ((mkRat (67371) 500000))⟩,
    ⟨48, true, ((mkRat (113719) 200000))⟩,
    ⟨138, true, ((mkRat (207917) 1000000))⟩,
    ⟨268, true, ((mkRat (104437) 1000000))⟩,
    ⟨348, true, ((mkRat (94489) 500000))⟩,
    ⟨139, true, ((mkRat (270617) 1000000))⟩,
    ⟨17, true, ((mkRat (215783) 500000))⟩,
    ⟨129, true, ((mkRat (90127) 250000))⟩,
    ⟨346, true, ((mkRat (119091) 1000000))⟩,
    ⟨138, true, ((mkRat (51981) 250000))⟩,
    ⟨134, true, ((mkRat (84509) 500000))⟩,
    ⟨349, true, ((mkRat (11421) 62500))⟩,
    ⟨469, true, ((mkRat (195447) 1000000))⟩,
    ⟨69, true, ((mkRat (39207) 250000))⟩,
    ⟨267, true, ((mkRat (146063) 1000000))⟩,
    ⟨189, true, ((mkRat (110953) 1000000))⟩,
    ⟨29, true, ((mkRat (38457) 100000))⟩,
    ⟨178, true, ((mkRat (296953) 1000000))⟩,
    ⟨234, true, ((mkRat (305091) 1000000))⟩,
    ⟨249, true, ((mkRat (381447) 1000000))⟩,
    ⟨467, true, ((mkRat (440837) 1000000))⟩,
    ⟨39, false, ((mkRat (816253) 1000000))⟩,
    ⟨38, false, ((mkRat (121577) 200000))⟩,
    ⟨349, false, ((mkRat (414291) 1000000))⟩,
    ⟨19, true, ((mkRat (24567) 100000))⟩,
    ⟨49, true, ((mkRat (89977) 250000))⟩,
    ⟨379, false, ((mkRat (86289) 200000))⟩,
    ⟨26, true, ((mkRat (134743) 1000000))⟩,
    ⟨48, true, ((mkRat (284301) 500000))⟩,
    ⟨348, true, ((mkRat (23623) 125000))⟩,
    ⟨17, true, ((mkRat (43167) 100000))⟩,
    ⟨29, true, ((mkRat (384571) 1000000))⟩,
    ⟨67, true, ((mkRat (130653) 1000000))⟩,
    ⟨26, true, ((mkRat (16843) 125000))⟩,
    ⟨349, true, ((mkRat (182739) 1000000))⟩,
    ⟨469, true, ((mkRat (3909) 20000))⟩,
    ⟨289, true, ((mkRat (2036) 15625))⟩,
    ⟨27, true, ((mkRat (20573) 50000))⟩,
    ⟨28, true, ((mkRat (332181) 1000000))⟩,
    ⟨249, true, ((mkRat (7629) 20000))⟩,
    ⟨49, true, ((mkRat (359911) 1000000))⟩,
    ⟨379, false, ((mkRat (215721) 500000))⟩,
    ⟨348, true, ((mkRat (94493) 500000))⟩]
theorem mmpm_node_rppmmmmmmmStage0Records_eq : mmpm_node_rppmmmmmmmStage0Records = mmpm_node_rppmmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmmStage0Area0_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area1_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area2_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area3_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area4_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area5_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area6_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area7_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area8_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area9_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area10_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area11_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area12_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area13_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area14_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area15_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area16_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area17_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area18_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area19_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area20_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area21_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area22_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area23_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area24_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area25_checked :
    mmpm_node_rppmmmmmmmStage0.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records (300,11) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Area_checked :
    mmpm_node_rppmmmmmmmStage0.area.check .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 11)] mmpm_node_rppmmmmmmmStage0Records_eq (by decide +kernel) mmpm_node_rppmmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage0Area0_checked, mmpm_node_rppmmmmmmmStage0Area1_checked, mmpm_node_rppmmmmmmmStage0Area2_checked, mmpm_node_rppmmmmmmmStage0Area3_checked, mmpm_node_rppmmmmmmmStage0Area4_checked, mmpm_node_rppmmmmmmmStage0Area5_checked, mmpm_node_rppmmmmmmmStage0Area6_checked, mmpm_node_rppmmmmmmmStage0Area7_checked, mmpm_node_rppmmmmmmmStage0Area8_checked, mmpm_node_rppmmmmmmmStage0Area9_checked, mmpm_node_rppmmmmmmmStage0Area10_checked, mmpm_node_rppmmmmmmmStage0Area11_checked, mmpm_node_rppmmmmmmmStage0Area12_checked, mmpm_node_rppmmmmmmmStage0Area13_checked, mmpm_node_rppmmmmmmmStage0Area14_checked, mmpm_node_rppmmmmmmmStage0Area15_checked, mmpm_node_rppmmmmmmmStage0Area16_checked, mmpm_node_rppmmmmmmmStage0Area17_checked, mmpm_node_rppmmmmmmmStage0Area18_checked, mmpm_node_rppmmmmmmmStage0Area19_checked, mmpm_node_rppmmmmmmmStage0Area20_checked, mmpm_node_rppmmmmmmmStage0Area21_checked, mmpm_node_rppmmmmmmmStage0Area22_checked, mmpm_node_rppmmmmmmmStage0Area23_checked, mmpm_node_rppmmmmmmmStage0Area24_checked, mmpm_node_rppmmmmmmmStage0Area25_checked]

theorem mmpm_node_rppmmmmmmmStage0Factors0_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Factors1_checked :
    (listSlice mmpm_node_rppmmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Factors_checked : mmpm_node_rppmmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage0Factors0_checked, mmpm_node_rppmmmmmmmStage0Factors1_checked]

def mmpm_node_rppmmmmmmmStage0CutData1 : List Cut := (mmpm_node_rppmmmmmmmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmmmmmStage0CutBox1 : Box := [((mkRat (43167) 100000), (mkRat (228639) 250000)), ((mkRat (20573) 50000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (723463) 1000000)), ((mkRat (15643) 100000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage0Cut1_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0CutData1 = some mmpm_node_rppmmmmmmmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0CutData2 : List Cut := (mmpm_node_rppmmmmmmmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmmmmmmStage0CutBox2 : Box := [((mkRat (43167) 100000), (mkRat (228639) 250000)), ((mkRat (244241) 500000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (192251) 500000), (mkRat (723463) 1000000)), ((mkRat (15643) 100000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (635771) 1000000), (mkRat (895749) 1000000)), ((mkRat (210933) 500000), (mkRat (680027) 1000000)), ((mkRat (427103) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage0Cut2_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0CutBox1 mmpm_node_rppmmmmmmmStage0CutData2 = some mmpm_node_rppmmmmmmmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0CutData3 : List Cut := (mmpm_node_rppmmmmmmmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rppmmmmmmmStage0CutBox3 : Box := [((mkRat (244241) 500000), (mkRat (228639) 250000)), ((mkRat (244241) 500000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (192251) 500000), (mkRat (723463) 1000000)), ((mkRat (40617) 250000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (656137) 1000000), (mkRat (895749) 1000000)), ((mkRat (210933) 500000), (mkRat (680027) 1000000)), ((mkRat (529443) 1000000), (mkRat (687233) 1000000)), ((mkRat (66801) 100000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage0Cut3_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0CutBox2 mmpm_node_rppmmmmmmmStage0CutData3 = some mmpm_node_rppmmmmmmmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage0CutData4 : List Cut := (mmpm_node_rppmmmmmmmStage0.coordinate.updates.drop 15).take 3
def mmpm_node_rppmmmmmmmStage0CutBox4 : Box := [((mkRat (244241) 500000), (mkRat (228639) 250000)), ((mkRat (244241) 500000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (192251) 500000), (mkRat (723463) 1000000)), ((mkRat (40617) 250000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (171351) 250000), (mkRat (895749) 1000000)), ((mkRat (5371) 12500), (mkRat (680027) 1000000)), ((mkRat (529443) 1000000), (mkRat (687233) 1000000)), ((mkRat (66801) 100000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage0Cut4_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0CutBox3 mmpm_node_rppmmmmmmmStage0CutData4 = some mmpm_node_rppmmmmmmmStage0CutBox4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0.coordinate.updates = some mmpm_node_rppmmmmmmmStage0.coordinate.final := by
  let chunks := mmpm_node_rppmmmmmmmStage0CutData1 ++ (mmpm_node_rppmmmmmmmStage0CutData2 ++ (mmpm_node_rppmmmmmmmStage0CutData3 ++ (mmpm_node_rppmmmmmmmStage0CutData4)))
  have hUpdates : chunks = mmpm_node_rppmmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmmmmmStage0CutBox4 = mmpm_node_rppmmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0Input updates = some mmpm_node_rppmmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmmmmmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rppmmmmmmmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rppmmmmmmmStage0Cut3_checked (mmpm_node_rppmmmmmmmStage0Cut4_checked)))))

theorem mmpm_node_rppmmmmmmmStage0Coordinate_checked :
    mmpm_node_rppmmmmmmmStage0.coordinate.check .mmpm mmpm_node_rppmmmmmmmStage0Input mmpm_node_rppmmmmmmmStage0Facts4 mmpm_node_rppmmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmmmmmStage0Factors_checked mmpm_node_rppmmmmmmmStage0Cuts_checked

theorem mmpm_node_rppmmmmmmmStage0_checked : mmpm_node_rppmmmmmmmStage0.check .mmpm mmpm_node_rppmmmmmmmStage0Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmmmmmStage0Signs_checked mmpm_node_rppmmmmmmmStage0Area_checked (mmpm_node_rppmmmmmmmStage0Records_eq ▸ mmpm_node_rppmmmmmmmStage0Coordinate_checked)

def mmpm_node_rppmmmmmmmStage1Input : Box := [((mkRat (244241) 500000), (mkRat (228639) 250000)), ((mkRat (244241) 500000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (192251) 500000), (mkRat (723463) 1000000)), ((mkRat (40617) 250000), (mkRat (254631) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (171351) 250000), (mkRat (895749) 1000000)), ((mkRat (5371) 12500), (mkRat (680027) 1000000)), ((mkRat (529443) 1000000), (mkRat (687233) 1000000)), ((mkRat (66801) 100000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))

def mmpm_node_rppmmmmmmmStage1SignData1 : List SignStep := (mmpm_node_rppmmmmmmmStage1.signs.drop 0).take 8
def mmpm_node_rppmmmmmmmStage1Facts1 : List SFact := mmpm_node_rppmmmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage1Facts0
theorem mmpm_node_rppmmmmmmmStage1Signs1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts0 mmpm_node_rppmmmmmmmStage1SignData1 = some mmpm_node_rppmmmmmmmStage1Facts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage1SignData2 : List SignStep := (mmpm_node_rppmmmmmmmStage1.signs.drop 8).take 8
def mmpm_node_rppmmmmmmmStage1Facts2 : List SFact := mmpm_node_rppmmmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage1Facts1
theorem mmpm_node_rppmmmmmmmStage1Signs2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts1 mmpm_node_rppmmmmmmmStage1SignData2 = some mmpm_node_rppmmmmmmmStage1Facts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage1SignData3 : List SignStep := (mmpm_node_rppmmmmmmmStage1.signs.drop 16).take 8
def mmpm_node_rppmmmmmmmStage1Facts3 : List SFact := mmpm_node_rppmmmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage1Facts2
theorem mmpm_node_rppmmmmmmmStage1Signs3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts2 mmpm_node_rppmmmmmmmStage1SignData3 = some mmpm_node_rppmmmmmmmStage1Facts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage1SignData4 : List SignStep := (mmpm_node_rppmmmmmmmStage1.signs.drop 24).take 4
def mmpm_node_rppmmmmmmmStage1Facts4 : List SFact := mmpm_node_rppmmmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmStage1Facts3
theorem mmpm_node_rppmmmmmmmStage1Signs4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts3 mmpm_node_rppmmmmmmmStage1SignData4 = some mmpm_node_rppmmmmmmmStage1Facts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Signs_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts0 mmpm_node_rppmmmmmmmStage1.signs = some mmpm_node_rppmmmmmmmStage1Facts4 := by
  let chunks := mmpm_node_rppmmmmmmmStage1SignData1 ++ (mmpm_node_rppmmmmmmmStage1SignData2 ++ (mmpm_node_rppmmmmmmmStage1SignData3 ++ (mmpm_node_rppmmmmmmmStage1SignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts0 steps = some mmpm_node_rppmmmmmmmStage1Facts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmmStage1Signs1_checked (replaySigns_compose mmpm_node_rppmmmmmmmStage1Signs2_checked (replaySigns_compose mmpm_node_rppmmmmmmmStage1Signs3_checked (mmpm_node_rppmmmmmmmStage1Signs4_checked))))

theorem mmpm_node_rppmmmmmmmStage1Seeds0_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds1_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds2_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds3_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds4_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds5_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds6_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds7_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds8_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.area.seeds (64,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Seeds_checked : mmpm_node_rppmmmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage1Seeds0_checked, mmpm_node_rppmmmmmmmStage1Seeds1_checked, mmpm_node_rppmmmmmmmStage1Seeds2_checked, mmpm_node_rppmmmmmmmStage1Seeds3_checked, mmpm_node_rppmmmmmmmStage1Seeds4_checked, mmpm_node_rppmmmmmmmStage1Seeds5_checked, mmpm_node_rppmmmmmmmStage1Seeds6_checked, mmpm_node_rppmmmmmmmStage1Seeds7_checked, mmpm_node_rppmmmmmmmStage1Seeds8_checked]

def mmpm_node_rppmmmmmmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (59653666081) 250000000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (46955576491) 250000000000))⟩,
    ⟨18, true, ((mkRat (41850939591) 125000000000))⟩,
    ⟨19, true, ((mkRat (129311687763) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (244241) 500000))⟩,
    ⟨29, true, ((mkRat (16315543041) 50000000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (511705039247) 1000000000000))⟩,
    ⟨46, true, ((mkRat (33930474869) 125000000000))⟩,
    ⟨47, true, ((mkRat (657679) 1000000))⟩,
    ⟨48, true, ((mkRat (133608821473) 250000000000))⟩,
    ⟨49, true, ((mkRat (41752109359) 125000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (6736815599) 50000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨28, false, ((mkRat (73219187117) 125000000000))⟩,
    ⟨29, false, ((mkRat (47390421611) 62500000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨38, false, ((mkRat (30301367857) 50000000000))⟩,
    ⟨39, false, ((mkRat (164624137301) 200000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (10650701623) 12500000000))⟩,
    ⟨49, false, ((mkRat (61930506713) 100000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨237, false, ((mkRat (93856396807) 200000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨248, false, ((mkRat (134059608693) 200000000000))⟩,
    ⟨249, false, ((mkRat (53923967619) 100000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨349, false, ((mkRat (51847911297) 125000000000))⟩,
    ⟨379, false, ((mkRat (83950662699) 200000000000))⟩,
    ⟨478, false, ((mkRat (6404073377) 12500000000))⟩,
    ⟨479, false, ((mkRat (29823093287) 100000000000))⟩,
    ⟨17, true, ((mkRat (444623) 1000000))⟩,
    ⟨469, false, ((mkRat (8831) 25000))⟩,
    ⟨26, true, ((mkRat (140523) 1000000))⟩,
    ⟨348, true, ((mkRat (87183) 500000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨148, true, ((mkRat (4711) 50000))⟩,
    ⟨349, true, ((mkRat (17199) 100000))⟩,
    ⟨479, true, ((mkRat (101441) 1000000))⟩,
    ⟨89, true, ((mkRat (94811) 500000))⟩,
    ⟨36, true, ((mkRat (15459) 125000))⟩,
    ⟨169, true, ((mkRat (3189) 25000))⟩,
    ⟨469, true, ((mkRat (31851) 200000))⟩,
    ⟨69, true, ((mkRat (16599) 125000))⟩,
    ⟨267, true, ((mkRat (136549) 1000000))⟩,
    ⟨139, true, ((mkRat (10447) 50000))⟩,
    ⟨279, true, ((mkRat (173573) 1000000))⟩,
    ⟨89, true, ((mkRat (26707) 100000))⟩,
    ⟨189, true, ((mkRat (5541) 50000))⟩,
    ⟨29, true, ((mkRat (73263) 200000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨38, true, ((mkRat (38709) 125000))⟩,
    ⟨129, true, ((mkRat (7839) 25000))⟩,
    ⟨178, true, ((mkRat (14841) 50000))⟩,
    ⟨249, true, ((mkRat (69051) 200000))⟩,
    ⟨478, true, ((mkRat (287441) 1000000))⟩,
    ⟨237, true, ((mkRat (24733) 200000))⟩,
    ⟨346, true, ((mkRat (23851) 200000))⟩,
    ⟨169, true, ((mkRat (6659) 40000))⟩,
    ⟨469, true, ((mkRat (42829) 250000))⟩,
    ⟨368, true, ((mkRat (4783) 40000))⟩,
    ⟨689, true, ((mkRat (113989) 1000000))⟩,
    ⟨148, true, ((mkRat (50347) 500000))⟩,
    ⟨67, true, ((mkRat (13147) 100000))⟩,
    ⟨146, true, ((mkRat (5303) 50000))⟩,
    ⟨167, true, ((mkRat (386933) 1000000))⟩,
    ⟨467, true, ((mkRat (17553) 40000))⟩,
    ⟨16, true, ((mkRat (40107) 200000))⟩,
    ⟨46, true, ((mkRat (78769) 250000))⟩,
    ⟨26, true, ((mkRat (73711) 500000))⟩,
    ⟨267, true, ((mkRat (74813) 500000))⟩,
    ⟨367, true, ((mkRat (248817) 1000000))⟩,
    ⟨138, true, ((mkRat (100027) 500000))⟩,
    ⟨168, true, ((mkRat (87201) 500000))⟩,
    ⟨268, true, ((mkRat (21109) 200000))⟩,
    ⟨348, true, ((mkRat (191867) 1000000))⟩,
    ⟨478, false, ((mkRat (512321) 1000000))⟩,
    ⟨69, true, ((mkRat (17537) 125000))⟩,
    ⟨139, true, ((mkRat (269753) 1000000))⟩,
    ⟨169, true, ((mkRat (170577) 1000000))⟩,
    ⟨279, true, ((mkRat (23101) 125000))⟩,
    ⟨39, true, ((mkRat (534487) 1000000))⟩,
    ⟨48, true, ((mkRat (566317) 1000000))⟩,
    ⟨29, true, ((mkRat (190359) 500000))⟩,
    ⟨249, true, ((mkRat (89329) 250000))⟩,
    ⟨26, true, ((mkRat (74953) 500000))⟩,
    ⟨126, true, ((mkRat (9429) 100000))⟩,
    ⟨267, true, ((mkRat (151563) 1000000))⟩,
    ⟨138, true, ((mkRat (213527) 1000000))⟩,
    ⟨134, true, ((mkRat (168413) 1000000))⟩,
    ⟨49, true, ((mkRat (174451) 500000))⟩,
    ⟨349, true, ((mkRat (91101) 500000))⟩,
    ⟨36, true, ((mkRat (63801) 500000))⟩,
    ⟨469, true, ((mkRat (189047) 1000000))⟩,
    ⟨69, true, ((mkRat (169699) 1000000))⟩,
    ⟨89, true, ((mkRat (280979) 1000000))⟩,
    ⟨189, true, ((mkRat (55441) 500000))⟩,
    ⟨29, true, ((mkRat (82521) 200000))⟩,
    ⟨38, true, ((mkRat (340177) 1000000))⟩,
    ⟨129, true, ((mkRat (357867) 1000000))⟩,
    ⟨249, true, ((mkRat (375047) 1000000))⟩,
    ⟨346, true, ((mkRat (120051) 1000000))⟩,
    ⟨169, true, ((mkRat (44179) 250000))⟩,
    ⟨368, true, ((mkRat (30829) 250000))⟩,
    ⟨689, true, ((mkRat (115817) 1000000))⟩,
    ⟨467, true, ((mkRat (441609) 1000000))⟩,
    ⟨16, true, ((mkRat (100493) 500000))⟩,
    ⟨46, true, ((mkRat (316589) 1000000))⟩,
    ⟨126, true, ((mkRat (4729) 50000))⟩,
    ⟨49, true, ((mkRat (181739) 500000))⟩,
    ⟨26, true, ((mkRat (77703) 500000))⟩,
    ⟨48, true, ((mkRat (576403) 1000000))⟩,
    ⟨268, true, ((mkRat (4239) 40000))⟩,
    ⟨348, true, ((mkRat (19413) 100000))⟩,
    ⟨139, true, ((mkRat (272753) 1000000))⟩,
    ⟨29, true, ((mkRat (83621) 200000))⟩,
    ⟨38, true, ((mkRat (171959) 500000))⟩,
    ⟨129, true, ((mkRat (45537) 125000))⟩,
    ⟨26, true, ((mkRat (78177) 500000))⟩,
    ⟨138, true, ((mkRat (13387) 62500))⟩,
    ⟨134, true, ((mkRat (84973) 500000))⟩,
    ⟨349, true, ((mkRat (3729) 20000))⟩,
    ⟨469, true, ((mkRat (24459) 125000))⟩,
    ⟨69, true, ((mkRat (175421) 1000000))⟩,
    ⟨189, true, ((mkRat (5553) 50000))⟩,
    ⟨29, true, ((mkRat (16991) 40000))⟩,
    ⟨249, true, ((mkRat (47709) 125000))⟩,
    ⟨346, true, ((mkRat (24053) 200000))⟩,
    ⟨169, true, ((mkRat (177963) 1000000))⟩,
    ⟨368, true, ((mkRat (4951) 40000))⟩,
    ⟨689, true, ((mkRat (57929) 500000))⟩,
    ⟨467, true, ((mkRat (441951) 1000000))⟩,
    ⟨16, true, ((mkRat (201041) 1000000))⟩,
    ⟨46, true, ((mkRat (12671) 40000))⟩,
    ⟨19, true, ((mkRat (258839) 1000000))⟩,
    ⟨49, true, ((mkRat (92231) 250000))⟩,
    ⟨26, true, ((mkRat (2461) 15625))⟩,
    ⟨48, true, ((mkRat (144859) 250000))⟩,
    ⟨348, true, ((mkRat (195071) 1000000))⟩,
    ⟨139, true, ((mkRat (68459) 250000))⟩,
    ⟨17, true, ((mkRat (444839) 1000000))⟩,
    ⟨29, true, ((mkRat (17037) 40000))⟩,
    ⟨38, true, ((mkRat (344377) 1000000))⟩,
    ⟨129, true, ((mkRat (365543) 1000000))⟩,
    ⟨26, true, ((mkRat (157703) 1000000))⟩,
    ⟨138, true, ((mkRat (6701) 31250))⟩,
    ⟨134, true, ((mkRat (21323) 125000))⟩,
    ⟨349, true, ((mkRat (94049) 500000))⟩,
    ⟨469, true, ((mkRat (39441) 200000))⟩,
    ⟨69, true, ((mkRat (17637) 100000))⟩,
    ⟨189, true, ((mkRat (55567) 500000))⟩,
    ⟨29, true, ((mkRat (427073) 1000000))⟩,
    ⟨249, true, ((mkRat (76641) 200000))⟩,
    ⟨346, true, ((mkRat (60177) 500000))⟩,
    ⟨169, true, ((mkRat (178249) 1000000))⟩,
    ⟨368, true, ((mkRat (123831) 1000000))⟩,
    ⟨689, true, ((mkRat (927) 8000))⟩,
    ⟨467, true, ((mkRat (441993) 1000000))⟩,
    ⟨16, true, ((mkRat (201071) 1000000))⟩,
    ⟨46, true, ((mkRat (158399) 500000))⟩,
    ⟨19, true, ((mkRat (259531) 1000000))⟩,
    ⟨49, true, ((mkRat (74037) 200000))⟩,
    ⟨26, true, ((mkRat (157901) 1000000))⟩,
    ⟨48, true, ((mkRat (290069) 500000))⟩,
    ⟨348, true, ((mkRat (48859) 250000))⟩,
    ⟨139, true, ((mkRat (6857) 25000))⟩,
    ⟨17, true, ((mkRat (445531) 1000000))⟩,
    ⟨29, true, ((mkRat (427271) 1000000))⟩,
    ⟨38, true, ((mkRat (344433) 1000000))⟩,
    ⟨129, true, ((mkRat (365829) 1000000))⟩,
    ⟨26, true, ((mkRat (31587) 200000))⟩,
    ⟨138, true, ((mkRat (21453) 100000))⟩,
    ⟨134, true, ((mkRat (10677) 62500))⟩,
    ⟨349, true, ((mkRat (37709) 200000))⟩,
    ⟨469, true, ((mkRat (4939) 25000))⟩,
    ⟨69, true, ((mkRat (44149) 250000))⟩,
    ⟨189, true, ((mkRat (111163) 1000000))⟩,
    ⟨29, true, ((mkRat (427531) 1000000))⟩,
    ⟨249, true, ((mkRat (9589) 25000))⟩,
    ⟨346, true, ((mkRat (120389) 1000000))⟩,
    ⟨169, true, ((mkRat (178439) 1000000))⟩,
    ⟨368, true, ((mkRat (61919) 500000))⟩,
    ⟨689, true, ((mkRat (115881) 1000000))⟩,
    ⟨467, true, ((mkRat (220999) 500000))⟩,
    ⟨16, true, ((mkRat (201143) 1000000))⟩,
    ⟨46, true, ((mkRat (316801) 1000000))⟩,
    ⟨19, true, ((mkRat (129983) 500000))⟩,
    ⟨49, true, ((mkRat (92619) 250000))⟩,
    ⟨26, true, ((mkRat (7899) 50000))⟩,
    ⟨48, true, ((mkRat (5803) 10000))⟩,
    ⟨348, true, ((mkRat (39107) 200000))⟩,
    ⟨139, true, ((mkRat (274453) 1000000))⟩,
    ⟨17, true, ((mkRat (222983) 500000))⟩,
    ⟨29, true, ((mkRat (53447) 125000))⟩,
    ⟨38, true, ((mkRat (8611) 25000))⟩,
    ⟨129, true, ((mkRat (366019) 1000000))⟩,
    ⟨26, true, ((mkRat (157987) 1000000))⟩,
    ⟨138, true, ((mkRat (214569) 1000000))⟩,
    ⟨134, true, ((mkRat (170899) 1000000))⟩,
    ⟨349, true, ((mkRat (37731) 200000))⟩,
    ⟨469, true, ((mkRat (98821) 500000))⟩,
    ⟨69, true, ((mkRat (176649) 1000000))⟩,
    ⟨189, true, ((mkRat (111171) 1000000))⟩,
    ⟨29, true, ((mkRat (106909) 250000))⟩,
    ⟨249, true, ((mkRat (191821) 500000))⟩,
    ⟨346, true, ((mkRat (60199) 500000))⟩,
    ⟨169, true, ((mkRat (178553) 1000000))⟩,
    ⟨368, true, ((mkRat (123839) 1000000))⟩,
    ⟨689, true, ((mkRat (115883) 1000000))⟩,
    ⟨467, true, ((mkRat (441999) 1000000))⟩,
    ⟨46, true, ((mkRat (158401) 500000))⟩,
    ⟨19, true, ((mkRat (32523) 125000))⟩,
    ⟨49, true, ((mkRat (23159) 62500))⟩,
    ⟨26, true, ((mkRat (78999) 500000))⟩,
    ⟨48, true, ((mkRat (290169) 500000))⟩,
    ⟨348, true, ((mkRat (195559) 1000000))⟩,
    ⟨139, true, ((mkRat (137251) 500000))⟩,
    ⟨17, true, ((mkRat (55773) 125000))⟩,
    ⟨29, true, ((mkRat (427647) 1000000))⟩,
    ⟨38, true, ((mkRat (344441) 1000000))⟩,
    ⟨129, true, ((mkRat (366133) 1000000))⟩,
    ⟨26, true, ((mkRat (79) 500))⟩,
    ⟨138, true, ((mkRat (10729) 50000))⟩,
    ⟨134, true, ((mkRat (34183) 200000))⟩,
    ⟨349, true, ((mkRat (188681) 1000000))⟩,
    ⟨469, true, ((mkRat (197661) 1000000))⟩,
    ⟨69, true, ((mkRat (88331) 500000))⟩,
    ⟨189, true, ((mkRat (111173) 1000000))⟩,
    ⟨29, true, ((mkRat (213831) 500000))⟩,
    ⟨249, true, ((mkRat (383661) 1000000))⟩,
    ⟨169, true, ((mkRat (44653) 250000))⟩,
    ⟨16, true, ((mkRat (201211) 1000000))⟩,
    ⟨19, true, ((mkRat (65071) 250000))⟩,
    ⟨49, true, ((mkRat (370559) 1000000))⟩,
    ⟨26, true, ((mkRat (79001) 500000))⟩,
    ⟨48, true, ((mkRat (290173) 500000))⟩,
    ⟨348, true, ((mkRat (39113) 200000))⟩,
    ⟨139, true, ((mkRat (137257) 500000))⟩,
    ⟨29, true, ((mkRat (26729) 62500))⟩,
    ⟨129, true, ((mkRat (22887) 62500))⟩,
    ⟨26, true, ((mkRat (158003) 1000000))⟩,
    ⟨138, true, ((mkRat (107291) 500000))⟩,
    ⟨134, true, ((mkRat (170919) 1000000))⟩,
    ⟨349, true, ((mkRat (188687) 1000000))⟩,
    ⟨469, true, ((mkRat (98833) 500000))⟩,
    ⟨249, true, ((mkRat (191833) 500000))⟩,
    ⟨346, true, ((mkRat (120401) 1000000))⟩,
    ⟨169, true, ((mkRat (178639) 1000000))⟩,
    ⟨689, true, ((mkRat (28971) 250000))⟩,
    ⟨49, true, ((mkRat (92641) 250000))⟩,
    ⟨48, true, ((mkRat (580349) 1000000))⟩,
    ⟨139, true, ((mkRat (274517) 1000000))⟩,
    ⟨129, true, ((mkRat (366219) 1000000))⟩,
    ⟨134, true, ((mkRat (4273) 25000))⟩,
    ⟨469, true, ((mkRat (197667) 1000000))⟩,
    ⟨69, true, ((mkRat (88333) 500000))⟩,
    ⟨29, true, ((mkRat (427669) 1000000))⟩,
    ⟨249, true, ((mkRat (383667) 1000000))⟩,
    ⟨39, false, ((mkRat (408099) 500000))⟩,
    ⟨349, false, ((mkRat (6464) 15625))⟩,
    ⟨26, true, ((mkRat (39501) 250000))⟩,
    ⟨28, true, ((mkRat (356979) 1000000))⟩]
theorem mmpm_node_rppmmmmmmmStage1Records_eq : mmpm_node_rppmmmmmmmStage1Records = mmpm_node_rppmmmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmmStage1Area0_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area1_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area2_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area3_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area4_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area5_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area6_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area7_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area8_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area9_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area10_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area11_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area12_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area13_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area14_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area15_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area16_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area17_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area18_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area19_checked :
    mmpm_node_rppmmmmmmmStage1.area.checkSlice .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records (228,4) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Area_checked :
    mmpm_node_rppmmmmmmmStage1.area.check .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 4)] mmpm_node_rppmmmmmmmStage1Records_eq (by decide +kernel) mmpm_node_rppmmmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage1Area0_checked, mmpm_node_rppmmmmmmmStage1Area1_checked, mmpm_node_rppmmmmmmmStage1Area2_checked, mmpm_node_rppmmmmmmmStage1Area3_checked, mmpm_node_rppmmmmmmmStage1Area4_checked, mmpm_node_rppmmmmmmmStage1Area5_checked, mmpm_node_rppmmmmmmmStage1Area6_checked, mmpm_node_rppmmmmmmmStage1Area7_checked, mmpm_node_rppmmmmmmmStage1Area8_checked, mmpm_node_rppmmmmmmmStage1Area9_checked, mmpm_node_rppmmmmmmmStage1Area10_checked, mmpm_node_rppmmmmmmmStage1Area11_checked, mmpm_node_rppmmmmmmmStage1Area12_checked, mmpm_node_rppmmmmmmmStage1Area13_checked, mmpm_node_rppmmmmmmmStage1Area14_checked, mmpm_node_rppmmmmmmmStage1Area15_checked, mmpm_node_rppmmmmmmmStage1Area16_checked, mmpm_node_rppmmmmmmmStage1Area17_checked, mmpm_node_rppmmmmmmmStage1Area18_checked, mmpm_node_rppmmmmmmmStage1Area19_checked]

theorem mmpm_node_rppmmmmmmmStage1Factors0_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Factors1_checked :
    (listSlice mmpm_node_rppmmmmmmmStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Factors_checked : mmpm_node_rppmmmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmStage1Factors0_checked, mmpm_node_rppmmmmmmmStage1Factors1_checked]

def mmpm_node_rppmmmmmmmStage1CutData1 : List Cut := (mmpm_node_rppmmmmmmmStage1.coordinate.updates.drop 0).take 5
def mmpm_node_rppmmmmmmmStage1CutBox1 : Box := [((mkRat (244241) 500000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (721069) 1000000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (171351) 250000), (mkRat (895749) 1000000)), ((mkRat (5371) 12500), (mkRat (680027) 1000000)), ((mkRat (529443) 1000000), (mkRat (687233) 1000000)), ((mkRat (66801) 100000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage1Cut1_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1CutData1 = some mmpm_node_rppmmmmmmmStage1CutBox1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage1CutData2 : List Cut := (mmpm_node_rppmmmmmmmStage1.coordinate.updates.drop 5).take 5
def mmpm_node_rppmmmmmmmStage1CutBox2 : Box := [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (5371) 12500), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage1Cut2_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1CutBox1 mmpm_node_rppmmmmmmmStage1CutData2 = some mmpm_node_rppmmmmmmmStage1CutBox2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmStage1CutData3 : List Cut := (mmpm_node_rppmmmmmmmStage1.coordinate.updates.drop 10).take 1
def mmpm_node_rppmmmmmmmStage1CutBox3 : Box := [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))]
theorem mmpm_node_rppmmmmmmmStage1Cut3_checked : fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1CutBox2 mmpm_node_rppmmmmmmmStage1CutData3 = some mmpm_node_rppmmmmmmmStage1CutBox3 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmStage1Cuts_checked :
    fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1.coordinate.updates = some mmpm_node_rppmmmmmmmStage1.coordinate.final := by
  let chunks := mmpm_node_rppmmmmmmmStage1CutData1 ++ (mmpm_node_rppmmmmmmmStage1CutData2 ++ (mmpm_node_rppmmmmmmmStage1CutData3))
  have hUpdates : chunks = mmpm_node_rppmmmmmmmStage1.coordinate.updates := by rfl
  have hFinal : mmpm_node_rppmmmmmmmStage1CutBox3 = mmpm_node_rppmmmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1Input updates = some mmpm_node_rppmmmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rppmmmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rppmmmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rppmmmmmmmStage1Cut1_checked (fastRefineBox_compose mmpm_node_rppmmmmmmmStage1Cut2_checked (mmpm_node_rppmmmmmmmStage1Cut3_checked))))

theorem mmpm_node_rppmmmmmmmStage1Coordinate_checked :
    mmpm_node_rppmmmmmmmStage1.coordinate.check .mmpm mmpm_node_rppmmmmmmmStage1Input mmpm_node_rppmmmmmmmStage1Facts4 mmpm_node_rppmmmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rppmmmmmmmStage1Factors_checked mmpm_node_rppmmmmmmmStage1Cuts_checked

theorem mmpm_node_rppmmmmmmmStage1_checked : mmpm_node_rppmmmmmmmStage1.check .mmpm mmpm_node_rppmmmmmmmStage1Input (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rppmmmmmmmStage1Signs_checked mmpm_node_rppmmmmmmmStage1Area_checked (mmpm_node_rppmmmmmmmStage1Records_eq ▸ mmpm_node_rppmmmmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
