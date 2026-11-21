module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmmmmm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmmmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-9902105803) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-231442951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-515841039247) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-1133488563) 3906250000)),
    .box (0, 4, 8) false ((mkRat (-135853821473) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-42574859359) 125000000000)),
    .box (0, 6, 9) true ((mkRat (244547421) 3125000000)),
    .box (0, 8, 9) true ((mkRat (609567227) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-5553196939) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-14071033151) 50000000000)),
    .box (1, 3, 8) true ((mkRat (28266723) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1007206543) 8000000000)),
    .box (1, 6, 7) true ((mkRat (-39553558271) 250000000000)),
    .box (1, 6, 8) true ((mkRat (6255622743) 100000000000)),
    .box (1, 6, 9) true ((mkRat (-1088583419) 25000000000)),
    .box (1, 7, 8) false ((mkRat (-1434801331) 15625000000)),
    .box (1, 8, 9) true ((mkRat (18285021573) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-27812487493) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-13050369393) 125000000000)),
    .box (2, 7, 9) true ((mkRat (-7614871131) 100000000000)),
    .box (2, 8, 9) true ((mkRat (71214159133) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (23784279) 781250000)),
    .box (3, 6, 9) false ((mkRat (27301385479) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (11458858893) 200000000000)),
    .box (4, 6, 9) true ((mkRat (2144008637) 250000000000)),
    .box (6, 7, 9) true ((mkRat (30804614853) 500000000000)),
    .box (6, 8, 9) true ((mkRat (4535544771) 200000000000)),
    .support ⟨(2, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (17223150169) 62500000000))),
    (.floor (0, 1, 3) false, ((mkRat (131237) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (5695554563) 15625000000))),
    (.floor (0, 1, 9) false, ((mkRat (2813852517) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (131237) 250000))),
    (.floor (0, 2, 7) true, ((mkRat (28889332047) 62500000000))),
    (.floor (0, 2, 9) true, ((mkRat (44105212301) 125000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (515841039247) 1000000000000))),
    (.floor (0, 4, 6) false, ((mkRat (1133488563) 3906250000))),
    (.floor (0, 4, 7) false, ((mkRat (657679) 1000000))),
    (.floor (0, 4, 8) false, ((mkRat (135853821473) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (42574859359) 125000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (34463028221) 250000000000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 9) true, ((mkRat (14071033151) 50000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (24617789769) 31250000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (73219187117) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (6579280487) 8000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (851497563149) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (309442244849) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (27692817749) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (2, 3, 4) true .box, ((mkRat (571318905101) 1000000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (17470121429) 40000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (416983796359) 1000000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (658629908047) 1000000000000))),
    (.cap (2, 4, 9) false .box, ((mkRat (267437019801) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 9) false .box, ((mkRat (51847911297) 125000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (3311055513) 8000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (507391436851) 1000000000000))),
    (.cap (4, 7, 9) false .box, ((mkRat (147257755151) 500000000000)))], #[⟨.relation (.fan (0, 1, 7) 9), [26, 4, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (93477) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [63, 29, 33], ⟨areaIndex (4, 6, 9), false, ((mkRat (2791) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 8, 33, 6, 63], ⟨areaIndex (0, 2, 6), true, ((mkRat (152623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [28, 9, 35, 5, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (91007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 9⟩), [28, 11, 39, 5, 50], ⟨areaIndex (2, 3, 9), true, ((mkRat (46923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 7, 8, 9⟩), [28, 40, 73, 38, 66], ⟨areaIndex (2, 3, 8), true, ((mkRat (52433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [35, 40, 36, 38, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (4421) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [35, 2, 24, 9, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 8, 9⟩), [41, 2, 25, 14, 54], ⟨areaIndex (1, 4, 8), true, ((mkRat (47817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [75, 15, 41, 9, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (4361) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [28, 17, 39, 7, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (34233) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 26, 39, 24, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (101441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [30, 38, 34, 35, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (295553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 8, 9⟩), [34, 39, 79, 38, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (19171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [40, 15, 41, 11, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (7681) 40000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 11, 33, 9, 70, 47, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (127) 1000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 7 8), [30, 16, 81, 71, 34, 12, 62], ⟨areaIndex (0, 6, 7), true, ((mkRat (41491) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [19, 83, 33, 3, 21, 16, 48], ⟨areaIndex (1, 6, 9), true, ((mkRat (66521) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 83, 33, 14, 31, 16, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (80531) 500000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 7 8), [38, 8, 34, 11, 74, 17, 59], ⟨areaIndex (0, 8, 9), true, ((mkRat (103651) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [16, 31, 43, 6, 88, 29, 62], ⟨areaIndex (0, 6, 9), true, ((mkRat (14279) 100000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 9), [10, 33, 39, 71, 17, 27, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (35193) 250000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [23, 41, 39, 77, 26, 75, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (212203) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 42, 35, 16, 13, 37, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (59117) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 2 3 4), [5, 81, 9, 34, 6, 38, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (72031) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 3 4), [5, 80, 72, 17, 6, 39, 49], ⟨areaIndex (2, 7, 9), true, ((mkRat (38371) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 82, 13, 40, 10, 41, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (67613) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [76, 82, 24, 40, 23, 41, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (55709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [72, 47, 49], ⟨areaIndex (0, 2, 4), false, ((mkRat (102613) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [28, 47, 50], ⟨areaIndex (0, 2, 7), false, ((mkRat (51371) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 71, 89], ⟨areaIndex (0, 2, 9), true, ((mkRat (388413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 9, 50], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [35, 9, 52], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [37, 84, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (313) 1000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 50, 93], ⟨areaIndex (0, 3, 8), false, ((mkRat (261951) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [33, 19, 86], ⟨areaIndex (1, 2, 9), true, ((mkRat (159521) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [26, 96, 82], ⟨areaIndex (1, 7, 8), true, ((mkRat (300273) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [74, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (145433) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 87], ⟨areaIndex (2, 4, 9), true, ((mkRat (173531) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 82], ⟨areaIndex (3, 7, 9), true, ((mkRat (56371) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [46, 26, 17, 4, 44, 98], ⟨areaIndex (0, 2, 9), false, ((mkRat (734881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [48, 32, 16, 71, 4, 104, 96], ⟨areaIndex (1, 6, 9), true, ((mkRat (21421) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [48, 32, 16, 71, 15, 107, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (21581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [109, 33, 89, 71, 102, 74, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (61573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 7, 8, true⟩, [109, 33, 89, 71, 93, 34, 82], ⟨areaIndex (6, 7, 8), true, ((mkRat (59143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [50, 38, 93, 102, 2, 76, 24], ⟨areaIndex (1, 4, 8), true, ((mkRat (116837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 2, 3, false⟩, [50, 38, 93, 102, 5, 106], ⟨areaIndex (2, 3, 8), true, ((mkRat (110151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 4, 7, true⟩, [50, 38, 93, 102, 100, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (74207) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [50, 38, 93, 102, 17, 108], ⟨areaIndex (7, 8, 9), true, ((mkRat (12411) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [103, 112, 16, 84, 2, 76, 114], ⟨areaIndex (1, 4, 6), true, ((mkRat (11207) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [103, 112, 16, 84, 69, 23, 105], ⟨areaIndex (1, 6, 7), true, ((mkRat (81889) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [103, 112, 16, 84, 100, 35, 116], ⟨areaIndex (4, 6, 7), true, ((mkRat (58893) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [103, 112, 16, 84, 17, 108, 117], ⟨areaIndex (6, 7, 9), true, ((mkRat (8003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 2, 3, false⟩, [52, 80, 17, 15, 5, 72, 106], ⟨areaIndex (2, 3, 9), true, ((mkRat (12169) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 8, false⟩, [52, 80, 17, 15, 16, 92, 113], ⟨areaIndex (6, 8, 9), true, ((mkRat (58557) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [57, 108, 26, 91, 24, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (50869) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 2, true⟩, [59, 38, 34, 115, 47, 98], ⟨areaIndex (0, 2, 8), false, ((mkRat (102723) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 3, true⟩, [59, 38, 34, 115, 5, 50], ⟨areaIndex (0, 3, 8), false, ((mkRat (2499) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 4, true⟩, [59, 38, 34, 115, 6, 9, 100], ⟨areaIndex (0, 4, 8), true, ((mkRat (133841) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 2, 4, false⟩, [59, 38, 34, 115, 58, 61], ⟨areaIndex (2, 4, 8), false, ((mkRat (637403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 7, 9, false⟩, [59, 38, 34, 115, 94, 108], ⟨areaIndex (7, 8, 9), true, ((mkRat (100869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 4, true⟩, [61, 120, 90, 29, 6, 100], ⟨areaIndex (0, 4, 6), true, ((mkRat (14071) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [61, 120, 90, 29, 18, 20], ⟨areaIndex (1, 2, 6), true, ((mkRat (1869) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [63, 111, 33, 29, 6, 99], ⟨areaIndex (0, 2, 6), true, ((mkRat (19851) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, false⟩, [63, 111, 33, 29, 98, 100, 17], ⟨areaIndex (0, 6, 7), false, ((mkRat (19577) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 3, false⟩, [63, 111, 33, 29, 72, 122], ⟨areaIndex (2, 3, 6), true, ((mkRat (24287) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [63, 111, 33, 29, 30, 94], ⟨areaIndex (2, 6, 7), true, ((mkRat (77013) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [63, 111, 33, 29, 106, 35, 108], ⟨areaIndex (3, 6, 7), true, ((mkRat (44553) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [63, 111, 33, 29, 61, 68], ⟨areaIndex (4, 6, 7), false, ((mkRat (637137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [63, 111, 33, 29, 34, 116, 129], ⟨areaIndex (6, 7, 8), true, ((mkRat (8113) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [66, 129, 40, 38, 23, 91], ⟨areaIndex (1, 3, 8), true, ((mkRat (1629) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 6, false⟩, [66, 129, 40, 38, 22, 119, 110], ⟨areaIndex (1, 6, 8), true, ((mkRat (36343) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 6, true⟩, [66, 129, 40, 38, 134, 135, 33], ⟨areaIndex (2, 6, 8), true, ((mkRat (107723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [66, 129, 40, 38, 64, 68], ⟨areaIndex (4, 7, 8), false, ((mkRat (253693) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 6, false⟩, [142, 129, 41, 124, 130, 85, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (165423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [142, 129, 41, 124, 76, 23, 139], ⟨areaIndex (1, 3, 9), true, ((mkRat (271479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 6, false⟩, [142, 129, 41, 124, 118, 119, 140], ⟨areaIndex (1, 6, 9), true, ((mkRat (180541) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (6579280487) 8000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (42574859359) 125000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (51847911297) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1417593127361) 1000000000000)⟩, [9, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (8359) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [135, 132, 85], ⟨areaIndex (0, 2, 7), true, ((mkRat (520289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [141, 132, 16], ⟨areaIndex (0, 2, 8), true, ((mkRat (359531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 132, 143], ⟨areaIndex (0, 2, 9), true, ((mkRat (417231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [112, 84, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (171573) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 131, 145], ⟨areaIndex (1, 2, 9), true, ((mkRat (366991) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 8), [115, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (296151) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 135, 120], ⟨areaIndex (2, 4, 7), true, ((mkRat (71817) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [29, 33, 111], ⟨areaIndex (2, 4, 9), true, ((mkRat (44831) 125000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [38, 40, 129], ⟨areaIndex (3, 7, 9), true, ((mkRat (286869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [97, 45, 5, 2, 9], ⟨areaIndex (0, 1, 2), false, ((mkRat (390789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [150, 2, 127, 1, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (48433) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 149, 33, 6, 63], ⟨areaIndex (0, 2, 6), true, ((mkRat (163819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [29, 20, 135, 18, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (23871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [152, 9, 35, 5, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (191011) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [78, 2, 25, 9, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (33779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 9⟩), [154, 100, 124, 6, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (22143) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [136, 16, 84, 138, 133], ⟨areaIndex (3, 6, 8), true, ((mkRat (126763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 121, 33, 120, 70], ⟨areaIndex (2, 6, 7), true, ((mkRat (159727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 26, 155, 24, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (102261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [153, 38, 34, 35, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (3007) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [38, 95, 40, 93, 126], ⟨areaIndex (7, 8, 9), true, ((mkRat (1624) 15625))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 146, 33, 9, 70, 47, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (130327) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [152, 16, 38, 158, 34, 168, 133], ⟨areaIndex (2, 3, 8), true, ((mkRat (140209) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [159, 95, 33, 157, 151, 16, 125], ⟨areaIndex (1, 6, 9), true, ((mkRat (186887) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 95, 33, 127, 154, 16, 125], ⟨areaIndex (4, 6, 9), true, ((mkRat (235083) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [138, 6, 93, 29, 16, 153, 128], ⟨areaIndex (0, 6, 7), true, ((mkRat (253729) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [16, 154, 123, 6, 95, 29, 128], ⟨areaIndex (0, 6, 9), true, ((mkRat (2353) 12500))⟩⟩,
    ⟨.relation (.six 2 8 0 3 7 9), [155, 148, 17, 169, 146, 34, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (183343) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [147, 40, 17, 169, 149, 38, 126], ⟨areaIndex (2, 7, 9), true, ((mkRat (200537) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 138, 35, 16, 100, 163, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (310939) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [160, 121, 35, 33, 152, 171, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (203803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 167, 100, 40, 101, 41, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (293937) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [161, 167, 24, 40, 23, 41, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (113243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [152, 47, 50], ⟨areaIndex (0, 2, 7), false, ((mkRat (160957) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 158, 173], ⟨areaIndex (0, 2, 9), true, ((mkRat (445059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [136, 168, 172], ⟨areaIndex (0, 3, 7), true, ((mkRat (2314) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [163, 168, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (35009) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [33, 159, 170], ⟨areaIndex (1, 2, 9), true, ((mkRat (375371) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [169, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (326209) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 141, 176], ⟨areaIndex (2, 4, 8), true, ((mkRat (255831) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 171], ⟨areaIndex (2, 4, 9), true, ((mkRat (421083) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [187, 175, 165], ⟨areaIndex (2, 4, 7), true, ((mkRat (723881) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 167], ⟨areaIndex (3, 7, 9), true, ((mkRat (18121) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [137, 171, 121], ⟨areaIndex (4, 7, 9), false, ((mkRat (137003) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 9, 8, 3, 2) false)) ⟨areaIndex (2, 4, 9), areaIndex (2, 3, 4), areaIndex (3, 4, 9), (mkRat (1023) 1000)⟩, [187, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (185919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [46, 26, 17, 4, 156, 180], ⟨areaIndex (0, 2, 9), false, ((mkRat (180147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [125, 141, 16, 158, 4, 184, 179], ⟨areaIndex (1, 6, 9), true, ((mkRat (195971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [192, 33, 173, 158, 182, 185, 189], ⟨areaIndex (3, 6, 7), true, ((mkRat (357559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [192, 33, 173, 158, 183, 169, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (8657) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, false⟩, [50, 194, 172, 168, 45, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (34577) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [126, 195, 16, 168, 100, 35, 166], ⟨areaIndex (4, 6, 7), true, ((mkRat (495207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [126, 195, 16, 168, 17, 189, 167], ⟨areaIndex (6, 7, 9), true, ((mkRat (8281) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 6, 8, false⟩, [52, 165, 17, 162, 16, 176, 138], ⟨areaIndex (6, 8, 9), true, ((mkRat (8099) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [57, 189, 26, 144, 18, 58, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (6593) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [57, 189, 26, 144, 24, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (102581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 2, true⟩, [59, 38, 34, 169, 47, 180], ⟨areaIndex (0, 2, 8), false, ((mkRat (62971) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 4, true⟩, [59, 38, 34, 169, 6, 9, 100], ⟨areaIndex (0, 4, 8), true, ((mkRat (683901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 4, 7, true⟩, [59, 38, 34, 169, 188, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (75479) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 7, 9, false⟩, [59, 38, 34, 169, 175, 189], ⟨areaIndex (7, 8, 9), true, ((mkRat (52219) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [61, 197, 164, 29, 18, 20], ⟨areaIndex (1, 2, 6), true, ((mkRat (96359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [61, 201, 175, 187, 0, 2, 69], ⟨areaIndex (0, 1, 9), true, ((mkRat (14467) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, true⟩, [61, 201, 175, 187, 6, 100], ⟨areaIndex (0, 4, 9), true, ((mkRat (406107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [61, 201, 175, 187, 59, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (15363) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [200, 171, 33, 29, 6, 181], ⟨areaIndex (0, 2, 6), true, ((mkRat (85517) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [200, 171, 33, 29, 47, 9, 146], ⟨areaIndex (0, 3, 6), true, ((mkRat (5397) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, false⟩, [200, 171, 33, 29, 180, 100, 17], ⟨areaIndex (0, 6, 7), false, ((mkRat (374371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [200, 171, 33, 29, 188, 175], ⟨areaIndex (2, 6, 7), true, ((mkRat (40749) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [200, 171, 33, 29, 186, 174], ⟨areaIndex (2, 6, 8), true, ((mkRat (24509) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [200, 171, 33, 29, 185, 35, 189], ⟨areaIndex (3, 6, 7), true, ((mkRat (377349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [200, 171, 33, 29, 61, 190], ⟨areaIndex (4, 6, 7), false, ((mkRat (7873) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, false⟩, [200, 171, 33, 29, 128, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (396227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 9, false⟩, [200, 171, 33, 29, 200], ⟨areaIndex (4, 6, 9), false, ((mkRat (1067) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [200, 171, 33, 29, 34, 204, 205], ⟨areaIndex (6, 7, 8), true, ((mkRat (131853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [64, 201, 189, 191, 49, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (612947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [209, 205, 40, 38, 23, 144], ⟨areaIndex (1, 3, 8), true, ((mkRat (233781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [209, 205, 40, 38, 35, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (213063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [209, 205, 40, 38, 215, 177], ⟨areaIndex (3, 6, 8), true, ((mkRat (1759) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [209, 205, 40, 38, 64, 190], ⟨areaIndex (4, 7, 8), false, ((mkRat (59951) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 2, 8, false⟩, [216, 198, 201, 171, 186, 214, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (185883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [224, 205, 41, 201, 9, 182, 183], ⟨areaIndex (0, 3, 9), true, ((mkRat (556317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [224, 205, 41, 201, 161, 23, 221], ⟨areaIndex (1, 3, 9), true, ((mkRat (56919) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 207, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (23767) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [213, 210, 172], ⟨areaIndex (0, 2, 7), true, ((mkRat (587759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [214, 210, 16], ⟨areaIndex (0, 2, 8), true, ((mkRat (386579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [202, 214, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (288223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 210, 173], ⟨areaIndex (0, 2, 9), true, ((mkRat (226137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [215, 211, 172], ⟨areaIndex (0, 3, 7), true, ((mkRat (766003) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [223, 211, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (73729) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 206, 193], ⟨areaIndex (1, 2, 9), true, ((mkRat (38533) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 213, 197], ⟨areaIndex (2, 4, 7), true, ((mkRat (751203) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 214, 176], ⟨areaIndex (2, 4, 8), true, ((mkRat (131621) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [38, 40, 205], ⟨areaIndex (3, 7, 9), true, ((mkRat (145219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [234, 2, 203, 1, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (198831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 232, 33, 6, 200], ⟨areaIndex (0, 2, 6), true, ((mkRat (172307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [29, 20, 213, 18, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (4843) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [237, 33, 29, 225, 200], ⟨areaIndex (2, 6, 8), true, ((mkRat (62803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [185, 9, 35, 5, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (413557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [187, 2, 25, 6, 220], ⟨areaIndex (1, 2, 4), true, ((mkRat (143537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [191, 2, 25, 9, 220], ⟨areaIndex (1, 3, 4), true, ((mkRat (172273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [222, 208, 41, 9, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (205321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [215, 16, 211, 219, 212], ⟨areaIndex (3, 6, 8), true, ((mkRat (7063) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [29, 198, 33, 197, 218], ⟨areaIndex (2, 6, 7), true, ((mkRat (170971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [185, 17, 238, 229, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (222143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 26, 238, 24, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (102633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [236, 38, 34, 35, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (153867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 8, 9⟩), [34, 238, 249, 38, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (54573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [251, 16, 203, 219, 217], ⟨areaIndex (0, 7, 8), true, ((mkRat (74953) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 226, 33, 9, 218, 47, 200], ⟨areaIndex (0, 3, 6), true, ((mkRat (2167) 15625))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [185, 16, 38, 240, 34, 254, 212], ⟨areaIndex (2, 3, 8), true, ((mkRat (39573) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [241, 178, 33, 239, 235, 16, 202], ⟨areaIndex (1, 6, 9), true, ((mkRat (100531) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 178, 33, 203, 187, 16, 202], ⟨areaIndex (4, 6, 9), true, ((mkRat (258253) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [228, 187, 26, 6, 17, 244, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (292021) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 7 9), [233, 187, 238, 6, 17, 243, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (1429) 2500))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [219, 6, 253, 29, 16, 236, 128], ⟨areaIndex (0, 6, 7), true, ((mkRat (130969) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 8 9), [16, 187, 199, 6, 178, 29, 128], ⟨areaIndex (0, 6, 9), true, ((mkRat (105523) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 7 9), [238, 230, 17, 255, 259, 34, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (199063) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [229, 40, 17, 255, 232, 38, 126], ⟨areaIndex (2, 7, 9), true, ((mkRat (222977) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 219, 35, 16, 100, 247, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (162457) 500000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [243, 198, 35, 33, 185, 257, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (113313) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 252, 100, 40, 233, 41, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (4749) 15625))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [245, 252, 24, 40, 23, 41, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (57401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [241, 231, 196], ⟨areaIndex (0, 1, 2), false, ((mkRat (148919) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [26, 258, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (478021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [185, 47, 50], ⟨areaIndex (0, 2, 7), false, ((mkRat (774727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 240, 261], ⟨areaIndex (0, 2, 9), true, ((mkRat (476353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [215, 254, 260], ⟨areaIndex (0, 3, 7), true, ((mkRat (31119) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [247, 254, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (93237) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [265, 254, 261], ⟨areaIndex (0, 3, 9), true, ((mkRat (14409) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [33, 241, 256], ⟨areaIndex (1, 2, 9), true, ((mkRat (195461) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [263, 275, 26], ⟨areaIndex (1, 2, 7), true, ((mkRat (706899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [26, 267, 252], ⟨areaIndex (1, 7, 8), true, ((mkRat (79237) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [255, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (86073) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 242, 264], ⟨areaIndex (2, 4, 8), true, ((mkRat (3397) 6250))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 257], ⟨areaIndex (2, 4, 9), true, ((mkRat (444253) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [280, 263, 250], ⟨areaIndex (2, 4, 7), true, ((mkRat (769863) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [61, 280, 263], ⟨areaIndex (4, 7, 9), false, ((mkRat (231083) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 252], ⟨areaIndex (3, 7, 9), true, ((mkRat (147573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [46, 26, 17, 258, 268, 270], ⟨areaIndex (0, 2, 9), false, ((mkRat (346441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 9, true⟩, [202, 242, 16, 240, 258, 275, 267], ⟨areaIndex (1, 6, 9), true, ((mkRat (104981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [284, 33, 261, 240, 273, 255, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (75231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, false⟩, [50, 215, 260, 254, 45, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (266617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 7, true⟩, [126, 286, 16, 254, 269, 23, 277], ⟨areaIndex (1, 6, 7), true, ((mkRat (435597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 4, 7, true⟩, [126, 286, 16, 254, 100, 35, 251], ⟨areaIndex (4, 6, 7), true, ((mkRat (254641) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [126, 286, 16, 254, 17, 283, 252], ⟨areaIndex (6, 7, 9), true, ((mkRat (67547) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [57, 283, 26, 227, 244, 58, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (519507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [57, 283, 26, 227, 24, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (25781) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 2, true⟩, [59, 38, 34, 255, 47, 270], ⟨areaIndex (0, 2, 8), false, ((mkRat (486511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 4, true⟩, [59, 38, 34, 255, 6, 9, 100], ⟨areaIndex (0, 4, 8), true, ((mkRat (346371) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 4, 7, true⟩, [59, 38, 34, 255, 281, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (311707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 7, 9, false⟩, [59, 38, 34, 255, 263, 283], ⟨areaIndex (7, 8, 9), true, ((mkRat (55163) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [61, 289, 248, 29, 244, 276], ⟨areaIndex (1, 2, 6), true, ((mkRat (50251) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [61, 292, 263, 280, 0, 2, 269], ⟨areaIndex (0, 1, 9), true, ((mkRat (304367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [61, 292, 263, 280, 59, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (181593) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [291, 257, 33, 29, 6, 271], ⟨areaIndex (0, 2, 6), true, ((mkRat (11203) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [291, 257, 33, 29, 47, 9, 274], ⟨areaIndex (0, 3, 6), true, ((mkRat (73693) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, false⟩, [291, 257, 33, 29, 270, 100, 17], ⟨areaIndex (0, 6, 7), false, ((mkRat (174251) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [291, 257, 33, 29, 281, 263], ⟨areaIndex (2, 6, 7), true, ((mkRat (88867) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [291, 257, 33, 29, 279, 262], ⟨areaIndex (2, 6, 8), true, ((mkRat (66467) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [291, 257, 33, 29, 278, 35, 283], ⟨areaIndex (3, 6, 7), true, ((mkRat (195489) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, false⟩, [291, 257, 33, 29, 128, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (78509) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 9, false⟩, [291, 257, 33, 29, 291], ⟨areaIndex (4, 6, 9), false, ((mkRat (333507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [291, 257, 33, 29, 34, 295, 296], ⟨areaIndex (6, 7, 8), true, ((mkRat (135253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [64, 292, 283, 246, 49, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (120923) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [299, 296, 40, 38, 1, 269, 298], ⟨areaIndex (0, 1, 8), true, ((mkRat (2599) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [299, 296, 40, 38, 23, 227], ⟨areaIndex (1, 3, 8), true, ((mkRat (125293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [299, 296, 40, 38, 64, 282], ⟨areaIndex (4, 7, 8), false, ((mkRat (450113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [312, 296, 41, 292, 9, 272, 273], ⟨areaIndex (0, 3, 9), true, ((mkRat (597951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [312, 296, 41, 292, 245, 23, 311], ⟨areaIndex (1, 3, 9), true, ((mkRat (298011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 298, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (490367) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [303, 300, 260], ⟨areaIndex (0, 2, 7), true, ((mkRat (15473) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [304, 300, 16], ⟨areaIndex (0, 2, 8), true, ((mkRat (202591) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [293, 304, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (260577) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 300, 261], ⟨areaIndex (0, 2, 9), true, ((mkRat (241647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [305, 301, 260], ⟨areaIndex (0, 3, 7), true, ((mkRat (400151) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [303, 297, 288], ⟨areaIndex (1, 2, 7), true, ((mkRat (713833) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [33, 297, 285], ⟨areaIndex (1, 2, 9), true, ((mkRat (50433) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 303, 289], ⟨areaIndex (2, 4, 7), true, ((mkRat (48751) 62500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 304, 264], ⟨areaIndex (2, 4, 8), true, ((mkRat (8607) 15625))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [38, 40, 296], ⟨areaIndex (3, 7, 9), true, ((mkRat (148163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 260, 301, 100, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (98769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 319, 33, 6, 291], ⟨areaIndex (0, 2, 6), true, ((mkRat (180491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [29, 321, 303, 244, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (1023) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [324, 33, 29, 262, 291], ⟨areaIndex (2, 6, 8), true, ((mkRat (26849) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [278, 9, 35, 5, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (432529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [280, 2, 25, 6, 309], ⟨areaIndex (1, 2, 4), true, ((mkRat (149079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [246, 2, 25, 9, 309], ⟨areaIndex (1, 3, 4), true, ((mkRat (5551) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [305, 16, 301, 308, 302], ⟨areaIndex (3, 6, 8), true, ((mkRat (32307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [278, 17, 325, 316, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (238027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [35, 26, 325, 24, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (103247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [323, 38, 34, 35, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (313869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 8, 9⟩), [34, 325, 334, 38, 59], ⟨areaIndex (7, 8, 9), true, ((mkRat (56891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [336, 16, 294, 308, 306], ⟨areaIndex (0, 7, 8), true, ((mkRat (313047) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 313, 33, 9, 307, 47, 291], ⟨areaIndex (0, 3, 6), true, ((mkRat (151251) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [278, 16, 38, 327, 34, 339, 302], ⟨areaIndex (2, 3, 8), true, ((mkRat (45101) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 6 9), [328, 266, 33, 310, 322, 16, 293], ⟨areaIndex (1, 6, 9), true, ((mkRat (8821) 40000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 266, 33, 294, 280, 16, 293], ⟨areaIndex (4, 6, 9), true, ((mkRat (68861) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [315, 280, 26, 6, 17, 331, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (312287) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 7 9), [320, 280, 325, 6, 17, 330, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (24549) 40000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [308, 6, 338, 29, 16, 323, 128], ⟨areaIndex (0, 6, 7), true, ((mkRat (270873) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 9), [345, 280, 290, 6, 17, 29, 61], ⟨areaIndex (0, 6, 9), true, ((mkRat (22253) 100000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 7), [9, 34, 35, 317, 100, 340, 50], ⟨areaIndex (2, 4, 8), true, ((mkRat (277741) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 7 9), [325, 317, 17, 340, 344, 34, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (21427) 100000))⟩⟩,
    ⟨.relation (.six 2 9 0 4 6 8), [326, 348, 16, 280, 294, 33, 306], ⟨areaIndex (0, 2, 9), true, ((mkRat (485023) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [316, 40, 17, 340, 349, 38, 126], ⟨areaIndex (2, 7, 9), true, ((mkRat (29873) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [50, 306, 9, 308, 35, 16, 100], ⟨areaIndex (3, 6, 8), false, ((mkRat (54943) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 308, 35, 16, 100, 333, 50], ⟨areaIndex (4, 6, 8), true, ((mkRat (13801) 40000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [330, 290, 35, 33, 278, 342, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (121231) 500000))⟩⟩,
    ⟨.relation (.six 6 9 2 4 7 8), [336, 33, 34, 342, 347, 290, 61], ⟨areaIndex (6, 8, 9), true, ((mkRat (72273) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [9, 337, 100, 40, 320, 41, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (313409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [328, 318, 287], ⟨areaIndex (0, 1, 2), false, ((mkRat (691511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [26, 343, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (498287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [278, 47, 50], ⟨areaIndex (0, 2, 7), false, ((mkRat (189161) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [33, 327, 346], ⟨areaIndex (0, 2, 9), true, ((mkRat (496021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [305, 339, 345], ⟨areaIndex (0, 3, 7), true, ((mkRat (406551) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [333, 339, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (202893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 50, 338], ⟨areaIndex (0, 3, 8), false, ((mkRat (498979) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [33, 328, 341], ⟨areaIndex (1, 2, 9), true, ((mkRat (16633) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [350, 363, 26], ⟨areaIndex (1, 2, 7), true, ((mkRat (747809) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [340, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (91601) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [29, 329, 352], ⟨areaIndex (2, 4, 8), true, ((mkRat (57227) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 342], ⟨areaIndex (2, 4, 9), true, ((mkRat (115361) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [367, 350, 335], ⟨areaIndex (2, 4, 7), true, ((mkRat (32147) 40000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [61, 367, 350], ⟨areaIndex (4, 7, 9), false, ((mkRat (39577) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 337], ⟨areaIndex (3, 7, 9), true, ((mkRat (149891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [46, 26, 17, 343, 356, 358], ⟨areaIndex (0, 2, 9), false, ((mkRat (673079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 7, false⟩, [371, 33, 346, 327, 360, 365, 370], ⟨areaIndex (3, 6, 7), true, ((mkRat (196367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [371, 33, 346, 327, 361, 340, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (33023) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 1, false⟩, [50, 372, 345, 339, 45, 46], ⟨areaIndex (0, 1, 6), false, ((mkRat (517687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 7, true⟩, [50, 372, 345, 339, 100, 35], ⟨areaIndex (4, 6, 7), true, ((mkRat (33011) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [362, 373, 16, 339, 17, 370, 337], ⟨areaIndex (6, 7, 9), true, ((mkRat (137839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 2, true⟩, [57, 370, 26, 314, 55, 56], ⟨areaIndex (1, 2, 9), false, ((mkRat (610793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [57, 370, 26, 314, 331, 58, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (51223) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [57, 370, 26, 314, 24, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (103607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 2, true⟩, [59, 38, 34, 340, 47, 358], ⟨areaIndex (0, 2, 8), false, ((mkRat (476129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 4, true⟩, [59, 38, 34, 340, 6, 9, 100], ⟨areaIndex (0, 4, 8), true, ((mkRat (703553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 4, 7, true⟩, [59, 38, 34, 340, 368, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (318907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 7, 9, false⟩, [59, 38, 34, 340, 350, 370], ⟨areaIndex (7, 8, 9), true, ((mkRat (57361) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 1, true⟩, [61, 379, 350, 367, 0, 2, 357], ⟨areaIndex (0, 1, 9), true, ((mkRat (322243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, false⟩, [61, 379, 350, 367, 47, 9, 360], ⟨areaIndex (0, 3, 9), true, ((mkRat (7839) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 2, false⟩, [61, 379, 350, 367, 331, 364], ⟨areaIndex (1, 2, 9), true, ((mkRat (423793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 1, 7, false⟩, [61, 379, 350, 367, 56, 24], ⟨areaIndex (1, 7, 9), false, ((mkRat (38587) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 7, true⟩, [61, 379, 350, 367, 61], ⟨areaIndex (2, 7, 9), false, ((mkRat (166631) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 4, true⟩, [61, 379, 350, 367, 58, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (230639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [61, 379, 350, 367, 59, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (69531) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 2, false⟩, [378, 342, 33, 29, 6, 359], ⟨areaIndex (0, 2, 6), true, ((mkRat (92683) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [378, 342, 33, 29, 47, 9, 385], ⟨areaIndex (0, 3, 6), true, ((mkRat (161479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 7, false⟩, [378, 342, 33, 29, 358, 100, 17], ⟨areaIndex (0, 6, 7), false, ((mkRat (33093) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 1, 7, false⟩, [378, 342, 33, 29, 56, 24, 387], ⟨areaIndex (1, 6, 7), false, ((mkRat (323741) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 7, false⟩, [378, 342, 33, 29, 368, 350], ⟨areaIndex (2, 6, 7), true, ((mkRat (23663) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [378, 342, 33, 29, 366, 348], ⟨areaIndex (2, 6, 8), true, ((mkRat (142803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [378, 342, 33, 29, 365, 35, 370], ⟨areaIndex (3, 6, 7), true, ((mkRat (20359) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 7, false⟩, [378, 342, 33, 29, 61, 369], ⟨areaIndex (4, 6, 7), false, ((mkRat (38003) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 8, false⟩, [378, 342, 33, 29, 128, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (194533) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 4, 9, false⟩, [378, 342, 33, 29, 378], ⟨areaIndex (4, 6, 9), false, ((mkRat (32623) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [378, 342, 33, 29, 34, 382, 383], ⟨areaIndex (6, 7, 8), true, ((mkRat (137959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [64, 379, 370, 389, 49, 52], ⟨areaIndex (0, 4, 9), false, ((mkRat (596411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 7, false⟩, [390, 383, 40, 38, 50, 17], ⟨areaIndex (0, 7, 8), false, ((mkRat (395947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [390, 383, 40, 38, 23, 314], ⟨areaIndex (1, 3, 8), true, ((mkRat (265369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 9, false⟩, [390, 383, 40, 38, 60, 388], ⟨areaIndex (2, 8, 9), false, ((mkRat (141521) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [390, 383, 40, 38, 397, 353], ⟨areaIndex (3, 6, 8), true, ((mkRat (173783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 7, false⟩, [390, 383, 40, 38, 64, 369], ⟨areaIndex (4, 7, 8), false, ((mkRat (212771) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 7, false⟩, [398, 376, 379, 342, 398], ⟨areaIndex (4, 7, 9), false, ((mkRat (38953) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 3, false⟩, [407, 383, 41, 379, 9, 360, 361], ⟨areaIndex (0, 3, 9), true, ((mkRat (80173) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [407, 383, 41, 379, 332, 23, 404], ⟨areaIndex (1, 3, 9), true, ((mkRat (155921) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [26, 384, 17], ⟨areaIndex (0, 1, 7), true, ((mkRat (508243) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [395, 391, 345], ⟨areaIndex (0, 2, 7), true, ((mkRat (645543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [396, 391, 16], ⟨areaIndex (0, 2, 8), true, ((mkRat (421169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [380, 396, 16], ⟨areaIndex (0, 2, 6), false, ((mkRat (120163) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [33, 391, 346], ⟨areaIndex (0, 2, 9), true, ((mkRat (15653) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [397, 392, 345], ⟨areaIndex (0, 3, 7), true, ((mkRat (209883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [406, 392, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (214131) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [350, 386, 26], ⟨areaIndex (1, 2, 7), true, ((mkRat (755777) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [29, 395, 375], ⟨areaIndex (2, 4, 7), true, ((mkRat (10131) 12500))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [29, 396, 352], ⟨areaIndex (2, 4, 8), true, ((mkRat (145207) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [38, 40, 383], ⟨areaIndex (3, 7, 9), true, ((mkRat (150361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 345, 392, 100, 50], ⟨areaIndex (0, 4, 6), true, ((mkRat (8319) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 9⟩), [29, 415, 33, 6, 378], ⟨areaIndex (0, 2, 6), true, ((mkRat (186251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [29, 418, 395, 331, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (109659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [365, 9, 35, 5, 50], ⟨areaIndex (2, 3, 4), true, ((mkRat (455727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [367, 2, 25, 6, 402], ⟨areaIndex (1, 2, 4), true, ((mkRat (15381) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [397, 16, 392, 401, 393], ⟨areaIndex (3, 6, 8), true, ((mkRat (90873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 9⟩), [365, 17, 421, 412, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (31519) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [419, 38, 34, 35, 59], ⟨areaIndex (4, 7, 8), true, ((mkRat (80089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [34, 417, 38, 413, 403], ⟨areaIndex (2, 3, 8), true, ((mkRat (99757) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 7⟩), [429, 16, 381, 401, 399], ⟨areaIndex (0, 7, 8), true, ((mkRat (10189) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [430, 41, 420, 40, 405], ⟨areaIndex (3, 4, 8), true, ((mkRat (256399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 6, 7, 9⟩), [38, 354, 40, 401, 351], ⟨areaIndex (7, 8, 9), true, ((mkRat (59773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [367, 26, 428, 25, 377], ⟨areaIndex (4, 7, 9), true, ((mkRat (27163) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [29, 409, 33, 9, 400, 47, 378], ⟨areaIndex (0, 3, 6), true, ((mkRat (41017) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 9), [428, 9, 367, 416, 408, 47, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (131059) 200000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [365, 16, 38, 423, 34, 435, 393], ⟨areaIndex (2, 3, 8), true, ((mkRat (201417) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 2 4 8 9), [41, 423, 348, 422, 367, 16, 128], ⟨areaIndex (0, 6, 9), true, ((mkRat (234327) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 355, 33, 381, 367, 16, 380], ⟨areaIndex (4, 6, 9), true, ((mkRat (288769) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 9), [29, 355, 33, 381, 367, 16, 400], ⟨areaIndex (0, 2, 8), true, ((mkRat (26341) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 1 7 9), [411, 367, 26, 6, 17, 426, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (331343) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [401, 6, 431, 29, 16, 419, 128], ⟨areaIndex (0, 6, 7), true, ((mkRat (279443) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 7 9), [421, 440, 17, 437, 436, 34, 50], ⟨areaIndex (2, 8, 9), true, ((mkRat (57019) 250000))⟩⟩,
    ⟨.relation (.six 2 9 0 4 6 8), [422, 443, 16, 367, 381, 33, 399], ⟨areaIndex (0, 2, 9), true, ((mkRat (522309) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [412, 40, 17, 437, 444, 38, 362], ⟨areaIndex (2, 7, 9), true, ((mkRat (51041) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [50, 399, 9, 401, 35, 16, 100], ⟨areaIndex (3, 6, 8), false, ((mkRat (212029) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 2 3 4 7), [425, 376, 35, 33, 365, 439, 61], ⟨areaIndex (3, 6, 9), true, ((mkRat (129779) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 6)), [424, 414, 374], ⟨areaIndex (0, 1, 2), false, ((mkRat (324177) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [394, 374, 442], ⟨areaIndex (0, 1, 7), false, ((mkRat (442863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [365, 47, 50], ⟨areaIndex (0, 2, 7), false, ((mkRat (183633) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [50, 435, 442], ⟨areaIndex (3, 6, 7), false, ((mkRat (92303) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [427, 435, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (219407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 452, 431], ⟨areaIndex (0, 3, 7), true, ((mkRat (428931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [38, 50, 431], ⟨areaIndex (0, 3, 8), false, ((mkRat (242989) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [437, 34, 38], ⟨areaIndex (2, 3, 7), true, ((mkRat (387417) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 9)), [29, 33, 439], ⟨areaIndex (2, 4, 9), true, ((mkRat (474769) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [456, 445, 434], ⟨areaIndex (2, 4, 7), true, ((mkRat (419313) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [38, 40, 433], ⟨areaIndex (3, 7, 9), true, ((mkRat (152773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 2, true⟩, [449, 26, 17, 441, 448, 450], ⟨areaIndex (0, 2, 9), false, ((mkRat (648359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [459, 33, 438, 423, 452, 437, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (90893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 7, 9, false⟩, [50, 38, 431, 452, 17, 458], ⟨areaIndex (7, 8, 9), true, ((mkRat (119633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [454, 460, 16, 435, 17, 458, 461], ⟨areaIndex (6, 7, 9), true, ((mkRat (28533) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 4, false⟩, [57, 458, 26, 410, 426, 58, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (251921) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 4, 7, true⟩, [59, 38, 34, 437, 457, 35], ⟨areaIndex (4, 7, 8), true, ((mkRat (326349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 3, false⟩, [61, 434, 445, 456, 47, 9, 453], ⟨areaIndex (0, 3, 9), true, ((mkRat (343213) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 3, 7, true⟩, [61, 434, 445, 456, 59, 64], ⟨areaIndex (3, 7, 9), false, ((mkRat (333721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 0, 3, false⟩, [463, 439, 33, 29, 47, 9, 465], ⟨areaIndex (0, 3, 6), true, ((mkRat (1427) 8000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 7, false⟩, [463, 439, 33, 29, 455, 35, 458], ⟨areaIndex (3, 6, 7), true, ((mkRat (42417) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 3, 8, false⟩, [463, 439, 33, 29, 437, 432, 40], ⟨areaIndex (3, 6, 8), true, ((mkRat (185297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 7, 8, true⟩, [463, 439, 33, 29, 34, 464, 461], ⟨areaIndex (6, 7, 8), true, ((mkRat (140987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 8, 7, 9, false⟩, [451, 470, 38, 469, 458, 462], ⟨areaIndex (7, 8, 9), true, ((mkRat (15261) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 6, true⟩, [466, 471, 40, 38, 468, 447], ⟨areaIndex (3, 6, 8), true, ((mkRat (95269) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [50, 468, 467], ⟨areaIndex (0, 6, 7), false, ((mkRat (302481) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [38, 472, 470], ⟨areaIndex (3, 6, 7), true, ((mkRat (16981) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [474, 16, 467, 470, 473], ⟨areaIndex (3, 6, 8), true, ((mkRat (6677) 31250))⟩⟩]⟩, .interval 475 446⟩

def mmpm_node_rppmmmmmmmmEndInput : Box := [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))))

def mmpm_node_rppmmmmmmmmEndSignData1 : List SignStep := (mmpm_node_rppmmmmmmmmEnd.signs.drop 0).take 8
def mmpm_node_rppmmmmmmmmEndFacts1 : List SFact := mmpm_node_rppmmmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmmEndFacts0
theorem mmpm_node_rppmmmmmmmmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts0 mmpm_node_rppmmmmmmmmEndSignData1 = some mmpm_node_rppmmmmmmmmEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmmmEndSignData2 : List SignStep := (mmpm_node_rppmmmmmmmmEnd.signs.drop 8).take 8
def mmpm_node_rppmmmmmmmmEndFacts2 : List SFact := mmpm_node_rppmmmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmmEndFacts1
theorem mmpm_node_rppmmmmmmmmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts1 mmpm_node_rppmmmmmmmmEndSignData2 = some mmpm_node_rppmmmmmmmmEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmmmEndSignData3 : List SignStep := (mmpm_node_rppmmmmmmmmEnd.signs.drop 16).take 8
def mmpm_node_rppmmmmmmmmEndFacts3 : List SFact := mmpm_node_rppmmmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmmEndFacts2
theorem mmpm_node_rppmmmmmmmmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts2 mmpm_node_rppmmmmmmmmEndSignData3 = some mmpm_node_rppmmmmmmmmEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmmmEndSignData4 : List SignStep := (mmpm_node_rppmmmmmmmmEnd.signs.drop 24).take 5
def mmpm_node_rppmmmmmmmmEndFacts4 : List SFact := mmpm_node_rppmmmmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmmmEndFacts3
theorem mmpm_node_rppmmmmmmmmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts3 mmpm_node_rppmmmmmmmmEndSignData4 = some mmpm_node_rppmmmmmmmmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts0 mmpm_node_rppmmmmmmmmEnd.signs = some mmpm_node_rppmmmmmmmmEndFacts4 := by
  let chunks := mmpm_node_rppmmmmmmmmEndSignData1 ++ (mmpm_node_rppmmmmmmmmEndSignData2 ++ (mmpm_node_rppmmmmmmmmEndSignData3 ++ (mmpm_node_rppmmmmmmmmEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts0 steps = some mmpm_node_rppmmmmmmmmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmmmEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmmmmmmEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmmmmmmEndSigns3_checked (mmpm_node_rppmmmmmmmmEndSigns4_checked))))

theorem mmpm_node_rppmmmmmmmmEndSeeds0_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds1_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds2_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds3_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds4_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds5_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds6_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds7_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds8_checked :
    (listSlice mmpm_node_rppmmmmmmmmEnd.area.seeds (64,5)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndSeeds_checked : mmpm_node_rppmmmmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmmEndSeeds0_checked, mmpm_node_rppmmmmmmmmEndSeeds1_checked, mmpm_node_rppmmmmmmmmEndSeeds2_checked, mmpm_node_rppmmmmmmmmEndSeeds3_checked, mmpm_node_rppmmmmmmmmEndSeeds4_checked, mmpm_node_rppmmmmmmmmEndSeeds5_checked, mmpm_node_rppmmmmmmmmEndSeeds6_checked, mmpm_node_rppmmmmmmmmEndSeeds7_checked, mmpm_node_rppmmmmmmmmEndSeeds8_checked]

def mmpm_node_rppmmmmmmmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (17223150169) 62500000000))⟩,
    ⟨13, true, ((mkRat (131237) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (5695554563) 15625000000))⟩,
    ⟨19, true, ((mkRat (2813852517) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (131237) 250000))⟩,
    ⟨27, true, ((mkRat (28889332047) 62500000000))⟩,
    ⟨29, true, ((mkRat (44105212301) 125000000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (515841039247) 1000000000000))⟩,
    ⟨46, true, ((mkRat (1133488563) 3906250000))⟩,
    ⟨47, true, ((mkRat (657679) 1000000))⟩,
    ⟨48, true, ((mkRat (135853821473) 250000000000))⟩,
    ⟨49, true, ((mkRat (42574859359) 125000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (34463028221) 250000000000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (14071033151) 50000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (24617789769) 31250000000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨17, false, ((mkRat (228639) 250000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨28, false, ((mkRat (73219187117) 125000000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (6579280487) 8000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (851497563149) 1000000000000))⟩,
    ⟨49, false, ((mkRat (309442244849) 500000000000))⟩,
    ⟨123, false, ((mkRat (27692817749) 50000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨234, false, ((mkRat (571318905101) 1000000000000))⟩,
    ⟨237, false, ((mkRat (17470121429) 40000000000))⟩,
    ⟨239, false, ((mkRat (416983796359) 1000000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨248, false, ((mkRat (658629908047) 1000000000000))⟩,
    ⟨249, false, ((mkRat (267437019801) 500000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨349, false, ((mkRat (51847911297) 125000000000))⟩,
    ⟨379, false, ((mkRat (3311055513) 8000000000))⟩,
    ⟨478, false, ((mkRat (507391436851) 1000000000000))⟩,
    ⟨479, false, ((mkRat (147257755151) 500000000000))⟩,
    ⟨17, true, ((mkRat (93477) 200000))⟩,
    ⟨469, false, ((mkRat (2791) 8000))⟩,
    ⟨26, true, ((mkRat (152623) 1000000))⟩,
    ⟨234, true, ((mkRat (91007) 250000))⟩,
    ⟨239, true, ((mkRat (46923) 250000))⟩,
    ⟨238, true, ((mkRat (52433) 500000))⟩,
    ⟨348, true, ((mkRat (4421) 25000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨148, true, ((mkRat (47817) 500000))⟩,
    ⟨349, true, ((mkRat (4361) 25000))⟩,
    ⟨279, true, ((mkRat (34233) 200000))⟩,
    ⟨479, true, ((mkRat (101441) 1000000))⟩,
    ⟨478, true, ((mkRat (295553) 1000000))⟩,
    ⟨789, true, ((mkRat (19171) 200000))⟩,
    ⟨89, true, ((mkRat (7681) 40000))⟩,
    ⟨36, true, ((mkRat (127) 1000))⟩,
    ⟨67, true, ((mkRat (41491) 200000))⟩,
    ⟨169, true, ((mkRat (66521) 500000))⟩,
    ⟨469, true, ((mkRat (80531) 500000))⟩,
    ⟨89, true, ((mkRat (103651) 500000))⟩,
    ⟨69, true, ((mkRat (14279) 100000))⟩,
    ⟨267, true, ((mkRat (35193) 250000))⟩,
    ⟨139, true, ((mkRat (212203) 1000000))⟩,
    ⟨468, true, ((mkRat (59117) 250000))⟩,
    ⟨78, true, ((mkRat (72031) 250000))⟩,
    ⟨279, true, ((mkRat (38371) 200000))⟩,
    ⟨89, true, ((mkRat (67613) 250000))⟩,
    ⟨189, true, ((mkRat (55709) 500000))⟩,
    ⟨24, false, ((mkRat (102613) 125000))⟩,
    ⟨27, false, ((mkRat (51371) 62500))⟩,
    ⟨29, true, ((mkRat (388413) 1000000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨38, true, ((mkRat (313) 1000))⟩,
    ⟨38, false, ((mkRat (261951) 500000))⟩,
    ⟨129, true, ((mkRat (159521) 500000))⟩,
    ⟨178, true, ((mkRat (300273) 1000000))⟩,
    ⟨237, true, ((mkRat (145433) 500000))⟩,
    ⟨249, true, ((mkRat (173531) 500000))⟩,
    ⟨379, true, ((mkRat (56371) 200000))⟩,
    ⟨29, false, ((mkRat (734881) 1000000))⟩,
    ⟨169, true, ((mkRat (21421) 125000))⟩,
    ⟨469, true, ((mkRat (21581) 125000))⟩,
    ⟨368, true, ((mkRat (61573) 500000))⟩,
    ⟨678, true, ((mkRat (59143) 500000))⟩,
    ⟨148, true, ((mkRat (116837) 1000000))⟩,
    ⟨238, true, ((mkRat (110151) 1000000))⟩,
    ⟨478, true, ((mkRat (74207) 250000))⟩,
    ⟨789, true, ((mkRat (12411) 125000))⟩,
    ⟨146, true, ((mkRat (11207) 100000))⟩,
    ⟨167, true, ((mkRat (81889) 200000))⟩,
    ⟨467, true, ((mkRat (58893) 125000))⟩,
    ⟨679, true, ((mkRat (8003) 62500))⟩,
    ⟨239, true, ((mkRat (12169) 62500))⟩,
    ⟨689, true, ((mkRat (58557) 500000))⟩,
    ⟨479, true, ((mkRat (50869) 500000))⟩,
    ⟨28, false, ((mkRat (102723) 200000))⟩,
    ⟨38, false, ((mkRat (2499) 5000))⟩,
    ⟨48, true, ((mkRat (133841) 200000))⟩,
    ⟨248, false, ((mkRat (637403) 1000000))⟩,
    ⟨789, true, ((mkRat (100869) 1000000))⟩,
    ⟨46, true, ((mkRat (14071) 40000))⟩,
    ⟨126, true, ((mkRat (1869) 20000))⟩,
    ⟨26, true, ((mkRat (19851) 125000))⟩,
    ⟨67, false, ((mkRat (19577) 50000))⟩,
    ⟨236, true, ((mkRat (24287) 250000))⟩,
    ⟨267, true, ((mkRat (77013) 500000))⟩,
    ⟨367, true, ((mkRat (44553) 125000))⟩,
    ⟨467, false, ((mkRat (637137) 1000000))⟩,
    ⟨678, true, ((mkRat (8113) 62500))⟩,
    ⟨138, true, ((mkRat (1629) 8000))⟩,
    ⟨168, true, ((mkRat (36343) 200000))⟩,
    ⟨268, true, ((mkRat (107723) 1000000))⟩,
    ⟨478, false, ((mkRat (253693) 500000))⟩,
    ⟨69, true, ((mkRat (165423) 1000000))⟩,
    ⟨139, true, ((mkRat (271479) 1000000))⟩,
    ⟨169, true, ((mkRat (180541) 1000000))⟩,
    ⟨39, true, ((mkRat (8359) 15625))⟩,
    ⟨27, true, ((mkRat (520289) 1000000))⟩,
    ⟨28, true, ((mkRat (359531) 1000000))⟩,
    ⟨29, true, ((mkRat (417231) 1000000))⟩,
    ⟨38, true, ((mkRat (171573) 500000))⟩,
    ⟨129, true, ((mkRat (366991) 1000000))⟩,
    ⟨237, true, ((mkRat (296151) 1000000))⟩,
    ⟨247, true, ((mkRat (71817) 100000))⟩,
    ⟨249, true, ((mkRat (44831) 125000))⟩,
    ⟨379, true, ((mkRat (286869) 1000000))⟩,
    ⟨12, false, ((mkRat (390789) 500000))⟩,
    ⟨18, true, ((mkRat (48433) 125000))⟩,
    ⟨26, true, ((mkRat (163819) 1000000))⟩,
    ⟨126, true, ((mkRat (23871) 250000))⟩,
    ⟨234, true, ((mkRat (191011) 500000))⟩,
    ⟨134, true, ((mkRat (33779) 200000))⟩,
    ⟨49, true, ((mkRat (22143) 62500))⟩,
    ⟨368, true, ((mkRat (126763) 1000000))⟩,
    ⟨267, true, ((mkRat (159727) 1000000))⟩,
    ⟨479, true, ((mkRat (102261) 1000000))⟩,
    ⟨478, true, ((mkRat (3007) 10000))⟩,
    ⟨789, true, ((mkRat (1624) 15625))⟩,
    ⟨36, true, ((mkRat (130327) 1000000))⟩,
    ⟨238, true, ((mkRat (140209) 1000000))⟩,
    ⟨169, true, ((mkRat (186887) 1000000))⟩,
    ⟨469, true, ((mkRat (235083) 1000000))⟩,
    ⟨67, true, ((mkRat (253729) 1000000))⟩,
    ⟨69, true, ((mkRat (2353) 12500))⟩,
    ⟨289, true, ((mkRat (183343) 1000000))⟩,
    ⟨279, true, ((mkRat (200537) 1000000))⟩,
    ⟨468, true, ((mkRat (310939) 1000000))⟩,
    ⟨369, true, ((mkRat (203803) 1000000))⟩,
    ⟨89, true, ((mkRat (293937) 1000000))⟩,
    ⟨189, true, ((mkRat (113243) 1000000))⟩,
    ⟨27, false, ((mkRat (160957) 200000))⟩,
    ⟨29, true, ((mkRat (445059) 1000000))⟩,
    ⟨37, true, ((mkRat (2314) 3125))⟩,
    ⟨38, true, ((mkRat (35009) 100000))⟩,
    ⟨129, true, ((mkRat (375371) 1000000))⟩,
    ⟨237, true, ((mkRat (326209) 1000000))⟩,
    ⟨248, true, ((mkRat (255831) 500000))⟩,
    ⟨249, true, ((mkRat (421083) 1000000))⟩,
    ⟨247, true, ((mkRat (723881) 1000000))⟩,
    ⟨379, true, ((mkRat (18121) 62500))⟩,
    ⟨479, false, ((mkRat (137003) 500000))⟩,
    ⟨349, true, ((mkRat (185919) 1000000))⟩,
    ⟨29, false, ((mkRat (180147) 250000))⟩,
    ⟨169, true, ((mkRat (195971) 1000000))⟩,
    ⟨367, true, ((mkRat (357559) 1000000))⟩,
    ⟨368, true, ((mkRat (8657) 62500))⟩,
    ⟨16, false, ((mkRat (34577) 62500))⟩,
    ⟨467, true, ((mkRat (495207) 1000000))⟩,
    ⟨679, true, ((mkRat (8281) 62500))⟩,
    ⟨689, true, ((mkRat (8099) 62500))⟩,
    ⟨249, false, ((mkRat (6593) 12500))⟩,
    ⟨479, true, ((mkRat (102581) 1000000))⟩,
    ⟨28, false, ((mkRat (62971) 125000))⟩,
    ⟨48, true, ((mkRat (683901) 1000000))⟩,
    ⟨478, true, ((mkRat (75479) 250000))⟩,
    ⟨789, true, ((mkRat (52219) 500000))⟩,
    ⟨126, true, ((mkRat (96359) 1000000))⟩,
    ⟨19, true, ((mkRat (14467) 50000))⟩,
    ⟨49, true, ((mkRat (406107) 1000000))⟩,
    ⟨379, false, ((mkRat (15363) 40000))⟩,
    ⟨26, true, ((mkRat (85517) 500000))⟩,
    ⟨36, true, ((mkRat (5397) 40000))⟩,
    ⟨67, false, ((mkRat (374371) 1000000))⟩,
    ⟨267, true, ((mkRat (40749) 250000))⟩,
    ⟨268, true, ((mkRat (24509) 200000))⟩,
    ⟨367, true, ((mkRat (377349) 1000000))⟩,
    ⟨467, false, ((mkRat (7873) 12500))⟩,
    ⟨468, false, ((mkRat (396227) 1000000))⟩,
    ⟨469, false, ((mkRat (1067) 3125))⟩,
    ⟨678, true, ((mkRat (131853) 1000000))⟩,
    ⟨49, false, ((mkRat (612947) 1000000))⟩,
    ⟨138, true, ((mkRat (233781) 1000000))⟩,
    ⟨348, true, ((mkRat (213063) 1000000))⟩,
    ⟨368, true, ((mkRat (1759) 12500))⟩,
    ⟨478, false, ((mkRat (59951) 125000))⟩,
    ⟨289, true, ((mkRat (185883) 1000000))⟩,
    ⟨39, true, ((mkRat (556317) 1000000))⟩,
    ⟨139, true, ((mkRat (56919) 200000))⟩,
    ⟨17, true, ((mkRat (23767) 50000))⟩,
    ⟨27, true, ((mkRat (587759) 1000000))⟩,
    ⟨28, true, ((mkRat (386579) 1000000))⟩,
    ⟨26, false, ((mkRat (288223) 1000000))⟩,
    ⟨29, true, ((mkRat (226137) 500000))⟩,
    ⟨37, true, ((mkRat (766003) 1000000))⟩,
    ⟨38, true, ((mkRat (73729) 200000))⟩,
    ⟨129, true, ((mkRat (38533) 100000))⟩,
    ⟨247, true, ((mkRat (751203) 1000000))⟩,
    ⟨248, true, ((mkRat (131621) 250000))⟩,
    ⟨379, true, ((mkRat (145219) 500000))⟩,
    ⟨18, true, ((mkRat (198831) 500000))⟩,
    ⟨26, true, ((mkRat (172307) 1000000))⟩,
    ⟨126, true, ((mkRat (4843) 50000))⟩,
    ⟨268, true, ((mkRat (62803) 500000))⟩,
    ⟨234, true, ((mkRat (413557) 1000000))⟩,
    ⟨124, true, ((mkRat (143537) 1000000))⟩,
    ⟨134, true, ((mkRat (172273) 1000000))⟩,
    ⟨349, true, ((mkRat (205321) 1000000))⟩,
    ⟨368, true, ((mkRat (7063) 50000))⟩,
    ⟨267, true, ((mkRat (170971) 1000000))⟩,
    ⟨279, true, ((mkRat (222143) 1000000))⟩,
    ⟨479, true, ((mkRat (102633) 1000000))⟩,
    ⟨478, true, ((mkRat (153867) 500000))⟩,
    ⟨789, true, ((mkRat (54573) 500000))⟩,
    ⟨78, true, ((mkRat (74953) 250000))⟩,
    ⟨36, true, ((mkRat (2167) 15625))⟩,
    ⟨238, true, ((mkRat (39573) 250000))⟩,
    ⟨169, true, ((mkRat (100531) 500000))⟩,
    ⟨469, true, ((mkRat (258253) 1000000))⟩,
    ⟨19, true, ((mkRat (292021) 1000000))⟩,
    ⟨39, true, ((mkRat (1429) 2500))⟩,
    ⟨67, true, ((mkRat (130969) 500000))⟩,
    ⟨69, true, ((mkRat (105523) 500000))⟩,
    ⟨289, true, ((mkRat (199063) 1000000))⟩,
    ⟨279, true, ((mkRat (222977) 1000000))⟩,
    ⟨468, true, ((mkRat (162457) 500000))⟩,
    ⟨369, true, ((mkRat (113313) 500000))⟩,
    ⟨89, true, ((mkRat (4749) 15625))⟩,
    ⟨189, true, ((mkRat (57401) 500000))⟩,
    ⟨12, false, ((mkRat (148919) 200000))⟩,
    ⟨17, true, ((mkRat (478021) 1000000))⟩,
    ⟨27, false, ((mkRat (774727) 1000000))⟩,
    ⟨29, true, ((mkRat (476353) 1000000))⟩,
    ⟨37, true, ((mkRat (31119) 40000))⟩,
    ⟨38, true, ((mkRat (93237) 250000))⟩,
    ⟨39, true, ((mkRat (14409) 25000))⟩,
    ⟨129, true, ((mkRat (195461) 500000))⟩,
    ⟨127, true, ((mkRat (706899) 1000000))⟩,
    ⟨178, true, ((mkRat (79237) 250000))⟩,
    ⟨237, true, ((mkRat (86073) 250000))⟩,
    ⟨248, true, ((mkRat (3397) 6250))⟩,
    ⟨249, true, ((mkRat (444253) 1000000))⟩,
    ⟨247, true, ((mkRat (769863) 1000000))⟩,
    ⟨479, false, ((mkRat (231083) 1000000))⟩,
    ⟨379, true, ((mkRat (147573) 500000))⟩,
    ⟨29, false, ((mkRat (346441) 500000))⟩,
    ⟨169, true, ((mkRat (104981) 500000))⟩,
    ⟨368, true, ((mkRat (75231) 500000))⟩,
    ⟨16, false, ((mkRat (266617) 500000))⟩,
    ⟨167, true, ((mkRat (435597) 1000000))⟩,
    ⟨467, true, ((mkRat (254641) 500000))⟩,
    ⟨679, true, ((mkRat (67547) 500000))⟩,
    ⟨249, false, ((mkRat (519507) 1000000))⟩,
    ⟨479, true, ((mkRat (25781) 250000))⟩,
    ⟨28, false, ((mkRat (486511) 1000000))⟩,
    ⟨48, true, ((mkRat (346371) 500000))⟩,
    ⟨478, true, ((mkRat (311707) 1000000))⟩,
    ⟨789, true, ((mkRat (55163) 500000))⟩,
    ⟨126, true, ((mkRat (50251) 500000))⟩,
    ⟨19, true, ((mkRat (304367) 1000000))⟩,
    ⟨379, false, ((mkRat (181593) 500000))⟩,
    ⟨26, true, ((mkRat (11203) 62500))⟩,
    ⟨36, true, ((mkRat (73693) 500000))⟩,
    ⟨67, false, ((mkRat (174251) 500000))⟩,
    ⟨267, true, ((mkRat (88867) 500000))⟩,
    ⟨268, true, ((mkRat (66467) 500000))⟩,
    ⟨367, true, ((mkRat (195489) 500000))⟩,
    ⟨468, false, ((mkRat (78509) 200000))⟩,
    ⟨469, false, ((mkRat (333507) 1000000))⟩,
    ⟨678, true, ((mkRat (135253) 1000000))⟩,
    ⟨49, false, ((mkRat (120923) 200000))⟩,
    ⟨18, true, ((mkRat (2599) 6250))⟩,
    ⟨138, true, ((mkRat (125293) 500000))⟩,
    ⟨478, false, ((mkRat (450113) 1000000))⟩,
    ⟨39, true, ((mkRat (597951) 1000000))⟩,
    ⟨139, true, ((mkRat (298011) 1000000))⟩,
    ⟨17, true, ((mkRat (490367) 1000000))⟩,
    ⟨27, true, ((mkRat (15473) 25000))⟩,
    ⟨28, true, ((mkRat (202591) 500000))⟩,
    ⟨26, false, ((mkRat (260577) 1000000))⟩,
    ⟨29, true, ((mkRat (241647) 500000))⟩,
    ⟨37, true, ((mkRat (400151) 500000))⟩,
    ⟨127, true, ((mkRat (713833) 1000000))⟩,
    ⟨129, true, ((mkRat (50433) 125000))⟩,
    ⟨247, true, ((mkRat (48751) 62500))⟩,
    ⟨248, true, ((mkRat (8607) 15625))⟩,
    ⟨379, true, ((mkRat (148163) 500000))⟩,
    ⟨46, true, ((mkRat (98769) 250000))⟩,
    ⟨26, true, ((mkRat (180491) 1000000))⟩,
    ⟨126, true, ((mkRat (1023) 10000))⟩,
    ⟨268, true, ((mkRat (26849) 200000))⟩,
    ⟨234, true, ((mkRat (432529) 1000000))⟩,
    ⟨124, true, ((mkRat (149079) 1000000))⟩,
    ⟨134, true, ((mkRat (5551) 31250))⟩,
    ⟨368, true, ((mkRat (32307) 200000))⟩,
    ⟨279, true, ((mkRat (238027) 1000000))⟩,
    ⟨479, true, ((mkRat (103247) 1000000))⟩,
    ⟨478, true, ((mkRat (313869) 1000000))⟩,
    ⟨789, true, ((mkRat (56891) 500000))⟩,
    ⟨78, true, ((mkRat (313047) 1000000))⟩,
    ⟨36, true, ((mkRat (151251) 1000000))⟩,
    ⟨238, true, ((mkRat (45101) 250000))⟩,
    ⟨169, true, ((mkRat (8821) 40000))⟩,
    ⟨469, true, ((mkRat (68861) 250000))⟩,
    ⟨19, true, ((mkRat (312287) 1000000))⟩,
    ⟨39, true, ((mkRat (24549) 40000))⟩,
    ⟨67, true, ((mkRat (270873) 1000000))⟩,
    ⟨69, true, ((mkRat (22253) 100000))⟩,
    ⟨248, true, ((mkRat (277741) 500000))⟩,
    ⟨289, true, ((mkRat (21427) 100000))⟩,
    ⟨29, true, ((mkRat (485023) 1000000))⟩,
    ⟨279, true, ((mkRat (29873) 125000))⟩,
    ⟨368, false, ((mkRat (54943) 250000))⟩,
    ⟨468, true, ((mkRat (13801) 40000))⟩,
    ⟨369, true, ((mkRat (121231) 500000))⟩,
    ⟨689, true, ((mkRat (72273) 500000))⟩,
    ⟨89, true, ((mkRat (313409) 1000000))⟩,
    ⟨12, false, ((mkRat (691511) 1000000))⟩,
    ⟨17, true, ((mkRat (498287) 1000000))⟩,
    ⟨27, false, ((mkRat (189161) 250000))⟩,
    ⟨29, true, ((mkRat (496021) 1000000))⟩,
    ⟨37, true, ((mkRat (406551) 500000))⟩,
    ⟨38, true, ((mkRat (202893) 500000))⟩,
    ⟨38, false, ((mkRat (498979) 1000000))⟩,
    ⟨129, true, ((mkRat (16633) 40000))⟩,
    ⟨127, true, ((mkRat (747809) 1000000))⟩,
    ⟨237, true, ((mkRat (91601) 250000))⟩,
    ⟨248, true, ((mkRat (57227) 100000))⟩,
    ⟨249, true, ((mkRat (115361) 250000))⟩,
    ⟨247, true, ((mkRat (32147) 40000))⟩,
    ⟨479, false, ((mkRat (39577) 200000))⟩,
    ⟨379, true, ((mkRat (149891) 500000))⟩,
    ⟨29, false, ((mkRat (673079) 1000000))⟩,
    ⟨367, true, ((mkRat (196367) 500000))⟩,
    ⟨368, true, ((mkRat (33023) 200000))⟩,
    ⟨16, false, ((mkRat (517687) 1000000))⟩,
    ⟨467, true, ((mkRat (33011) 62500))⟩,
    ⟨679, true, ((mkRat (137839) 1000000))⟩,
    ⟨129, false, ((mkRat (610793) 1000000))⟩,
    ⟨249, false, ((mkRat (51223) 100000))⟩,
    ⟨479, true, ((mkRat (103607) 1000000))⟩,
    ⟨28, false, ((mkRat (476129) 1000000))⟩,
    ⟨48, true, ((mkRat (703553) 1000000))⟩,
    ⟨478, true, ((mkRat (318907) 1000000))⟩,
    ⟨789, true, ((mkRat (57361) 500000))⟩,
    ⟨19, true, ((mkRat (322243) 1000000))⟩,
    ⟨39, true, ((mkRat (7839) 12500))⟩,
    ⟨129, true, ((mkRat (423793) 1000000))⟩,
    ⟨179, false, ((mkRat (38587) 200000))⟩,
    ⟨279, false, ((mkRat (166631) 500000))⟩,
    ⟨349, true, ((mkRat (230639) 1000000))⟩,
    ⟨379, false, ((mkRat (69531) 200000))⟩,
    ⟨26, true, ((mkRat (92683) 500000))⟩,
    ⟨36, true, ((mkRat (161479) 1000000))⟩,
    ⟨67, false, ((mkRat (33093) 100000))⟩,
    ⟨167, false, ((mkRat (323741) 500000))⟩,
    ⟨267, true, ((mkRat (23663) 125000))⟩,
    ⟨268, true, ((mkRat (142803) 1000000))⟩,
    ⟨367, true, ((mkRat (20359) 50000))⟩,
    ⟨467, false, ((mkRat (38003) 62500))⟩,
    ⟨468, false, ((mkRat (194533) 500000))⟩,
    ⟨469, false, ((mkRat (32623) 100000))⟩,
    ⟨678, true, ((mkRat (137959) 1000000))⟩,
    ⟨49, false, ((mkRat (596411) 1000000))⟩,
    ⟨78, false, ((mkRat (395947) 1000000))⟩,
    ⟨138, true, ((mkRat (265369) 1000000))⟩,
    ⟨289, false, ((mkRat (141521) 500000))⟩,
    ⟨368, true, ((mkRat (173783) 1000000))⟩,
    ⟨478, false, ((mkRat (212771) 500000))⟩,
    ⟨479, false, ((mkRat (38953) 200000))⟩,
    ⟨39, true, ((mkRat (80173) 125000))⟩,
    ⟨139, true, ((mkRat (155921) 500000))⟩,
    ⟨17, true, ((mkRat (508243) 1000000))⟩,
    ⟨27, true, ((mkRat (645543) 1000000))⟩,
    ⟨28, true, ((mkRat (421169) 1000000))⟩,
    ⟨26, false, ((mkRat (120163) 500000))⟩,
    ⟨29, true, ((mkRat (15653) 31250))⟩,
    ⟨37, true, ((mkRat (209883) 250000))⟩,
    ⟨38, true, ((mkRat (214131) 500000))⟩,
    ⟨127, true, ((mkRat (755777) 1000000))⟩,
    ⟨247, true, ((mkRat (10131) 12500))⟩,
    ⟨248, true, ((mkRat (145207) 250000))⟩,
    ⟨379, true, ((mkRat (150361) 500000))⟩,
    ⟨46, true, ((mkRat (8319) 20000))⟩,
    ⟨26, true, ((mkRat (186251) 1000000))⟩,
    ⟨126, true, ((mkRat (109659) 1000000))⟩,
    ⟨234, true, ((mkRat (455727) 1000000))⟩,
    ⟨124, true, ((mkRat (15381) 100000))⟩,
    ⟨368, true, ((mkRat (90873) 500000))⟩,
    ⟨279, true, ((mkRat (31519) 125000))⟩,
    ⟨478, true, ((mkRat (80089) 250000))⟩,
    ⟨238, true, ((mkRat (99757) 500000))⟩,
    ⟨78, true, ((mkRat (10189) 31250))⟩,
    ⟨348, true, ((mkRat (256399) 1000000))⟩,
    ⟨789, true, ((mkRat (59773) 500000))⟩,
    ⟨479, true, ((mkRat (27163) 250000))⟩,
    ⟨36, true, ((mkRat (41017) 250000))⟩,
    ⟨39, true, ((mkRat (131059) 200000))⟩,
    ⟨238, true, ((mkRat (201417) 1000000))⟩,
    ⟨69, true, ((mkRat (234327) 1000000))⟩,
    ⟨469, true, ((mkRat (288769) 1000000))⟩,
    ⟨28, true, ((mkRat (26341) 62500))⟩,
    ⟨19, true, ((mkRat (331343) 1000000))⟩,
    ⟨67, true, ((mkRat (279443) 1000000))⟩,
    ⟨289, true, ((mkRat (57019) 250000))⟩,
    ⟨29, true, ((mkRat (522309) 1000000))⟩,
    ⟨279, true, ((mkRat (51041) 200000))⟩,
    ⟨368, false, ((mkRat (212029) 1000000))⟩,
    ⟨369, true, ((mkRat (129779) 500000))⟩,
    ⟨12, false, ((mkRat (324177) 500000))⟩,
    ⟨17, false, ((mkRat (442863) 500000))⟩,
    ⟨27, false, ((mkRat (183633) 250000))⟩,
    ⟨367, false, ((mkRat (92303) 200000))⟩,
    ⟨38, true, ((mkRat (219407) 500000))⟩,
    ⟨37, true, ((mkRat (428931) 500000))⟩,
    ⟨38, false, ((mkRat (242989) 500000))⟩,
    ⟨237, true, ((mkRat (387417) 1000000))⟩,
    ⟨249, true, ((mkRat (474769) 1000000))⟩,
    ⟨247, true, ((mkRat (419313) 500000))⟩,
    ⟨379, true, ((mkRat (152773) 500000))⟩,
    ⟨29, false, ((mkRat (648359) 1000000))⟩,
    ⟨368, true, ((mkRat (90893) 500000))⟩,
    ⟨789, true, ((mkRat (119633) 1000000))⟩,
    ⟨679, true, ((mkRat (28533) 200000))⟩,
    ⟨249, false, ((mkRat (251921) 500000))⟩,
    ⟨478, true, ((mkRat (326349) 1000000))⟩,
    ⟨39, true, ((mkRat (343213) 500000))⟩,
    ⟨379, false, ((mkRat (333721) 1000000))⟩,
    ⟨36, true, ((mkRat (1427) 8000))⟩,
    ⟨367, true, ((mkRat (42417) 100000))⟩,
    ⟨368, true, ((mkRat (185297) 1000000))⟩,
    ⟨678, true, ((mkRat (140987) 1000000))⟩,
    ⟨789, true, ((mkRat (15261) 125000))⟩,
    ⟨368, true, ((mkRat (95269) 500000))⟩,
    ⟨67, false, ((mkRat (302481) 1000000))⟩,
    ⟨367, true, ((mkRat (16981) 40000))⟩,
    ⟨368, true, ((mkRat (6677) 31250))⟩]
theorem mmpm_node_rppmmmmmmmmEndRecords_eq : mmpm_node_rppmmmmmmmmEndRecords = mmpm_node_rppmmmmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmmmEndArea0_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea1_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea2_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea3_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea4_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea5_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea6_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea7_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea8_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea9_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea10_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea11_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea12_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea13_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea14_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea15_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea16_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea17_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea18_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea19_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea20_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea21_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea22_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea23_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea24_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea25_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea26_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea27_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea28_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea29_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (348,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea30_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (360,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea31_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (372,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea32_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (384,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea33_checked :
    mmpm_node_rppmmmmmmmmEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 mmpm_node_rppmmmmmmmmEndRecords (396,11) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmmmEndArea_checked :
    mmpm_node_rppmmmmmmmmEnd.area.check .mmpm mmpm_node_rppmmmmmmmmEndInput mmpm_node_rppmmmmmmmmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 11)] mmpm_node_rppmmmmmmmmEndRecords_eq (by decide +kernel) mmpm_node_rppmmmmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmmmEndArea0_checked, mmpm_node_rppmmmmmmmmEndArea1_checked, mmpm_node_rppmmmmmmmmEndArea2_checked, mmpm_node_rppmmmmmmmmEndArea3_checked, mmpm_node_rppmmmmmmmmEndArea4_checked, mmpm_node_rppmmmmmmmmEndArea5_checked, mmpm_node_rppmmmmmmmmEndArea6_checked, mmpm_node_rppmmmmmmmmEndArea7_checked, mmpm_node_rppmmmmmmmmEndArea8_checked, mmpm_node_rppmmmmmmmmEndArea9_checked, mmpm_node_rppmmmmmmmmEndArea10_checked, mmpm_node_rppmmmmmmmmEndArea11_checked, mmpm_node_rppmmmmmmmmEndArea12_checked, mmpm_node_rppmmmmmmmmEndArea13_checked, mmpm_node_rppmmmmmmmmEndArea14_checked, mmpm_node_rppmmmmmmmmEndArea15_checked, mmpm_node_rppmmmmmmmmEndArea16_checked, mmpm_node_rppmmmmmmmmEndArea17_checked, mmpm_node_rppmmmmmmmmEndArea18_checked, mmpm_node_rppmmmmmmmmEndArea19_checked, mmpm_node_rppmmmmmmmmEndArea20_checked, mmpm_node_rppmmmmmmmmEndArea21_checked, mmpm_node_rppmmmmmmmmEndArea22_checked, mmpm_node_rppmmmmmmmmEndArea23_checked, mmpm_node_rppmmmmmmmmEndArea24_checked, mmpm_node_rppmmmmmmmmEndArea25_checked, mmpm_node_rppmmmmmmmmEndArea26_checked, mmpm_node_rppmmmmmmmmEndArea27_checked, mmpm_node_rppmmmmmmmmEndArea28_checked, mmpm_node_rppmmmmmmmmEndArea29_checked, mmpm_node_rppmmmmmmmmEndArea30_checked, mmpm_node_rppmmmmmmmmEndArea31_checked, mmpm_node_rppmmmmmmmmEndArea32_checked, mmpm_node_rppmmmmmmmmEndArea33_checked]

theorem mmpm_node_rppmmmmmmmmEnd_checked : mmpm_node_rppmmmmmmmmEnd.check .mmpm mmpm_node_rppmmmmmmmmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmmmmmmmEndSigns_checked mmpm_node_rppmmmmmmmmEndArea_checked
  rw [← mmpm_node_rppmmmmmmmmEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmmmmmmm : Branch :=
  .area mmpm_node_rppmmmmmmmmEnd

theorem mmpm_node_rppmmmmmmmm_checked : mmpm_node_rppmmmmmmmm.check .mmpm [((mkRat (131237) 250000), (mkRat (228639) 250000)), ((mkRat (131237) 250000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (6296) 15625), (mkRat (359717) 500000)), ((mkRat (183433) 1000000), (mkRat (7937) 15625)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (43399) 62500), (mkRat (895749) 1000000)), ((mkRat (435173) 1000000), (mkRat (680027) 1000000)), ((mkRat (21441) 40000), (mkRat (687233) 1000000)), ((mkRat (336073) 500000), (mkRat (440141) 500000))] (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true := by
  change mmpm_node_rppmmmmmmmmEnd.check .mmpm mmpm_node_rppmmmmmmmmEndInput (Bracket.fact (2, 7, 8) false :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))) = true
  rw [mmpm_node_rppmmmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
