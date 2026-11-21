module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmmmmmmm of the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rpppmmmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (29359187143) 500000000000)),
    .box (0, 3, 8) true ((mkRat (-369545951691) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-414052060089) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-5903531283) 25000000000)),
    .box (0, 4, 8) false ((mkRat (-123865839079) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-72849185661) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-8016492219) 25000000000)),
    .box (1, 2, 9) true ((mkRat (-14313709361) 125000000000)),
    .box (1, 3, 8) true ((mkRat (-481982543) 4000000000)),
    .box (1, 3, 9) true ((mkRat (964794441) 25000000000)),
    .box (1, 6, 7) true ((mkRat (-20528983037) 100000000000)),
    .box (1, 6, 8) true ((mkRat (340832379) 50000000000)),
    .box (1, 7, 8) false ((mkRat (-64887937) 10000000000)),
    .box (2, 4, 8) false ((mkRat (-11075877279) 62500000000)),
    .box (2, 4, 9) false ((mkRat (11147816081) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-12752979087) 500000000000)),
    .box (2, 8, 9) true ((mkRat (42202548927) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (6391085757) 125000000000)),
    .box (4, 6, 8) true ((mkRat (9068290557) 250000000000)),
    .box (6, 8, 9) true ((mkRat (68786398221) 1000000000000)),
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(0, 2, 8), [6], 9, ((0, 8, 9), true)⟩ true ((mkRat (85643774491) 125000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (64081) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (178209261) 800000000))),
    (.floor (0, 1, 7) false, ((mkRat (56370966323) 100000000000))),
    (.floor (0, 1, 9) false, ((mkRat (3667547873) 12500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408897) 1000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (72849185661) 250000000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (3198406281) 25000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 7) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 1, 8) false .box, ((mkRat (204803155611) 250000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (85643774491) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (17510142831) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (209363570847) 250000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (770498678349) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (126381275181) 200000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (73121328541) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (524555120943) 1000000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (12090107169) 25000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [29, 4, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (479403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 8), [51, 41, 14], ⟨areaIndex (0, 3, 8), false, ((mkRat (359513) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [59, 33, 36], ⟨areaIndex (4, 6, 8), false, ((mkRat (272607) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 7, 8, 9⟩), [20, 29, 22, 28, 57], ⟨areaIndex (1, 7, 9), true, ((mkRat (4633) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [33, 18, 36, 17, 59], ⟨areaIndex (1, 2, 6), true, ((mkRat (52269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [37, 1, 24, 9, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 8, 9⟩), [30, 43, 34, 39, 61], ⟨areaIndex (2, 4, 9), true, ((mkRat (86253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [41, 66, 20, 46, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (77867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [18, 16, 29, 8, 49], ⟨areaIndex (2, 8, 9), true, ((mkRat (55229) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 71, 25, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (48549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 9⟩), [34, 45, 36, 72, 65], ⟨areaIndex (2, 8, 9), true, ((mkRat (134941) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [68, 15, 39, 3, 26, 11, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (145617) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [21, 15, 29, 11, 74, 14, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (91) 800))⟩⟩,
    ⟨.relation (.six 2 4 0 7 8 9), [14, 69, 46, 6, 15, 34, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (132039) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [68, 36, 23, 32, 19, 34, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (57627) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [63, 39, 29, 9, 76, 68, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (295593) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 38, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (15337) 100000))⟩⟩,
    ⟨.relation (.six 3 4 1 2 8 9), [18, 39, 73, 68, 29, 30, 61], ⟨areaIndex (1, 2, 9), true, ((mkRat (53923) 250000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [27, 39, 45, 68, 29, 77, 61], ⟨areaIndex (1, 6, 9), true, ((mkRat (99661) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [70, 39, 46, 68, 29, 37, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (36083) 200000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 46, 39, 14, 12, 41, 52], ⟨areaIndex (4, 7, 8), true, ((mkRat (44279) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [68, 46, 37, 29, 24, 75, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (50857) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [82, 78, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (35563) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 78, 79], ⟨areaIndex (0, 1, 8), true, ((mkRat (541963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [34, 50, 54], ⟨areaIndex (0, 2, 4), false, ((mkRat (165721) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 9, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [37, 9, 53], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [38, 9, 54], ⟨areaIndex (0, 3, 8), true, ((mkRat (97763) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 9, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (342101) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [31, 67, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (145269) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [75, 74, 29], ⟨areaIndex (1, 3, 8), true, ((mkRat (352367) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [82, 81, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (93269) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 75, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (1199) 4000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [84, 42, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (143857) 500000))⟩⟩,
    ⟨.support (.relation (.supportQuad (2, 8, 4, 1) [6, 9] true 2)) ⟨areaIndex (1, 2, 8), areaIndex (2, 4, 8), areaIndex (1, 2, 4), (mkRat (897) 1000)⟩, [18, 59], ⟨areaIndex (1, 2, 4), true, ((mkRat (128267) 1000000))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 4) [6, 8, 9] false), [58], ⟨areaIndex (2, 3, 7), true, ((mkRat (24733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [47, 19, 10, 2, 91, 26, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (11833) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [49, 29, 79, 78, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (142047) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [49, 29, 79, 78, 0, 57], ⟨areaIndex (1, 3, 9), false, ((mkRat (2307) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 2, 8, false⟩, [49, 29, 79, 78, 8, 18], ⟨areaIndex (2, 8, 9), true, ((mkRat (161601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [50, 36, 13, 7, 89, 98, 41], ⟨areaIndex (3, 6, 7), true, ((mkRat (184039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 1, 4, true⟩, [51, 41, 14, 90, 1, 68, 24], ⟨areaIndex (1, 4, 8), true, ((mkRat (50347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [64, 40, 13, 10, 1, 68, 104], ⟨areaIndex (1, 4, 6), true, ((mkRat (103679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [64, 40, 13, 10, 15, 95, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (119741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 102, 29, 80, 104, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (20977) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 1, false⟩, [56, 41, 70, 93, 47, 48], ⟨areaIndex (0, 1, 8), false, ((mkRat (819209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [57, 75, 29, 74, 24, 37, 83], ⟨areaIndex (4, 7, 9), true, ((mkRat (40167) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [59, 96, 36, 33, 97, 18], ⟨areaIndex (1, 2, 6), true, ((mkRat (5229) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 109, 95, 39, 19, 105, 94], ⟨areaIndex (1, 6, 9), true, ((mkRat (129499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [61, 107, 75, 39, 92, 97, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (261013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 3, true⟩, [62, 46, 75, 41, 51, 52], ⟨areaIndex (0, 3, 8), false, ((mkRat (345817) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 75, 41, 56, 101], ⟨areaIndex (1, 3, 8), false, ((mkRat (154983) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 75, 41, 68, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (107399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 75, 41, 20, 82], ⟨areaIndex (1, 7, 8), true, ((mkRat (33631) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 110, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (14529) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 75, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (62327) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [34, 1, 115, 6, 54], ⟨areaIndex (1, 2, 4), true, ((mkRat (32377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 100], ⟨areaIndex (1, 3, 4), true, ((mkRat (34127) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 79, 107, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (4051) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 121, 115, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (106353) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [120, 15, 39, 85, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (150429) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [118, 15, 122, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (1587) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [86, 39, 29, 9, 79, 120, 61], ⟨areaIndex (0, 1, 9), true, ((mkRat (314317) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 118, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (78579) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [116, 39, 46, 120, 29, 37, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (91553) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [9, 46, 39, 14, 91, 41, 52], ⟨areaIndex (4, 7, 8), true, ((mkRat (22981) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [127, 125, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (590423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 125, 126], ⟨areaIndex (0, 1, 8), true, ((mkRat (22579) 40000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [127, 111, 106], ⟨areaIndex (1, 6, 7), true, ((mkRat (216173) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 41, 128], ⟨areaIndex (3, 4, 8), false, ((mkRat (524479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 124, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (978) 3125))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [122, 99, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (317683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 126, 125, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (140971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 126, 125, 0, 114], ⟨areaIndex (1, 3, 9), false, ((mkRat (357879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 120, 115], ⟨areaIndex (1, 4, 6), true, ((mkRat (843) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [113, 40, 13, 10, 15, 133, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (7661) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 122, 126, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (41417) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 139, 29, 112, 115, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (53429) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [114, 124, 29, 123, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (51301) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [59, 134, 36, 33, 119, 18], ⟨areaIndex (1, 2, 6), true, ((mkRat (52369) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 141, 133, 39, 19, 137, 131], ⟨areaIndex (1, 6, 9), true, ((mkRat (2144) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [132, 140, 124, 39, 117, 119, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (13121) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 124, 41, 56, 136], ⟨areaIndex (1, 3, 8), false, ((mkRat (61777) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 124, 41, 120, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (107929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 124, 41, 20, 127], ⟨areaIndex (1, 7, 8), true, ((mkRat (5271) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 142, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (145369) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 124, 140], ⟨areaIndex (3, 4, 8), true, ((mkRat (163409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [34, 1, 146, 6, 54], ⟨areaIndex (1, 2, 4), true, ((mkRat (64883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 135], ⟨areaIndex (1, 3, 4), true, ((mkRat (85969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 7, 8⟩), [34, 88, 128, 6, 58], ⟨areaIndex (0, 4, 8), true, ((mkRat (130841) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 126, 140, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (165837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 153, 146, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (26749) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [151, 15, 39, 129, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (152749) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [149, 15, 154, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (32257) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [130, 39, 29, 9, 126, 151, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (159989) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 149, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (3973) 25000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [147, 39, 46, 151, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (36691) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [159, 157, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (596433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 157, 158], ⟨areaIndex (0, 1, 8), true, ((mkRat (285949) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [159, 143, 138], ⟨areaIndex (1, 6, 7), true, ((mkRat (443247) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 156, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (78757) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [154, 99, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (159163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 158, 157, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (561883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 158, 157, 0, 145], ⟨areaIndex (1, 3, 9), false, ((mkRat (355049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 151, 146], ⟨areaIndex (1, 4, 6), true, ((mkRat (105621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [113, 40, 13, 10, 15, 163, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (61427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 154, 158, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (167343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 169, 29, 144, 146, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (107207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [145, 156, 29, 155, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (102969) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [59, 164, 36, 33, 150, 18], ⟨areaIndex (1, 2, 6), true, ((mkRat (104771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 171, 163, 39, 19, 167, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (13861) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [132, 170, 156, 39, 148, 150, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (262719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 156, 41, 56, 166], ⟨areaIndex (1, 3, 8), false, ((mkRat (308613) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 156, 41, 151, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (5409) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 156, 41, 20, 159], ⟨areaIndex (1, 7, 8), true, ((mkRat (168739) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 172, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (290771) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 156, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (65847) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [34, 1, 176, 6, 54], ⟨areaIndex (1, 2, 4), true, ((mkRat (129889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 165], ⟨areaIndex (1, 3, 4), true, ((mkRat (3451) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 158, 170, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (167413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 182, 176, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (107271) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [181, 15, 39, 160, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (76713) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [179, 15, 183, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (129497) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [161, 39, 29, 9, 158, 181, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (322057) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 179, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (159201) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [177, 39, 46, 181, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (22947) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [188, 186, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (598633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 186, 187], ⟨areaIndex (0, 1, 8), true, ((mkRat (287129) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [188, 173, 168], ⟨areaIndex (1, 6, 7), true, ((mkRat (5563) 12500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 185, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (315497) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [183, 99, 45], ⟨areaIndex (4, 6, 8), true, ((mkRat (318601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 187, 186, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (140391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 187, 186, 0, 175], ⟨areaIndex (1, 3, 9), false, ((mkRat (17723) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 181, 176], ⟨areaIndex (1, 4, 6), true, ((mkRat (105737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [113, 40, 13, 10, 15, 192, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (122917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 183, 187, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (167667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 198, 29, 174, 176, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (107307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [175, 185, 29, 184, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (206137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [59, 193, 36, 33, 180, 18], ⟨areaIndex (1, 2, 6), true, ((mkRat (104787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 200, 192, 39, 19, 196, 191], ⟨areaIndex (1, 6, 9), true, ((mkRat (138871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [132, 199, 185, 39, 178, 180, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (16427) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 185, 41, 56, 195], ⟨areaIndex (1, 3, 8), false, ((mkRat (617113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 185, 41, 181, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (108297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 185, 41, 20, 188], ⟨areaIndex (1, 7, 8), true, ((mkRat (168763) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [31, 201, 19], ⟨areaIndex (1, 2, 3), true, ((mkRat (290787) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 185, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (82451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [34, 1, 205, 6, 54], ⟨areaIndex (1, 2, 4), true, ((mkRat (64973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 194], ⟨areaIndex (1, 3, 4), true, ((mkRat (21581) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 187, 199, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (167679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 211, 205, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (53667) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [210, 15, 39, 189, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (7683) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [208, 15, 212, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (64803) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [190, 39, 29, 9, 187, 210, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (161299) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 208, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (159267) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [206, 39, 46, 210, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (183597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [217, 215, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (119839) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 215, 216], ⟨areaIndex (0, 1, 8), true, ((mkRat (114973) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [217, 202, 197], ⟨areaIndex (1, 6, 7), true, ((mkRat (89077) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 214, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (157803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 216, 215, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (561489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 216, 215, 0, 204], ⟨areaIndex (1, 3, 9), false, ((mkRat (88583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 210, 205], ⟨areaIndex (1, 4, 6), true, ((mkRat (52883) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [113, 40, 13, 10, 15, 221, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (30733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 212, 216, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (167743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 226, 29, 203, 205, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (107343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [204, 214, 29, 213, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (12887) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 228, 221, 39, 19, 224, 220], ⟨areaIndex (1, 6, 9), true, ((mkRat (34731) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [132, 227, 214, 39, 207, 209, 18], ⟨areaIndex (1, 2, 9), true, ((mkRat (131441) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 214, 41, 56, 223], ⟨areaIndex (1, 3, 8), false, ((mkRat (9642) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 214, 41, 210, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (27079) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 214, 41, 20, 217], ⟨areaIndex (1, 7, 8), true, ((mkRat (168767) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 214, 227], ⟨areaIndex (3, 4, 8), true, ((mkRat (329949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 222], ⟨areaIndex (1, 3, 4), true, ((mkRat (172671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 216, 227, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (83873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 236, 232, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (26837) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [235, 15, 39, 218, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (3843) 25000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [234, 15, 237, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (4051) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [219, 39, 29, 9, 216, 235, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (161367) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 234, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (159283) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [233, 39, 46, 235, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (91801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [242, 240, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (74917) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 240, 241], ⟨areaIndex (0, 1, 8), true, ((mkRat (575017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [242, 229, 225], ⟨areaIndex (1, 6, 7), true, ((mkRat (222729) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 239, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (19727) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 241, 240, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (561471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 241, 240, 0, 231], ⟨areaIndex (1, 3, 9), false, ((mkRat (354303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 235, 232], ⟨areaIndex (1, 4, 6), true, ((mkRat (26443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 7, 9, false⟩, [113, 40, 13, 10, 15, 246, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (15367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 237, 241, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (167761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 9, 4, 8, true⟩, [55, 251, 29, 230, 232, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (2147) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [231, 239, 29, 238, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (103103) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 253, 246, 39, 19, 249, 245], ⟨areaIndex (1, 6, 9), true, ((mkRat (17367) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 239, 41, 56, 248], ⟨areaIndex (1, 3, 8), false, ((mkRat (617083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 239, 41, 235, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (108321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, true⟩, [62, 46, 239, 41, 20, 242], ⟨areaIndex (1, 7, 8), true, ((mkRat (2637) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 239, 252], ⟨areaIndex (3, 4, 8), true, ((mkRat (164991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 247], ⟨areaIndex (1, 3, 4), true, ((mkRat (172677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [34, 241, 252, 8, 54], ⟨areaIndex (2, 8, 9), true, ((mkRat (83881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 260, 256, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (107351) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [259, 15, 39, 243, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (30747) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [258, 15, 261, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (129637) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [244, 39, 29, 9, 241, 259, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (20173) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 258, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (159287) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [257, 39, 46, 259, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (183603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [266, 264, 15], ⟨areaIndex (0, 1, 7), true, ((mkRat (599371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 264, 265], ⟨areaIndex (0, 1, 8), true, ((mkRat (115011) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [266, 254, 250], ⟨areaIndex (1, 6, 7), true, ((mkRat (17819) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 263, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (82497) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 263, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (315637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 0, 4, false⟩, [108, 29, 265, 264, 1, 54], ⟨areaIndex (0, 4, 9), false, ((mkRat (280733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 1, 3, true⟩, [108, 29, 265, 264, 0, 255], ⟨areaIndex (1, 3, 9), false, ((mkRat (354297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 259, 256], ⟨areaIndex (1, 4, 6), true, ((mkRat (105773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 8, false⟩, [54, 261, 265, 91, 8, 34], ⟨areaIndex (2, 8, 9), true, ((mkRat (33553) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [255, 263, 29, 262, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (206209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 276, 271, 39, 19, 274, 269], ⟨areaIndex (1, 6, 9), true, ((mkRat (69469) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, true⟩, [62, 46, 263, 41, 56, 273], ⟨areaIndex (1, 3, 8), false, ((mkRat (308541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 4, true⟩, [62, 46, 263, 41, 259, 24, 26], ⟨areaIndex (1, 4, 8), true, ((mkRat (54161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 26, 9, 272], ⟨areaIndex (1, 3, 4), true, ((mkRat (86339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [34, 29, 275, 279, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (13419) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [280, 15, 39, 267, 26, 89, 53], ⟨areaIndex (1, 3, 9), true, ((mkRat (153739) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [270, 15, 281, 89, 39, 14, 53], ⟨areaIndex (3, 8, 9), true, ((mkRat (129639) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [268, 39, 29, 9, 265, 280, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (40347) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [14, 39, 46, 9, 15, 270, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (19911) 125000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [257, 39, 46, 280, 29, 37, 132], ⟨areaIndex (1, 7, 9), true, ((mkRat (45901) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 284, 285], ⟨areaIndex (0, 1, 8), true, ((mkRat (71883) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [286, 277, 250], ⟨areaIndex (1, 6, 7), true, ((mkRat (222739) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 283, 281], ⟨areaIndex (3, 4, 8), true, ((mkRat (329991) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [41, 283, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (315639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [113, 40, 13, 10, 1, 280, 279], ⟨areaIndex (1, 4, 6), true, ((mkRat (52887) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 7, true⟩, [278, 283, 29, 282, 24, 37, 128], ⟨areaIndex (4, 7, 9), true, ((mkRat (20621) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [60, 292, 290, 39, 19, 291, 288], ⟨areaIndex (1, 6, 9), true, ((mkRat (138939) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [29, 293, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (324939) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [292, 99, 250], ⟨areaIndex (4, 6, 7), true, ((mkRat (111869) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [287, 39, 29, 9, 285, 280, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (161389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 296, 285], ⟨areaIndex (0, 1, 8), true, ((mkRat (287533) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [297, 39, 29, 9, 285, 280, 132], ⟨areaIndex (0, 1, 9), true, ((mkRat (322779) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [29, 298, 285], ⟨areaIndex (0, 1, 8), true, ((mkRat (575067) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 87 (0, 2, 4) true, [((mkRat (165721) 200000), []), (-1, [1])]⟩,
    ⟨.endpoint 103 (3, 6, 7) false, [((mkRat (-184039) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 295 (4, 6, 7) true, [((mkRat (-111869) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 128 (4, 7, 8) false, [((mkRat (-22981) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 289 (3, 4, 8) false, [((mkRat (-1329991) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 299 (0, 1, 8) false, [((mkRat (-575067) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 290 (3, 7, 9) true, [((mkRat (-315639) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 29 (1, 8, 9) false, [((mkRat (-93) 1000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 33 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 36 (2, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 152 (0, 4, 8) false, [((mkRat (-130841) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 2, 8) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 34 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 37 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 24 (1, 4, 7) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 7 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 46 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 35 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 294 (1, 6, 8) true, [((mkRat (-324939) 1000000), []), (-1, [0, 6]), (1, [0, 10]), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 45 (6, 8, 9) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [6, 13]), (-1, [7, 10]), (1, [7, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, false, ((mkRat (165721) 200000))⟩,
    ⟨1, 6, false, ((mkRat (793687) 1000000))⟩,
    ⟨2, 7, false, ((mkRat (501871) 1000000))⟩,
    ⟨3, 11, false, ((mkRat (795341) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (169429) 250000))⟩,
    ⟨4, 11, true, ((mkRat (36177) 62500))⟩,
    ⟨5, 0, true, ((mkRat (128399) 200000))⟩,
    ⟨6, 12, false, ((mkRat (646159) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (28143) 50000))⟩,
    ⟨8, 13, false, ((mkRat (187449) 250000))⟩,
    ⟨9, 6, true, ((mkRat (347717) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (754043) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (130541) 1000000))⟩,
    ⟨12, 10, true, ((mkRat (89133) 125000))⟩,
    ⟨13, 10, true, ((mkRat (812139) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (121667) 200000))⟩,
    ⟨14, 1, false, ((mkRat (36913) 62500))⟩,
    ⟨14, 3, false, ((mkRat (74223) 500000))⟩,
    ⟨14, 10, true, ((mkRat (2683) 3125))⟩,
    ⟨14, 11, true, ((mkRat (674287) 1000000))⟩,
    ⟨15, 2, true, ((mkRat (19683) 125000))⟩,
    ⟨16, 8, true, ((mkRat (92539) 100000))⟩,
    ⟨16, 9, true, ((mkRat (930023) 1000000))⟩,
    ⟨17, 0, false, ((mkRat (452197) 500000))⟩,
    ⟨18, 7, true, ((mkRat (19683) 125000))⟩,
    ⟨19, 8, true, ((mkRat (949367) 1000000))⟩,
    ⟨19, 10, false, ((mkRat (889619) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (646419) 1000000))⟩,
    ⟨6, 12, false, ((mkRat (625371) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (95767) 200000))⟩,
    ⟨7, 13, true, ((mkRat (612359) 1000000))⟩,
    ⟨20, 11, false, ((mkRat (770581) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (727831) 1000000))⟩,
    ⟨21, 6, false, ((mkRat (177883) 250000))⟩,
    ⟨10, 6, false, ((mkRat (675239) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (788213) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (121709) 250000))⟩,
    ⟨14, 1, false, ((mkRat (255561) 500000))⟩,
    ⟨14, 3, false, ((mkRat (66061) 500000))⟩,
    ⟨14, 10, true, ((mkRat (433083) 500000))⟩,
    ⟨14, 11, true, ((mkRat (694241) 1000000))⟩,
    ⟨15, 2, true, ((mkRat (2843) 15625))⟩,
    ⟨23, 3, true, ((mkRat (102831) 1000000))⟩,
    ⟨16, 2, false, ((mkRat (28307) 125000))⟩,
    ⟨16, 8, true, ((mkRat (951191) 1000000))⟩,
    ⟨16, 9, true, ((mkRat (119437) 125000))⟩,
    ⟨17, 0, false, ((mkRat (450721) 500000))⟩,
    ⟨18, 7, true, ((mkRat (2843) 15625))⟩,
    ⟨19, 8, true, ((mkRat (38713) 40000))⟩,
    ⟨19, 10, false, ((mkRat (177263) 200000))⟩,
    ⟨6, 12, false, ((mkRat (153539) 250000))⟩,
    ⟨7, 12, true, ((mkRat (515009) 1000000))⟩,
    ⟨7, 13, true, ((mkRat (637427) 1000000))⟩,
    ⟨20, 11, false, ((mkRat (745627) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (148661) 250000))⟩,
    ⟨24, 7, false, ((mkRat (473901) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (28239) 40000))⟩,
    ⟨9, 6, true, ((mkRat (89213) 250000))⟩,
    ⟨21, 6, false, ((mkRat (328131) 500000))⟩,
    ⟨10, 6, false, ((mkRat (633277) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (815041) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (47209) 100000))⟩,
    ⟨14, 1, false, ((mkRat (227307) 500000))⟩,
    ⟨14, 3, false, ((mkRat (29607) 250000))⟩,
    ⟨14, 10, true, ((mkRat (174937) 200000))⟩,
    ⟨14, 11, true, ((mkRat (707631) 1000000))⟩,
    ⟨25, 7, false, ((mkRat (234069) 500000))⟩],
    [((mkRat (815041) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (227307) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (29607) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (89213) 250000), (mkRat (633277) 1000000)), ((mkRat (2843) 15625), (mkRat (234069) 500000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (174937) 200000), (mkRat (177263) 200000)), ((mkRat (707631) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (28239) 40000))]⟩⟩

def mmmm_node_rpppmmmmmmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-4817827961) 125000000000)),
    .box (0, 3, 8) true ((mkRat (-12672991259) 25000000000)),
    .box (0, 3, 9) true ((mkRat (-15711446823) 31250000000)),
    .box (0, 4, 6) false ((mkRat (-37676419117) 125000000000)),
    .box (0, 4, 8) false ((mkRat (-196595471411) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-4314017927) 10000000000)),
    .box (0, 7, 9) true ((mkRat (-890951451) 40000000000)),
    .box (0, 8, 9) true ((mkRat (-114165213707) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-132814809469) 200000000000)),
    .box (1, 2, 9) true ((mkRat (-339007639373) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-39658912941) 100000000000)),
    .box (1, 3, 9) true ((mkRat (-41804432437) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-77172608727) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-47082113597) 200000000000)),
    .box (1, 6, 9) true ((mkRat (-55960832581) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (-7601379449) 40000000000)),
    .box (2, 4, 8) false ((mkRat (-328983317683) 500000000000)),
    .box (2, 4, 9) false ((mkRat (-137344516711) 500000000000))],
   .unsigned (2, 7, 8) ((mkRat (2639183403) 500000000000)) ((mkRat (5118951277) 62500000000))⟩

def mmmm_node_rpppmmmmmmmStage0Input : Box := [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))]

def mmmm_node_rpppmmmmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))))

def mmmm_node_rpppmmmmmmmStage0SignData1 : List SignStep := (mmmm_node_rpppmmmmmmmStage0.signs.drop 0).take 8
def mmmm_node_rpppmmmmmmmStage0Facts1 : List SFact := mmmm_node_rpppmmmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmStage0Facts0
theorem mmmm_node_rpppmmmmmmmStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts0 mmmm_node_rpppmmmmmmmStage0SignData1 = some mmmm_node_rpppmmmmmmmStage0Facts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0SignData2 : List SignStep := (mmmm_node_rpppmmmmmmmStage0.signs.drop 8).take 8
def mmmm_node_rpppmmmmmmmStage0Facts2 : List SFact := mmmm_node_rpppmmmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmStage0Facts1
theorem mmmm_node_rpppmmmmmmmStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts1 mmmm_node_rpppmmmmmmmStage0SignData2 = some mmmm_node_rpppmmmmmmmStage0Facts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0SignData3 : List SignStep := (mmmm_node_rpppmmmmmmmStage0.signs.drop 16).take 8
def mmmm_node_rpppmmmmmmmStage0Facts3 : List SFact := mmmm_node_rpppmmmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmStage0Facts2
theorem mmmm_node_rpppmmmmmmmStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts2 mmmm_node_rpppmmmmmmmStage0SignData3 = some mmmm_node_rpppmmmmmmmStage0Facts3 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0SignData4 : List SignStep := (mmmm_node_rpppmmmmmmmStage0.signs.drop 24).take 2
def mmmm_node_rpppmmmmmmmStage0Facts4 : List SFact := mmmm_node_rpppmmmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmStage0Facts3
theorem mmmm_node_rpppmmmmmmmStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts3 mmmm_node_rpppmmmmmmmStage0SignData4 = some mmmm_node_rpppmmmmmmmStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts0 mmmm_node_rpppmmmmmmmStage0.signs = some mmmm_node_rpppmmmmmmmStage0Facts4 := by
  change replaySigns .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts0 (mmmm_node_rpppmmmmmmmStage0SignData1 ++ (mmmm_node_rpppmmmmmmmStage0SignData2 ++ (mmmm_node_rpppmmmmmmmStage0SignData3 ++ (mmmm_node_rpppmmmmmmmStage0SignData4)))) = some mmmm_node_rpppmmmmmmmStage0Facts4
  simp only [replaySigns_append, mmmm_node_rpppmmmmmmmStage0Signs1_checked, mmmm_node_rpppmmmmmmmStage0Signs2_checked, mmmm_node_rpppmmmmmmmStage0Signs3_checked, mmmm_node_rpppmmmmmmmStage0Signs4_checked, Option.bind_some]

theorem mmmm_node_rpppmmmmmmmStage0Seeds0_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds1_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds2_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds3_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds4_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds5_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds6_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds7_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Seeds_checked : mmmm_node_rpppmmmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmmStage0Seeds0_checked, mmmm_node_rpppmmmmmmmStage0Seeds1_checked, mmmm_node_rpppmmmmmmmStage0Seeds2_checked, mmmm_node_rpppmmmmmmmStage0Seeds3_checked, mmmm_node_rpppmmmmmmmStage0Seeds4_checked, mmmm_node_rpppmmmmmmmStage0Seeds5_checked, mmmm_node_rpppmmmmmmmStage0Seeds6_checked, mmmm_node_rpppmmmmmmmStage0Seeds7_checked]

def mmmm_node_rpppmmmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (64081) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (178209261) 800000000))⟩,
    ⟨17, true, ((mkRat (56370966323) 100000000000))⟩,
    ⟨19, true, ((mkRat (3667547873) 12500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408897) 1000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (72849185661) 250000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (3198406281) 25000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨17, false, ((mkRat (228639) 250000))⟩,
    ⟨18, false, ((mkRat (204803155611) 250000000000))⟩,
    ⟨28, false, ((mkRat (85643774491) 125000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (17510142831) 25000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (209363570847) 250000000000))⟩,
    ⟨128, false, ((mkRat (770498678349) 1000000000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨138, false, ((mkRat (126381275181) 200000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨248, false, ((mkRat (73121328541) 100000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨348, false, ((mkRat (524555120943) 1000000000000))⟩,
    ⟨379, false, ((mkRat (12090107169) 25000000000))⟩,
    ⟨18, true, ((mkRat (479403) 1000000))⟩,
    ⟨38, false, ((mkRat (359513) 500000))⟩,
    ⟨468, false, ((mkRat (272607) 500000))⟩,
    ⟨179, true, ((mkRat (4633) 40000))⟩,
    ⟨126, true, ((mkRat (52269) 500000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨249, true, ((mkRat (86253) 500000))⟩,
    ⟨178, true, ((mkRat (77867) 500000))⟩,
    ⟨289, true, ((mkRat (55229) 500000))⟩,
    ⟨489, true, ((mkRat (48549) 500000))⟩,
    ⟨289, true, ((mkRat (134941) 1000000))⟩,
    ⟨139, true, ((mkRat (145617) 1000000))⟩,
    ⟨389, true, ((mkRat (91) 800))⟩,
    ⟨89, true, ((mkRat (132039) 1000000))⟩,
    ⟨346, true, ((mkRat (57627) 500000))⟩,
    ⟨19, true, ((mkRat (295593) 1000000))⟩,
    ⟨89, true, ((mkRat (15337) 100000))⟩,
    ⟨129, true, ((mkRat (53923) 250000))⟩,
    ⟨169, true, ((mkRat (99661) 1000000))⟩,
    ⟨179, true, ((mkRat (36083) 200000))⟩,
    ⟨478, true, ((mkRat (44279) 250000))⟩,
    ⟨489, true, ((mkRat (50857) 500000))⟩,
    ⟨17, true, ((mkRat (35563) 62500))⟩,
    ⟨18, true, ((mkRat (541963) 1000000))⟩,
    ⟨24, false, ((mkRat (165721) 200000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨38, true, ((mkRat (97763) 250000))⟩,
    ⟨49, true, ((mkRat (342101) 1000000))⟩,
    ⟨123, true, ((mkRat (145269) 500000))⟩,
    ⟨138, true, ((mkRat (352367) 1000000))⟩,
    ⟨167, true, ((mkRat (93269) 250000))⟩,
    ⟨379, true, ((mkRat (1199) 4000))⟩,
    ⟨468, true, ((mkRat (143857) 500000))⟩,
    ⟨124, true, ((mkRat (128267) 1000000))⟩,
    ⟨237, true, ((mkRat (24733) 200000))⟩,
    ⟨469, true, ((mkRat (11833) 100000))⟩,
    ⟨49, false, ((mkRat (142047) 250000))⟩,
    ⟨139, false, ((mkRat (2307) 6250))⟩,
    ⟨289, true, ((mkRat (161601) 1000000))⟩,
    ⟨367, true, ((mkRat (184039) 1000000))⟩,
    ⟨148, true, ((mkRat (50347) 500000))⟩,
    ⟨146, true, ((mkRat (103679) 1000000))⟩,
    ⟨679, true, ((mkRat (119741) 1000000))⟩,
    ⟨489, true, ((mkRat (20977) 200000))⟩,
    ⟨18, false, ((mkRat (819209) 1000000))⟩,
    ⟨479, true, ((mkRat (40167) 200000))⟩,
    ⟨126, true, ((mkRat (5229) 50000))⟩,
    ⟨169, true, ((mkRat (129499) 1000000))⟩,
    ⟨129, true, ((mkRat (261013) 1000000))⟩,
    ⟨38, false, ((mkRat (345817) 500000))⟩,
    ⟨138, false, ((mkRat (154983) 250000))⟩,
    ⟨148, true, ((mkRat (107399) 1000000))⟩,
    ⟨178, true, ((mkRat (33631) 200000))⟩,
    ⟨123, true, ((mkRat (14529) 50000))⟩,
    ⟨348, true, ((mkRat (62327) 200000))⟩,
    ⟨124, true, ((mkRat (32377) 250000))⟩,
    ⟨134, true, ((mkRat (34127) 200000))⟩,
    ⟨289, true, ((mkRat (4051) 25000))⟩,
    ⟨489, true, ((mkRat (106353) 1000000))⟩,
    ⟨139, true, ((mkRat (150429) 1000000))⟩,
    ⟨389, true, ((mkRat (1587) 12500))⟩,
    ⟨19, true, ((mkRat (314317) 1000000))⟩,
    ⟨89, true, ((mkRat (78579) 500000))⟩,
    ⟨179, true, ((mkRat (91553) 500000))⟩,
    ⟨478, true, ((mkRat (22981) 125000))⟩,
    ⟨17, true, ((mkRat (590423) 1000000))⟩,
    ⟨18, true, ((mkRat (22579) 40000))⟩,
    ⟨167, true, ((mkRat (216173) 500000))⟩,
    ⟨348, false, ((mkRat (524479) 1000000))⟩,
    ⟨379, true, ((mkRat (978) 3125))⟩,
    ⟨468, true, ((mkRat (317683) 1000000))⟩,
    ⟨49, false, ((mkRat (140971) 250000))⟩,
    ⟨139, false, ((mkRat (357879) 1000000))⟩,
    ⟨146, true, ((mkRat (843) 8000))⟩,
    ⟨679, true, ((mkRat (7661) 62500))⟩,
    ⟨289, true, ((mkRat (41417) 250000))⟩,
    ⟨489, true, ((mkRat (53429) 500000))⟩,
    ⟨479, true, ((mkRat (51301) 250000))⟩,
    ⟨126, true, ((mkRat (52369) 500000))⟩,
    ⟨169, true, ((mkRat (2144) 15625))⟩,
    ⟨129, true, ((mkRat (13121) 50000))⟩,
    ⟨138, false, ((mkRat (61777) 100000))⟩,
    ⟨148, true, ((mkRat (107929) 1000000))⟩,
    ⟨178, true, ((mkRat (5271) 31250))⟩,
    ⟨123, true, ((mkRat (145369) 500000))⟩,
    ⟨348, true, ((mkRat (163409) 500000))⟩,
    ⟨124, true, ((mkRat (64883) 500000))⟩,
    ⟨134, true, ((mkRat (85969) 500000))⟩,
    ⟨48, true, ((mkRat (130841) 200000))⟩,
    ⟨289, true, ((mkRat (165837) 1000000))⟩,
    ⟨489, true, ((mkRat (26749) 250000))⟩,
    ⟨139, true, ((mkRat (152749) 1000000))⟩,
    ⟨389, true, ((mkRat (32257) 250000))⟩,
    ⟨19, true, ((mkRat (159989) 500000))⟩,
    ⟨89, true, ((mkRat (3973) 25000))⟩,
    ⟨179, true, ((mkRat (36691) 200000))⟩,
    ⟨17, true, ((mkRat (596433) 1000000))⟩,
    ⟨18, true, ((mkRat (285949) 500000))⟩,
    ⟨167, true, ((mkRat (443247) 1000000))⟩,
    ⟨379, true, ((mkRat (78757) 250000))⟩,
    ⟨468, true, ((mkRat (159163) 500000))⟩,
    ⟨49, false, ((mkRat (561883) 1000000))⟩,
    ⟨139, false, ((mkRat (355049) 1000000))⟩,
    ⟨146, true, ((mkRat (105621) 1000000))⟩,
    ⟨679, true, ((mkRat (61427) 500000))⟩,
    ⟨289, true, ((mkRat (167343) 1000000))⟩,
    ⟨489, true, ((mkRat (107207) 1000000))⟩,
    ⟨479, true, ((mkRat (102969) 500000))⟩,
    ⟨126, true, ((mkRat (104771) 1000000))⟩,
    ⟨169, true, ((mkRat (13861) 100000))⟩,
    ⟨129, true, ((mkRat (262719) 1000000))⟩,
    ⟨138, false, ((mkRat (308613) 500000))⟩,
    ⟨148, true, ((mkRat (5409) 50000))⟩,
    ⟨178, true, ((mkRat (168739) 1000000))⟩,
    ⟨123, true, ((mkRat (290771) 1000000))⟩,
    ⟨348, true, ((mkRat (65847) 200000))⟩,
    ⟨124, true, ((mkRat (129889) 1000000))⟩,
    ⟨134, true, ((mkRat (3451) 20000))⟩,
    ⟨289, true, ((mkRat (167413) 1000000))⟩,
    ⟨489, true, ((mkRat (107271) 1000000))⟩,
    ⟨139, true, ((mkRat (76713) 500000))⟩,
    ⟨389, true, ((mkRat (129497) 1000000))⟩,
    ⟨19, true, ((mkRat (322057) 1000000))⟩,
    ⟨89, true, ((mkRat (159201) 1000000))⟩,
    ⟨179, true, ((mkRat (22947) 125000))⟩,
    ⟨17, true, ((mkRat (598633) 1000000))⟩,
    ⟨18, true, ((mkRat (287129) 500000))⟩,
    ⟨167, true, ((mkRat (5563) 12500))⟩,
    ⟨379, true, ((mkRat (315497) 1000000))⟩,
    ⟨468, true, ((mkRat (318601) 1000000))⟩,
    ⟨49, false, ((mkRat (140391) 250000))⟩,
    ⟨139, false, ((mkRat (17723) 50000))⟩,
    ⟨146, true, ((mkRat (105737) 1000000))⟩,
    ⟨679, true, ((mkRat (122917) 1000000))⟩,
    ⟨289, true, ((mkRat (167667) 1000000))⟩,
    ⟨489, true, ((mkRat (107307) 1000000))⟩,
    ⟨479, true, ((mkRat (206137) 1000000))⟩,
    ⟨126, true, ((mkRat (104787) 1000000))⟩,
    ⟨169, true, ((mkRat (138871) 1000000))⟩,
    ⟨129, true, ((mkRat (16427) 62500))⟩,
    ⟨138, false, ((mkRat (617113) 1000000))⟩,
    ⟨148, true, ((mkRat (108297) 1000000))⟩,
    ⟨178, true, ((mkRat (168763) 1000000))⟩,
    ⟨123, true, ((mkRat (290787) 1000000))⟩,
    ⟨348, true, ((mkRat (82451) 250000))⟩,
    ⟨124, true, ((mkRat (64973) 500000))⟩,
    ⟨134, true, ((mkRat (21581) 125000))⟩,
    ⟨289, true, ((mkRat (167679) 1000000))⟩,
    ⟨489, true, ((mkRat (53667) 500000))⟩,
    ⟨139, true, ((mkRat (7683) 50000))⟩,
    ⟨389, true, ((mkRat (64803) 500000))⟩,
    ⟨19, true, ((mkRat (161299) 500000))⟩,
    ⟨89, true, ((mkRat (159267) 1000000))⟩,
    ⟨179, true, ((mkRat (183597) 1000000))⟩,
    ⟨17, true, ((mkRat (119839) 200000))⟩,
    ⟨18, true, ((mkRat (114973) 200000))⟩,
    ⟨167, true, ((mkRat (89077) 200000))⟩,
    ⟨379, true, ((mkRat (157803) 500000))⟩,
    ⟨49, false, ((mkRat (561489) 1000000))⟩,
    ⟨139, false, ((mkRat (88583) 250000))⟩,
    ⟨146, true, ((mkRat (52883) 500000))⟩,
    ⟨679, true, ((mkRat (30733) 250000))⟩,
    ⟨289, true, ((mkRat (167743) 1000000))⟩,
    ⟨489, true, ((mkRat (107343) 1000000))⟩,
    ⟨479, true, ((mkRat (12887) 62500))⟩,
    ⟨169, true, ((mkRat (34731) 250000))⟩,
    ⟨129, true, ((mkRat (131441) 500000))⟩,
    ⟨138, false, ((mkRat (9642) 15625))⟩,
    ⟨148, true, ((mkRat (27079) 250000))⟩,
    ⟨178, true, ((mkRat (168767) 1000000))⟩,
    ⟨348, true, ((mkRat (329949) 1000000))⟩,
    ⟨134, true, ((mkRat (172671) 1000000))⟩,
    ⟨289, true, ((mkRat (83873) 500000))⟩,
    ⟨489, true, ((mkRat (26837) 250000))⟩,
    ⟨139, true, ((mkRat (3843) 25000))⟩,
    ⟨389, true, ((mkRat (4051) 31250))⟩,
    ⟨19, true, ((mkRat (161367) 500000))⟩,
    ⟨89, true, ((mkRat (159283) 1000000))⟩,
    ⟨179, true, ((mkRat (91801) 500000))⟩,
    ⟨17, true, ((mkRat (74917) 125000))⟩,
    ⟨18, true, ((mkRat (575017) 1000000))⟩,
    ⟨167, true, ((mkRat (222729) 500000))⟩,
    ⟨379, true, ((mkRat (19727) 62500))⟩,
    ⟨49, false, ((mkRat (561471) 1000000))⟩,
    ⟨139, false, ((mkRat (354303) 1000000))⟩,
    ⟨146, true, ((mkRat (26443) 250000))⟩,
    ⟨679, true, ((mkRat (15367) 125000))⟩,
    ⟨289, true, ((mkRat (167761) 1000000))⟩,
    ⟨489, true, ((mkRat (2147) 20000))⟩,
    ⟨479, true, ((mkRat (103103) 500000))⟩,
    ⟨169, true, ((mkRat (17367) 125000))⟩,
    ⟨138, false, ((mkRat (617083) 1000000))⟩,
    ⟨148, true, ((mkRat (108321) 1000000))⟩,
    ⟨178, true, ((mkRat (2637) 15625))⟩,
    ⟨348, true, ((mkRat (164991) 500000))⟩,
    ⟨134, true, ((mkRat (172677) 1000000))⟩,
    ⟨289, true, ((mkRat (83881) 500000))⟩,
    ⟨489, true, ((mkRat (107351) 1000000))⟩,
    ⟨139, true, ((mkRat (30747) 200000))⟩,
    ⟨389, true, ((mkRat (129637) 1000000))⟩,
    ⟨19, true, ((mkRat (20173) 62500))⟩,
    ⟨89, true, ((mkRat (159287) 1000000))⟩,
    ⟨179, true, ((mkRat (183603) 1000000))⟩,
    ⟨17, true, ((mkRat (599371) 1000000))⟩,
    ⟨18, true, ((mkRat (115011) 200000))⟩,
    ⟨167, true, ((mkRat (17819) 40000))⟩,
    ⟨348, true, ((mkRat (82497) 250000))⟩,
    ⟨379, true, ((mkRat (315637) 1000000))⟩,
    ⟨49, false, ((mkRat (280733) 500000))⟩,
    ⟨139, false, ((mkRat (354297) 1000000))⟩,
    ⟨146, true, ((mkRat (105773) 1000000))⟩,
    ⟨289, true, ((mkRat (33553) 200000))⟩,
    ⟨479, true, ((mkRat (206209) 1000000))⟩,
    ⟨169, true, ((mkRat (69469) 500000))⟩,
    ⟨138, false, ((mkRat (308541) 500000))⟩,
    ⟨148, true, ((mkRat (54161) 500000))⟩,
    ⟨134, true, ((mkRat (86339) 500000))⟩,
    ⟨489, true, ((mkRat (13419) 125000))⟩,
    ⟨139, true, ((mkRat (153739) 1000000))⟩,
    ⟨389, true, ((mkRat (129639) 1000000))⟩,
    ⟨19, true, ((mkRat (40347) 125000))⟩,
    ⟨89, true, ((mkRat (19911) 125000))⟩,
    ⟨179, true, ((mkRat (45901) 250000))⟩,
    ⟨18, true, ((mkRat (71883) 125000))⟩,
    ⟨167, true, ((mkRat (222739) 500000))⟩,
    ⟨348, true, ((mkRat (329991) 1000000))⟩,
    ⟨379, true, ((mkRat (315639) 1000000))⟩,
    ⟨146, true, ((mkRat (52887) 500000))⟩,
    ⟨479, true, ((mkRat (20621) 100000))⟩,
    ⟨169, true, ((mkRat (138939) 1000000))⟩,
    ⟨168, true, ((mkRat (324939) 1000000))⟩,
    ⟨467, true, ((mkRat (111869) 250000))⟩,
    ⟨19, true, ((mkRat (161389) 500000))⟩,
    ⟨18, true, ((mkRat (287533) 500000))⟩,
    ⟨19, true, ((mkRat (322779) 1000000))⟩,
    ⟨18, true, ((mkRat (575067) 1000000))⟩]
theorem mmmm_node_rpppmmmmmmmStage0Records_eq : mmmm_node_rpppmmmmmmmStage0Records = mmmm_node_rpppmmmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rpppmmmmmmmStage0Area0_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area1_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area2_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area3_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area4_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area5_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area6_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area7_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area8_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area9_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area10_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area11_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area12_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area13_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area14_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area15_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area16_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area17_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area18_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area19_checked :
    mmmm_node_rpppmmmmmmmStage0.area.checkSlice .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records (228,9) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Area_checked :
    mmmm_node_rpppmmmmmmmStage0.area.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rpppmmmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 9)] mmmm_node_rpppmmmmmmmStage0Records_eq (by decide +kernel) mmmm_node_rpppmmmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmmStage0Area0_checked, mmmm_node_rpppmmmmmmmStage0Area1_checked, mmmm_node_rpppmmmmmmmStage0Area2_checked, mmmm_node_rpppmmmmmmmStage0Area3_checked, mmmm_node_rpppmmmmmmmStage0Area4_checked, mmmm_node_rpppmmmmmmmStage0Area5_checked, mmmm_node_rpppmmmmmmmStage0Area6_checked, mmmm_node_rpppmmmmmmmStage0Area7_checked, mmmm_node_rpppmmmmmmmStage0Area8_checked, mmmm_node_rpppmmmmmmmStage0Area9_checked, mmmm_node_rpppmmmmmmmStage0Area10_checked, mmmm_node_rpppmmmmmmmStage0Area11_checked, mmmm_node_rpppmmmmmmmStage0Area12_checked, mmmm_node_rpppmmmmmmmStage0Area13_checked, mmmm_node_rpppmmmmmmmStage0Area14_checked, mmmm_node_rpppmmmmmmmStage0Area15_checked, mmmm_node_rpppmmmmmmmStage0Area16_checked, mmmm_node_rpppmmmmmmmStage0Area17_checked, mmmm_node_rpppmmmmmmmStage0Area18_checked, mmmm_node_rpppmmmmmmmStage0Area19_checked]

theorem mmmm_node_rpppmmmmmmmStage0Factors0_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Factors1_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Factors2_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Factors3_checked :
    (listSlice mmmm_node_rpppmmmmmmmStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Factors_checked : mmmm_node_rpppmmmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rpppmmmmmmmStage0Factors0_checked, mmmm_node_rpppmmmmmmmStage0Factors1_checked, mmmm_node_rpppmmmmmmmStage0Factors2_checked, mmmm_node_rpppmmmmmmmStage0Factors3_checked]

def mmmm_node_rpppmmmmmmmStage0CutData1 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox1 : Box := [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (165721) 200000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (793687) 1000000)), ((mkRat (130523) 1000000), (mkRat (501871) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (169429) 250000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795341) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut1_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0CutData1 = some mmmm_node_rpppmmmmmmmStage0CutBox1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData2 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox2 : Box := [((mkRat (128399) 200000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (165721) 200000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (793687) 1000000)), ((mkRat (130523) 1000000), (mkRat (501871) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (169429) 250000), (mkRat (895749) 1000000)), ((mkRat (36177) 62500), (mkRat (795341) 1000000)), ((mkRat (57233) 125000), (mkRat (646159) 1000000)), ((mkRat (28143) 50000), (mkRat (187449) 250000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut2_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox1 mmmm_node_rpppmmmmmmmStage0CutData2 = some mmmm_node_rpppmmmmmmmStage0CutBox2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData3 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox3 : Box := [((mkRat (128399) 200000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (165721) 200000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (754043) 1000000)), ((mkRat (130541) 1000000), (mkRat (501871) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (812139) 1000000), (mkRat (895749) 1000000)), ((mkRat (36177) 62500), (mkRat (795341) 1000000)), ((mkRat (57233) 125000), (mkRat (646159) 1000000)), ((mkRat (28143) 50000), (mkRat (187449) 250000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut3_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox2 mmmm_node_rpppmmmmmmmStage0CutData3 = some mmmm_node_rpppmmmmmmmStage0CutBox3 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData4 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox4 : Box := [((mkRat (128399) 200000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (36913) 62500)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (74223) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (754043) 1000000)), ((mkRat (130541) 1000000), (mkRat (501871) 1000000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (2683) 3125), (mkRat (895749) 1000000)), ((mkRat (674287) 1000000), (mkRat (795341) 1000000)), ((mkRat (57233) 125000), (mkRat (646159) 1000000)), ((mkRat (28143) 50000), (mkRat (187449) 250000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut4_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox3 mmmm_node_rpppmmmmmmmStage0CutData4 = some mmmm_node_rpppmmmmmmmStage0CutBox4 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData5 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox5 : Box := [((mkRat (128399) 200000), (mkRat (452197) 500000)), ((mkRat (408897) 1000000), (mkRat (36913) 62500)), ((mkRat (19683) 125000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (74223) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (754043) 1000000)), ((mkRat (19683) 125000), (mkRat (501871) 1000000)), ((mkRat (92539) 100000), 1), ((mkRat (930023) 1000000), 1), ((mkRat (2683) 3125), (mkRat (895749) 1000000)), ((mkRat (674287) 1000000), (mkRat (795341) 1000000)), ((mkRat (57233) 125000), (mkRat (646159) 1000000)), ((mkRat (28143) 50000), (mkRat (187449) 250000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut5_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox4 mmmm_node_rpppmmmmmmmStage0CutData5 = some mmmm_node_rpppmmmmmmmStage0CutBox5 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData6 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox6 : Box := [((mkRat (646419) 1000000), (mkRat (452197) 500000)), ((mkRat (408897) 1000000), (mkRat (36913) 62500)), ((mkRat (19683) 125000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (74223) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (754043) 1000000)), ((mkRat (19683) 125000), (mkRat (501871) 1000000)), ((mkRat (949367) 1000000), 1), ((mkRat (930023) 1000000), 1), ((mkRat (2683) 3125), (mkRat (889619) 1000000)), ((mkRat (674287) 1000000), (mkRat (795341) 1000000)), ((mkRat (95767) 200000), (mkRat (625371) 1000000)), ((mkRat (28143) 50000), (mkRat (187449) 250000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut6_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox5 mmmm_node_rpppmmmmmmmStage0CutData6 = some mmmm_node_rpppmmmmmmmStage0CutBox6 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData7 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox7 : Box := [((mkRat (646419) 1000000), (mkRat (452197) 500000)), ((mkRat (408897) 1000000), (mkRat (36913) 62500)), ((mkRat (19683) 125000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (74223) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (675239) 1000000)), ((mkRat (19683) 125000), (mkRat (501871) 1000000)), ((mkRat (949367) 1000000), 1), ((mkRat (930023) 1000000), 1), ((mkRat (2683) 3125), (mkRat (889619) 1000000)), ((mkRat (674287) 1000000), (mkRat (770581) 1000000)), ((mkRat (95767) 200000), (mkRat (625371) 1000000)), ((mkRat (612359) 1000000), (mkRat (727831) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut7_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox6 mmmm_node_rpppmmmmmmmStage0CutData7 = some mmmm_node_rpppmmmmmmmStage0CutBox7 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData8 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox8 : Box := [((mkRat (788213) 1000000), (mkRat (452197) 500000)), ((mkRat (408897) 1000000), (mkRat (255561) 500000)), ((mkRat (19683) 125000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (66061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (675239) 1000000)), ((mkRat (19683) 125000), (mkRat (121709) 250000)), ((mkRat (949367) 1000000), 1), ((mkRat (930023) 1000000), 1), ((mkRat (433083) 500000), (mkRat (889619) 1000000)), ((mkRat (674287) 1000000), (mkRat (770581) 1000000)), ((mkRat (95767) 200000), (mkRat (625371) 1000000)), ((mkRat (612359) 1000000), (mkRat (727831) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut8_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox7 mmmm_node_rpppmmmmmmmStage0CutData8 = some mmmm_node_rpppmmmmmmmStage0CutBox8 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData9 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox9 : Box := [((mkRat (788213) 1000000), (mkRat (452197) 500000)), ((mkRat (408897) 1000000), (mkRat (255561) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (66061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (675239) 1000000)), ((mkRat (19683) 125000), (mkRat (121709) 250000)), ((mkRat (951191) 1000000), 1), ((mkRat (930023) 1000000), 1), ((mkRat (433083) 500000), (mkRat (889619) 1000000)), ((mkRat (694241) 1000000), (mkRat (770581) 1000000)), ((mkRat (95767) 200000), (mkRat (625371) 1000000)), ((mkRat (612359) 1000000), (mkRat (727831) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut9_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox8 mmmm_node_rpppmmmmmmmStage0CutData9 = some mmmm_node_rpppmmmmmmmStage0CutBox9 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData10 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox10 : Box := [((mkRat (788213) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (255561) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (66061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (675239) 1000000)), ((mkRat (2843) 15625), (mkRat (121709) 250000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (433083) 500000), (mkRat (177263) 200000)), ((mkRat (694241) 1000000), (mkRat (770581) 1000000)), ((mkRat (95767) 200000), (mkRat (625371) 1000000)), ((mkRat (612359) 1000000), (mkRat (727831) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut10_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox9 mmmm_node_rpppmmmmmmmStage0CutData10 = some mmmm_node_rpppmmmmmmmStage0CutBox10 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData11 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox11 : Box := [((mkRat (788213) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (255561) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (66061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (347717) 1000000), (mkRat (675239) 1000000)), ((mkRat (2843) 15625), (mkRat (121709) 250000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (433083) 500000), (mkRat (177263) 200000)), ((mkRat (694241) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (727831) 1000000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut11_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox10 mmmm_node_rpppmmmmmmmStage0CutData11 = some mmmm_node_rpppmmmmmmmStage0CutBox11 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData12 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox12 : Box := [((mkRat (788213) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (255561) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (66061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (89213) 250000), (mkRat (633277) 1000000)), ((mkRat (2843) 15625), (mkRat (473901) 1000000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (433083) 500000), (mkRat (177263) 200000)), ((mkRat (694241) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (28239) 40000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut12_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox11 mmmm_node_rpppmmmmmmmStage0CutData12 = some mmmm_node_rpppmmmmmmmStage0CutBox12 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData13 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 60).take 5
def mmmm_node_rpppmmmmmmmStage0CutBox13 : Box := [((mkRat (815041) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (227307) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (29607) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (89213) 250000), (mkRat (633277) 1000000)), ((mkRat (2843) 15625), (mkRat (47209) 100000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (174937) 200000), (mkRat (177263) 200000)), ((mkRat (694241) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (28239) 40000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut13_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox12 mmmm_node_rpppmmmmmmmStage0CutData13 = some mmmm_node_rpppmmmmmmmStage0CutBox13 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmStage0CutData14 : List Cut := (mmmm_node_rpppmmmmmmmStage0.coordinate.updates.drop 65).take 2
def mmmm_node_rpppmmmmmmmStage0CutBox14 : Box := [((mkRat (815041) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (227307) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (29607) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (89213) 250000), (mkRat (633277) 1000000)), ((mkRat (2843) 15625), (mkRat (234069) 500000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (174937) 200000), (mkRat (177263) 200000)), ((mkRat (707631) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (28239) 40000))]
theorem mmmm_node_rpppmmmmmmmStage0Cut14_checked : fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0CutBox13 mmmm_node_rpppmmmmmmmStage0CutData14 = some mmmm_node_rpppmmmmmmmStage0CutBox14 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmStage0Cuts_checked :
    fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0.coordinate.updates = some mmmm_node_rpppmmmmmmmStage0.coordinate.final := by
  let chunks := (mmmm_node_rpppmmmmmmmStage0CutData1 ++ (mmmm_node_rpppmmmmmmmStage0CutData2 ++ (mmmm_node_rpppmmmmmmmStage0CutData3 ++ (mmmm_node_rpppmmmmmmmStage0CutData4 ++ (mmmm_node_rpppmmmmmmmStage0CutData5 ++ (mmmm_node_rpppmmmmmmmStage0CutData6 ++ (mmmm_node_rpppmmmmmmmStage0CutData7 ++ (mmmm_node_rpppmmmmmmmStage0CutData8 ++ (mmmm_node_rpppmmmmmmmStage0CutData9 ++ (mmmm_node_rpppmmmmmmmStage0CutData10 ++ (mmmm_node_rpppmmmmmmmStage0CutData11 ++ (mmmm_node_rpppmmmmmmmStage0CutData12 ++ (mmmm_node_rpppmmmmmmmStage0CutData13 ++ (mmmm_node_rpppmmmmmmmStage0CutData14))))))))))))))
  have hUpdates : chunks = mmmm_node_rpppmmmmmmmStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rpppmmmmmmmStage0CutBox14 = mmmm_node_rpppmmmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0Input updates = some mmmm_node_rpppmmmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rpppmmmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rpppmmmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut1_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut2_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut3_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut4_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut5_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut6_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut7_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut8_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut9_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut10_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut11_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut12_checked (fastRefineBox_compose mmmm_node_rpppmmmmmmmStage0Cut13_checked (mmmm_node_rpppmmmmmmmStage0Cut14_checked)))))))))))))))

theorem mmmm_node_rpppmmmmmmmStage0Coordinate_checked :
    mmmm_node_rpppmmmmmmmStage0.coordinate.check .mmmm mmmm_node_rpppmmmmmmmStage0Input mmmm_node_rpppmmmmmmmStage0Facts4 mmmm_node_rpppmmmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rpppmmmmmmmStage0Factors_checked mmmm_node_rpppmmmmmmmStage0Cuts_checked

theorem mmmm_node_rpppmmmmmmmStage0_checked : mmmm_node_rpppmmmmmmmStage0.check .mmmm mmmm_node_rpppmmmmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true := by
  exact Stage.check_of_parts mmmm_node_rpppmmmmmmmStage0Signs_checked mmmm_node_rpppmmmmmmmStage0Area_checked (mmmm_node_rpppmmmmmmmStage0Records_eq ▸ mmmm_node_rpppmmmmmmmStage0Coordinate_checked)

def mmmm_node_rpppmmmmmmmEndInput : Box := [((mkRat (815041) 1000000), (mkRat (450721) 500000)), ((mkRat (408897) 1000000), (mkRat (227307) 500000)), ((mkRat (2843) 15625), (mkRat (28307) 125000)), ((mkRat (102831) 1000000), (mkRat (29607) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (89213) 250000), (mkRat (633277) 1000000)), ((mkRat (2843) 15625), (mkRat (234069) 500000)), ((mkRat (38713) 40000), 1), ((mkRat (119437) 125000), 1), ((mkRat (174937) 200000), (mkRat (177263) 200000)), ((mkRat (707631) 1000000), (mkRat (745627) 1000000)), ((mkRat (515009) 1000000), (mkRat (148661) 250000)), ((mkRat (637427) 1000000), (mkRat (28239) 40000))]

def mmmm_node_rpppmmmmmmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))))

def mmmm_node_rpppmmmmmmmEndSignData1 : List SignStep := (mmmm_node_rpppmmmmmmmEnd.signs.drop 0).take 8
def mmmm_node_rpppmmmmmmmEndFacts1 : List SFact := mmmm_node_rpppmmmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmEndFacts0
theorem mmmm_node_rpppmmmmmmmEndSigns1_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmEndInput mmmm_node_rpppmmmmmmmEndFacts0 mmmm_node_rpppmmmmmmmEndSignData1 = some mmmm_node_rpppmmmmmmmEndFacts1 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmEndSignData2 : List SignStep := (mmmm_node_rpppmmmmmmmEnd.signs.drop 8).take 8
def mmmm_node_rpppmmmmmmmEndFacts2 : List SFact := mmmm_node_rpppmmmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmEndFacts1
theorem mmmm_node_rpppmmmmmmmEndSigns2_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmEndInput mmmm_node_rpppmmmmmmmEndFacts1 mmmm_node_rpppmmmmmmmEndSignData2 = some mmmm_node_rpppmmmmmmmEndFacts2 := by
  decide +kernel

def mmmm_node_rpppmmmmmmmEndSignData3 : List SignStep := (mmmm_node_rpppmmmmmmmEnd.signs.drop 16).take 2
def mmmm_node_rpppmmmmmmmEndFacts3 : List SFact := mmmm_node_rpppmmmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rpppmmmmmmmEndFacts2
theorem mmmm_node_rpppmmmmmmmEndSigns3_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmEndInput mmmm_node_rpppmmmmmmmEndFacts2 mmmm_node_rpppmmmmmmmEndSignData3 = some mmmm_node_rpppmmmmmmmEndFacts3 := by
  decide +kernel

theorem mmmm_node_rpppmmmmmmmEndSigns_checked :
    replaySigns .mmmm mmmm_node_rpppmmmmmmmEndInput mmmm_node_rpppmmmmmmmEndFacts0 mmmm_node_rpppmmmmmmmEnd.signs = some mmmm_node_rpppmmmmmmmEndFacts3 := by
  change replaySigns .mmmm mmmm_node_rpppmmmmmmmEndInput mmmm_node_rpppmmmmmmmEndFacts0 (mmmm_node_rpppmmmmmmmEndSignData1 ++ (mmmm_node_rpppmmmmmmmEndSignData2 ++ (mmmm_node_rpppmmmmmmmEndSignData3))) = some mmmm_node_rpppmmmmmmmEndFacts3
  simp only [replaySigns_append, mmmm_node_rpppmmmmmmmEndSigns1_checked, mmmm_node_rpppmmmmmmmEndSigns2_checked, mmmm_node_rpppmmmmmmmEndSigns3_checked, Option.bind_some]

theorem mmmm_node_rpppmmmmmmmEnd_checked : mmmm_node_rpppmmmmmmmEnd.check .mmmm mmmm_node_rpppmmmmmmmEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true := by
  apply GeometricLeaf.check_of_parts mmmm_node_rpppmmmmmmmEndSigns_checked
  decide +kernel

def mmmm_node_rpppmmmmmmm : Branch :=
  .refine mmmm_node_rpppmmmmmmmStage0 (.geometry mmmm_node_rpppmmmmmmmEnd)

theorem mmmm_node_rpppmmmmmmm_checked : mmmm_node_rpppmmmmmmm.check .mmmm [((mkRat (64081) 100000), (mkRat (228639) 250000)), ((mkRat (408897) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2781) 8000), (mkRat (416023) 500000)), ((mkRat (130523) 1000000), (mkRat (50217) 100000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (13441) 20000), (mkRat (895749) 1000000)), ((mkRat (143319) 250000), (mkRat (795421) 1000000)), ((mkRat (57233) 125000), (mkRat (647671) 1000000)), ((mkRat (561359) 1000000), (mkRat (749839) 1000000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) = true := by
  change mmmm_node_rpppmmmmmmmStage0.check .mmmm mmmm_node_rpppmmmmmmmStage0Input (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm))))))))))) && (mmmm_node_rpppmmmmmmmEnd.check .mmmm mmmm_node_rpppmmmmmmmEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmmm)))))))))))) = true
  rw [mmmm_node_rpppmmmmmmmStage0_checked, mmmm_node_rpppmmmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
