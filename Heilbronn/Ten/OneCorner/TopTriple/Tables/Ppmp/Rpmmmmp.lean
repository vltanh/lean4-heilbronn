module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (779778553) 15625000000)),
    .box (0, 3, 9) true ((mkRat (-228909601669) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-17623094037) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-4465426211) 15625000000)),
    .box (0, 6, 8) true ((mkRat (51759077219) 1000000000000)),
    .box (0, 7, 9) true ((mkRat (-74387629351) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-206132164963) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-881868803) 15625000000)),
    .box (1, 6, 7) true ((mkRat (463291349) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-126679414883) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (17156249) 1953125000)),
    .box (2, 4, 9) false ((mkRat (-5623965059) 200000000000)),
    .box (2, 7, 9) true ((mkRat (-10134141037) 250000000000)),
    .box (3, 6, 8) false ((mkRat (147426587) 100000000000)),
    .box (3, 6, 9) false ((mkRat (172889121) 1953125000)),
    .box (4, 6, 7) true ((mkRat (-12239519319) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (38891437) 488281250)),
    .box (6, 7, 9) true ((mkRat (-61238817) 31250000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(6, 7, 9), [], 0, ((0, 6, 9), true)⟩ 0 2 true,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (262349939243) 500000000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (95711687721) 500000000000))),
    (.floor (0, 1, 3) false, ((mkRat (208559) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (179044355997) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (63510595239) 250000000000))),
    (.floor (0, 1, 9) false, ((mkRat (390213889) 1953125000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (458919) 1000000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (290836703817) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (29669907431) 31250000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (22609164909) 31250000000))),
    (.floor (0, 4, 8) false, ((mkRat (193377) 500000))),
    (.floor (0, 4, 9) false, ((mkRat (4465426211) 15625000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (8694543939) 62500000000))),
    (.floor (1, 2, 7) true, ((mkRat (373327117389) 1000000000000))),
    (.floor (1, 2, 8) true, ((mkRat (453008090163) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (85174613987) 500000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (224727) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (96258265749) 500000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (256984085861) 500000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (846353) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494372402827) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233385638761) 250000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (159875471207) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (953550533519) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (725820838363) 1000000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (362867189717) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (295385254401) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (382535808177) 500000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (56265876039) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (77750879219) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (262349939243) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (94641510691) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (355209) 500000))),
    (.cap (2, 7, 8) true .box, ((mkRat (473477160271) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (195250217493) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [36, 9, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (119209) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [53, 42, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (747543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [57, 18, 47], ⟨areaIndex (0, 7, 9), false, ((mkRat (107947) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [66, 44, 47], ⟨areaIndex (4, 8, 9), false, ((mkRat (204501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [31, 67, 32, 8, 65], ⟨areaIndex (0, 2, 6), true, ((mkRat (7423) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [31, 21, 32, 20, 65], ⟨areaIndex (1, 2, 6), true, ((mkRat (40577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [22, 11, 23, 10, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (115851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [30, 10, 38, 6, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (365921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [37, 12, 40, 10, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (35593) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [43, 2, 24, 14, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (2569) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [74, 14, 75, 7, 52], ⟨areaIndex (2, 4, 7), true, ((mkRat (87589) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [75, 15, 43, 10, 55], ⟨areaIndex (3, 4, 8), true, ((mkRat (349977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [40, 3, 26, 12, 57], ⟨areaIndex (1, 3, 7), true, ((mkRat (30629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [77, 17, 31, 14, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (194307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [35, 14, 44, 8, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (150437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [40, 14, 43, 12, 57], ⟨areaIndex (3, 4, 7), true, ((mkRat (199971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [35, 16, 44, 9, 69], ⟨areaIndex (2, 4, 9), true, ((mkRat (98921) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 9), [44, 6, 35, 10, 83, 12, 68], ⟨areaIndex (2, 4, 7), true, ((mkRat (5497) 12500))⟩⟩,
    ⟨.relation (.six 0 8 2 4 7 9), [84, 18, 44, 67, 35, 15, 57], ⟨areaIndex (2, 4, 9), true, ((mkRat (266141) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [82, 18, 44, 13, 41, 15, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (164119) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [14, 33, 44, 71, 16, 31, 69], ⟨areaIndex (2, 4, 6), true, ((mkRat (99743) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [10, 35, 86, 8, 16, 29, 68], ⟨areaIndex (2, 4, 7), true, ((mkRat (225579) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 6), [1, 32, 23, 67, 11, 21, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (238741) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 6 7), [23, 34, 39, 21, 79, 32, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (19611) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [71, 78, 32, 10, 67, 73, 61], ⟨areaIndex (0, 6, 8), true, ((mkRat (3143) 10000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 8), [31, 78, 34, 73, 32, 82, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (13419) 100000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [31, 86, 35, 73, 33, 82, 61], ⟨areaIndex (6, 7, 9), true, ((mkRat (53201) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 7 8), [34, 23, 26, 28, 21, 39, 59], ⟨areaIndex (3, 6, 8), true, ((mkRat (24579) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [67, 44, 36, 14, 18, 88, 66], ⟨areaIndex (0, 2, 9), true, ((mkRat (393311) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [91, 44, 46, 14, 18, 80, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (36679) 125000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [25, 44, 46, 76, 27, 80, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (8957) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [10, 92, 78, 17, 15, 39, 53], ⟨areaIndex (4, 6, 7), true, ((mkRat (52467) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [19, 47, 24, 35, 21, 44, 64], ⟨areaIndex (1, 7, 9), true, ((mkRat (114037) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 46, 73, 18, 11, 45, 54], ⟨areaIndex (3, 8, 9), true, ((mkRat (26951) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 11, 89], ⟨areaIndex (0, 1, 3), true, ((mkRat (424741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [74, 49, 52], ⟨areaIndex (0, 2, 4), false, ((mkRat (815341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [30, 49, 95], ⟨areaIndex (0, 3, 9), true, ((mkRat (239897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [31, 71, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (16723) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [36, 95, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (579311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 10, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (366013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [100, 53, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (176447) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 96, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (59929) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [81, 18, 47], ⟨areaIndex (0, 7, 8), true, ((mkRat (243437) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [31, 72, 90], ⟨areaIndex (1, 2, 7), true, ((mkRat (103049) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [27, 97, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (10291) 31250))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [28, 32, 94], ⟨areaIndex (2, 3, 8), true, ((mkRat (61779) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [87, 31, 98], ⟨areaIndex (2, 4, 7), true, ((mkRat (251177) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [85, 36, 45], ⟨areaIndex (2, 4, 8), true, ((mkRat (452141) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [31, 32, 92], ⟨areaIndex (2, 7, 8), true, ((mkRat (32019) 100000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [31, 33, 93], ⟨areaIndex (2, 7, 9), true, ((mkRat (146201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, false⟩, [50, 31, 17, 71, 102, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (378001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, false⟩, [50, 31, 17, 71, 51, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (658369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 7, true⟩, [50, 31, 17, 71, 14, 113], ⟨areaIndex (4, 6, 7), true, ((mkRat (221811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 8, true⟩, [50, 31, 17, 71, 15, 114, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (164913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 9, true⟩, [50, 31, 17, 71, 106, 85, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (173729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [53, 94, 108, 11, 10, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (526123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [53, 94, 108, 11, 2, 22, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (132723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 100, 18, 103, 2, 22, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (20141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, true⟩, [53, 100, 18, 103, 49, 62], ⟨areaIndex (2, 3, 9), false, ((mkRat (424479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 7, true⟩, [118, 46, 18, 96, 17, 57], ⟨areaIndex (0, 7, 9), false, ((mkRat (253783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [118, 46, 18, 96, 12, 39, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (59637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [118, 46, 18, 96, 15, 120], ⟨areaIndex (4, 8, 9), true, ((mkRat (50611) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [58, 28, 23, 72, 99, 116, 127], ⟨areaIndex (6, 7, 9), true, ((mkRat (71777) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [60, 47, 27, 99, 23, 39, 94], ⟨areaIndex (3, 6, 9), true, ((mkRat (49529) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [61, 73, 87, 28, 115, 40, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (40781) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 1, true⟩, [125, 130, 33, 28, 0, 101, 5], ⟨areaIndex (0, 1, 6), true, ((mkRat (122187) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [65, 131, 32, 31, 104, 105], ⟨areaIndex (0, 2, 6), true, ((mkRat (89741) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 8, false⟩, [65, 131, 32, 31, 51, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (328211) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [65, 131, 32, 31, 110, 21], ⟨areaIndex (1, 2, 6), true, ((mkRat (84971) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 3, 8, true⟩, [65, 131, 32, 31, 62, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (300311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 8, false⟩, [65, 131, 32, 31, 64, 66], ⟨areaIndex (4, 6, 8), false, ((mkRat (508041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [137, 46, 128, 121, 117, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (607291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [66, 47, 128, 44, 7, 104, 105], ⟨areaIndex (0, 2, 9), true, ((mkRat (422413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [66, 47, 128, 44, 19, 110, 21], ⟨areaIndex (1, 2, 9), true, ((mkRat (142327) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [66, 47, 128, 44, 123, 90, 111], ⟨areaIndex (1, 6, 9), true, ((mkRat (37161) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 47, 128, 44, 73, 39, 94], ⟨areaIndex (3, 6, 9), true, ((mkRat (105561) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (29669907431) 31250000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (3190730847) 3906250000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (4465426211) 15625000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (119929334199) 250000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (8894412131) 6250000000)⟩, [10, 138], ⟨areaIndex (0, 3, 9), true, ((mkRat (544277) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 11, 132], ⟨areaIndex (0, 1, 3), true, ((mkRat (215187) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [31, 133, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (182741) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [36, 139, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (608413) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [100, 143, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (12063) 15625))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [134, 18, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (235211) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [31, 135, 90], ⟨areaIndex (1, 2, 7), true, ((mkRat (41983) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [36, 140, 27], ⟨areaIndex (1, 2, 8), true, ((mkRat (235327) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [27, 141, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (74361) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [28, 33, 142], ⟨areaIndex (2, 3, 9), true, ((mkRat (291561) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [87, 31, 119], ⟨areaIndex (2, 4, 7), true, ((mkRat (514297) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [31, 32, 131], ⟨areaIndex (2, 7, 8), true, ((mkRat (87281) 250000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [31, 33, 129], ⟨areaIndex (2, 7, 9), true, ((mkRat (164777) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [128, 121, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (367951) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [44, 128, 47], ⟨areaIndex (4, 7, 8), true, ((mkRat (143611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [146, 10, 49, 56, 53], ⟨areaIndex (0, 2, 4), true, ((mkRat (469091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [31, 146, 32, 145, 65], ⟨areaIndex (0, 2, 6), true, ((mkRat (191291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [31, 150, 32, 149, 65], ⟨areaIndex (1, 2, 6), true, ((mkRat (43727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [152, 10, 86, 6, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (413837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [86, 12, 127, 10, 107], ⟨areaIndex (3, 4, 7), true, ((mkRat (9013) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [86, 2, 124, 10, 138], ⟨areaIndex (1, 3, 4), true, ((mkRat (91287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [44, 2, 124, 14, 138], ⟨areaIndex (1, 4, 7), true, ((mkRat (16777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [23, 108, 151, 11, 136], ⟨areaIndex (0, 1, 6), true, ((mkRat (26361) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [153, 17, 31, 14, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (55993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 9⟩), [155, 14, 44, 145, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (71961) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [156, 18, 15, 46, 134], ⟨areaIndex (4, 8, 9), true, ((mkRat (26731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [155, 106, 44, 139, 126], ⟨areaIndex (2, 4, 9), true, ((mkRat (315043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [167, 46, 18, 129, 148], ⟨areaIndex (7, 8, 9), true, ((mkRat (99511) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 9), [44, 6, 155, 10, 169, 12, 107], ⟨areaIndex (2, 4, 7), true, ((mkRat (36257) 62500))⟩⟩,
    ⟨.relation (.six 0 8 2 4 7 9), [171, 18, 44, 146, 155, 15, 57], ⟨areaIndex (2, 4, 9), true, ((mkRat (40991) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [162, 18, 44, 147, 127, 15, 57], ⟨areaIndex (3, 4, 9), true, ((mkRat (19137) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [12, 151, 40, 165, 109, 23, 53], ⟨areaIndex (1, 6, 7), true, ((mkRat (185881) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [14, 33, 44, 159, 106, 31, 126], ⟨areaIndex (2, 4, 6), true, ((mkRat (234677) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [10, 155, 173, 145, 106, 29, 107], ⟨areaIndex (2, 4, 7), true, ((mkRat (73831) 125000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 6), [144, 32, 23, 146, 11, 150, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (267539) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [14, 36, 44, 146, 106, 154, 126], ⟨areaIndex (2, 4, 8), true, ((mkRat (495799) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [164, 36, 44, 150, 124, 154, 64], ⟨areaIndex (1, 7, 9), true, ((mkRat (4021) 31250))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [157, 28, 154, 73, 178, 39, 63], ⟨areaIndex (3, 6, 8), true, ((mkRat (187) 1250))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [146, 44, 36, 14, 18, 176, 66], ⟨areaIndex (0, 2, 9), true, ((mkRat (457867) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [108, 44, 46, 14, 18, 166, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (21239) 62500))⟩⟩,
    ⟨.relation (.six 4 7 1 2 8 9), [150, 44, 36, 164, 27, 176, 66], ⟨areaIndex (1, 2, 9), true, ((mkRat (284719) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [10, 129, 173, 17, 106, 39, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (66639) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 170, 15, 127, 147, 44, 126], ⟨areaIndex (3, 4, 8), true, ((mkRat (418483) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 46, 73, 18, 11, 168, 117], ⟨areaIndex (3, 8, 9), true, ((mkRat (721) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [23, 11, 177], ⟨areaIndex (0, 1, 3), true, ((mkRat (453539) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [161, 49, 52], ⟨areaIndex (0, 2, 4), false, ((mkRat (30697) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [112, 49, 53], ⟨areaIndex (0, 2, 8), false, ((mkRat (163433) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [49, 146, 53], ⟨areaIndex (2, 3, 8), false, ((mkRat (517647) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [152, 49, 181], ⟨areaIndex (0, 3, 9), true, ((mkRat (556911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [152, 49, 107], ⟨areaIndex (0, 2, 9), false, ((mkRat (75843) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [31, 159, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (377291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [36, 181, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (643867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [185, 10, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (434377) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [173, 10, 107], ⟨areaIndex (0, 4, 9), true, ((mkRat (435019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [186, 191, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (794111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [186, 53, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (696343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [70, 138, 18], ⟨areaIndex (0, 4, 8), false, ((mkRat (89849) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 182, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (8216) 15625))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [167, 18, 170], ⟨areaIndex (0, 7, 8), true, ((mkRat (138079) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [31, 160, 174], ⟨areaIndex (1, 2, 7), true, ((mkRat (453789) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [36, 183, 27], ⟨areaIndex (1, 2, 8), true, ((mkRat (470719) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 8)), [28, 32, 180], ⟨areaIndex (2, 3, 8), true, ((mkRat (839) 2500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [63, 31, 184], ⟨areaIndex (2, 4, 6), false, ((mkRat (397577) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [175, 31, 184], ⟨areaIndex (2, 4, 7), true, ((mkRat (594233) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [168, 121, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (373653) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [44, 168, 170], ⟨areaIndex (4, 7, 8), true, ((mkRat (59887) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 23, 11, 177, 10, 163], ⟨areaIndex (3, 4, 6), true, ((mkRat (29279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, false⟩, [50, 31, 17, 159, 188, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (186833) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, false⟩, [50, 31, 17, 159, 189, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (317637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 9, true⟩, [50, 31, 17, 159, 196, 172, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (39479) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [52, 209, 122, 11, 201, 40, 208], ⟨areaIndex (6, 7, 8), true, ((mkRat (83411) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 1, true⟩, [53, 180, 200, 11, 187, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (140383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [53, 180, 200, 11, 2, 163, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (143453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 186, 18, 191, 2, 163, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (101923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 2, true⟩, [198, 142, 182, 11, 49, 192], ⟨areaIndex (0, 2, 6), false, ((mkRat (156309) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 7, true⟩, [211, 46, 18, 182, 17, 57], ⟨areaIndex (0, 7, 9), false, ((mkRat (99927) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 2, 4, false⟩, [211, 46, 18, 182, 158, 205, 64], ⟨areaIndex (2, 4, 9), false, ((mkRat (122987) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [211, 46, 18, 182, 12, 39, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (120229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [211, 46, 18, 182, 195, 207], ⟨areaIndex (4, 8, 9), true, ((mkRat (11829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [211, 46, 18, 182, 201, 213], ⟨areaIndex (7, 8, 9), true, ((mkRat (105277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [58, 28, 23, 160, 179, 155, 220], ⟨areaIndex (6, 7, 9), true, ((mkRat (15451) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 7, 8, false⟩, [61, 209, 175, 28, 154, 40, 208], ⟨areaIndex (6, 7, 8), true, ((mkRat (17209) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, false⟩, [63, 184, 31, 175, 49, 10, 12], ⟨areaIndex (0, 3, 6), true, ((mkRat (939) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 9, false⟩, [63, 184, 31, 175, 192, 196, 218], ⟨areaIndex (0, 6, 9), false, ((mkRat (27849) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [65, 224, 32, 31, 193, 194], ⟨areaIndex (0, 2, 6), true, ((mkRat (8023) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 1, 2, false⟩, [65, 224, 32, 31, 202, 203], ⟨areaIndex (1, 2, 6), true, ((mkRat (181591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [65, 224, 32, 31, 63, 208], ⟨areaIndex (4, 6, 7), false, ((mkRat (400887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [137, 46, 221, 212, 210, 199], ⟨areaIndex (0, 4, 9), false, ((mkRat (7493) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [66, 222, 221, 44, 158, 193, 194], ⟨areaIndex (0, 2, 9), true, ((mkRat (232763) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [66, 222, 221, 44, 10, 12, 197], ⟨areaIndex (0, 3, 9), true, ((mkRat (582423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [66, 222, 221, 44, 19, 202, 203], ⟨areaIndex (1, 2, 9), true, ((mkRat (4897) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [66, 222, 221, 44, 215, 174, 151], ⟨areaIndex (1, 6, 9), true, ((mkRat (3292) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 222, 221, 44, 209, 39, 180], ⟨areaIndex (3, 6, 9), true, ((mkRat (112981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [23, 225, 214], ⟨areaIndex (0, 1, 3), true, ((mkRat (233833) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [31, 227, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (15463) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [36, 231, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (325763) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [39, 225, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (2799) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [186, 232, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (819623) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [31, 228, 174], ⟨areaIndex (1, 2, 7), true, ((mkRat (57559) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [36, 233, 27], ⟨areaIndex (1, 2, 8), true, ((mkRat (31213) 62500))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [27, 234, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (24793) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [28, 175, 209], ⟨areaIndex (2, 3, 4), true, ((mkRat (444793) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [28, 33, 235], ⟨areaIndex (2, 3, 9), true, ((mkRat (298981) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [31, 32, 224], ⟨areaIndex (2, 7, 8), true, ((mkRat (35809) 100000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [31, 33, 223], ⟨areaIndex (2, 7, 9), true, ((mkRat (34051) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [238, 10, 49, 199, 53], ⟨areaIndex (0, 2, 4), true, ((mkRat (128597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [31, 238, 32, 237, 65], ⟨areaIndex (0, 2, 6), true, ((mkRat (101951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [31, 242, 32, 241, 65], ⟨areaIndex (1, 2, 6), true, ((mkRat (94269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [173, 2, 216, 10, 230], ⟨areaIndex (1, 3, 4), true, ((mkRat (191123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 9⟩), [206, 216, 44, 19, 219], ⟨areaIndex (1, 4, 7), true, ((mkRat (149413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 8⟩), [31, 200, 32, 17, 217], ⟨areaIndex (6, 7, 8), true, ((mkRat (46023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [247, 196, 44, 231, 218], ⟨areaIndex (2, 4, 9), true, ((mkRat (95781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [247, 196, 44, 231, 219], ⟨areaIndex (0, 7, 9), true, ((mkRat (38911) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [220, 196, 44, 232, 218], ⟨areaIndex (3, 4, 9), true, ((mkRat (21309) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [44, 182, 196, 223, 218], ⟨areaIndex (4, 6, 9), true, ((mkRat (197781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [257, 18, 196, 46, 226], ⟨areaIndex (4, 8, 9), true, ((mkRat (66037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [255, 46, 18, 223, 226], ⟨areaIndex (7, 8, 9), true, ((mkRat (113461) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [175, 239, 31, 10, 229, 49, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (101443) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [259, 10, 258, 239, 44, 240, 198], ⟨areaIndex (4, 7, 8), true, ((mkRat (79313) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [14, 33, 44, 249, 196, 31, 218], ⟨areaIndex (2, 4, 6), true, ((mkRat (126797) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [10, 247, 256, 237, 196, 29, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (589229) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [10, 247, 256, 237, 196, 29, 198], ⟨areaIndex (2, 4, 7), true, ((mkRat (160167) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 6), [251, 31, 215, 29, 23, 264, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (118547) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 6), [236, 32, 23, 238, 260, 242, 190], ⟨areaIndex (0, 1, 6), true, ((mkRat (298941) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [14, 36, 44, 238, 196, 246, 64], ⟨areaIndex (0, 7, 9), true, ((mkRat (15971) 40000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [14, 36, 44, 238, 196, 246, 218], ⟨areaIndex (2, 4, 8), true, ((mkRat (567719) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [200, 256, 46, 10, 18, 265, 226], ⟨areaIndex (3, 4, 8), true, ((mkRat (474367) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [261, 28, 246, 265, 268, 39, 63], ⟨areaIndex (3, 6, 8), true, ((mkRat (16477) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [238, 44, 36, 14, 18, 264, 66], ⟨areaIndex (0, 2, 9), true, ((mkRat (480047) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [200, 44, 46, 14, 18, 184, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (180507) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [10, 223, 256, 17, 196, 39, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (148613) 500000))⟩⟩,
    ⟨.relation (.six 6 8 1 4 7 9), [252, 46, 44, 243, 216, 253, 137], ⟨areaIndex (1, 7, 9), true, ((mkRat (136899) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 2 4 8), [64, 218, 248, 259, 238, 44, 247], ⟨areaIndex (0, 4, 8), false, ((mkRat (693063) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [10, 46, 265, 18, 260, 258, 210], ⟨areaIndex (3, 8, 9), true, ((mkRat (15083) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [244, 49, 52], ⟨areaIndex (0, 2, 4), false, ((mkRat (736469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 6)), [28, 49, 249], ⟨areaIndex (0, 3, 6), true, ((mkRat (20877) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [204, 49, 53], ⟨areaIndex (0, 2, 8), false, ((mkRat (39523) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [245, 49, 198], ⟨areaIndex (0, 2, 9), false, ((mkRat (589879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [31, 249, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (194951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [36, 271, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (666047) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [269, 10, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (490261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [256, 10, 198], ⟨areaIndex (0, 4, 9), true, ((mkRat (58273) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [39, 278, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (58077) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [276, 263, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (833059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [276, 53, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (689713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 272, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (273507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [267, 18, 259], ⟨areaIndex (0, 7, 8), true, ((mkRat (75717) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [63, 31, 273], ⟨areaIndex (2, 4, 6), false, ((mkRat (366907) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [31, 32, 253], ⟨areaIndex (2, 7, 8), true, ((mkRat (92523) 250000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [258, 257, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (84571) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [44, 258, 259], ⟨areaIndex (4, 7, 8), true, ((mkRat (67707) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [48, 23, 278, 266, 10, 251], ⟨areaIndex (3, 4, 6), true, ((mkRat (120421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 4, false⟩, [50, 31, 17, 249, 277, 55], ⟨areaIndex (0, 4, 6), false, ((mkRat (741731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 0, 8, false⟩, [50, 31, 17, 249, 279, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (621753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 9, true⟩, [50, 31, 17, 249, 284, 254, 44], ⟨areaIndex (4, 6, 9), true, ((mkRat (106511) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [53, 270, 288, 278, 2, 251, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (30099) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [53, 276, 18, 263, 2, 251, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (4111) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 2, true⟩, [287, 235, 272, 278, 49, 280], ⟨areaIndex (0, 2, 6), false, ((mkRat (142631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [287, 235, 272, 278, 287], ⟨areaIndex (0, 3, 6), false, ((mkRat (107859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 3, true⟩, [296, 46, 18, 272, 301, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (85817) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 7, true⟩, [296, 46, 18, 272, 17, 57], ⟨areaIndex (0, 7, 9), false, ((mkRat (247359) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 2, 4, false⟩, [296, 46, 18, 272, 248, 290, 64], ⟨areaIndex (2, 4, 9), false, ((mkRat (237917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [296, 46, 18, 272, 285, 39, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (30631) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [296, 46, 18, 272, 283, 292], ⟨areaIndex (4, 8, 9), true, ((mkRat (136581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [296, 46, 18, 272, 289, 253], ⟨areaIndex (7, 8, 9), true, ((mkRat (5907) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 7, 9, false⟩, [58, 28, 23, 250, 274, 247, 305], ⟨areaIndex (6, 7, 9), true, ((mkRat (79551) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, false⟩, [63, 273, 31, 262, 49, 10, 285], ⟨areaIndex (0, 3, 6), true, ((mkRat (54747) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 8, false⟩, [63, 273, 31, 262, 279, 283, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (152867) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 7, 8, false⟩, [63, 273, 31, 262, 291, 293], ⟨areaIndex (6, 7, 8), true, ((mkRat (186869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 0, 2, false⟩, [65, 311, 32, 31, 281, 282], ⟨areaIndex (0, 2, 6), true, ((mkRat (12963) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 8), 6, 4, 7, false⟩, [65, 311, 32, 31, 63, 293], ⟨areaIndex (4, 6, 7), false, ((mkRat (393207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [137, 46, 306, 297, 295, 275], ⟨areaIndex (0, 4, 9), false, ((mkRat (585547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 2, false⟩, [66, 307, 306, 44, 248, 281, 282], ⟨areaIndex (0, 2, 9), true, ((mkRat (30833) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [66, 307, 306, 44, 10, 285, 286], ⟨areaIndex (0, 3, 9), true, ((mkRat (154753) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 307, 306, 44, 294, 39, 270], ⟨areaIndex (3, 6, 9), true, ((mkRat (29597) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [31, 312, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (6147) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [36, 315, 18], ⟨areaIndex (0, 2, 8), true, ((mkRat (21229) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [39, 309, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (147747) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [276, 316, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (431421) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [310, 18, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (106367) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [267, 18, 307], ⟨areaIndex (0, 7, 8), true, ((mkRat (122083) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [28, 33, 317], ⟨areaIndex (2, 3, 9), true, ((mkRat (76097) 250000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 6), [31, 32, 311], ⟨areaIndex (2, 7, 8), true, ((mkRat (372869) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [31, 33, 308], ⟨areaIndex (2, 7, 9), true, ((mkRat (172551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [10, 323, 320, 283, 53], ⟨areaIndex (0, 4, 7), true, ((mkRat (77599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 7, 8⟩), [31, 319, 32, 318, 65], ⟨areaIndex (0, 2, 6), true, ((mkRat (42141) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [256, 2, 299, 10, 314], ⟨areaIndex (1, 3, 4), true, ((mkRat (200489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 8⟩), [31, 288, 32, 17, 300], ⟨areaIndex (6, 7, 8), true, ((mkRat (104327) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [326, 284, 44, 315, 303], ⟨areaIndex (2, 4, 9), true, ((mkRat (26121) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 7⟩), [326, 284, 44, 315, 304], ⟨areaIndex (0, 7, 9), true, ((mkRat (217261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [305, 284, 44, 316, 303], ⟨areaIndex (3, 4, 9), true, ((mkRat (115911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [317, 18, 316, 46, 322], ⟨areaIndex (3, 8, 9), true, ((mkRat (80591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 7⟩), [44, 272, 284, 308, 303], ⟨areaIndex (4, 6, 9), true, ((mkRat (21779) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [335, 18, 284, 46, 322], ⟨areaIndex (4, 8, 9), true, ((mkRat (2336) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [332, 46, 18, 308, 322], ⟨areaIndex (7, 8, 9), true, ((mkRat (32439) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [262, 320, 31, 10, 313, 49, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (28903) 250000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [337, 10, 336, 320, 44, 321, 302], ⟨areaIndex (4, 7, 8), true, ((mkRat (14427) 40000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [337, 10, 336, 320, 44, 321, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (634101) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 4 7 9), [327, 33, 44, 328, 284, 31, 303], ⟨areaIndex (2, 4, 6), true, ((mkRat (1707) 6250))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [10, 326, 333, 318, 284, 29, 302], ⟨areaIndex (2, 4, 7), true, ((mkRat (673247) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 6), [329, 31, 298, 29, 23, 342, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (62251) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 9), [338, 36, 317, 319, 340, 32, 322], ⟨areaIndex (2, 3, 8), true, ((mkRat (352899) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 4 7 9), [327, 36, 44, 319, 284, 325, 303], ⟨areaIndex (2, 4, 8), true, ((mkRat (312471) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [288, 333, 46, 10, 18, 343, 322], ⟨areaIndex (3, 4, 8), true, ((mkRat (66599) 125000))⟩⟩,
    ⟨.relation (.six 3 6 2 4 7 8), [339, 28, 325, 343, 345, 39, 63], ⟨areaIndex (3, 6, 8), true, ((mkRat (182379) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 4 7 8 9), [337, 343, 336, 39, 44, 347, 66], ⟨areaIndex (3, 6, 9), true, ((mkRat (120409) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [288, 44, 46, 327, 18, 273, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (385867) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 6 7 8), [17, 336, 330, 284, 288, 44, 57], ⟨areaIndex (4, 6, 9), true, ((mkRat (223287) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 9), [10, 308, 333, 17, 284, 39, 302], ⟨areaIndex (4, 6, 7), true, ((mkRat (157291) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [344, 49, 53], ⟨areaIndex (0, 2, 8), false, ((mkRat (773161) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 9)), [324, 49, 302], ⟨areaIndex (0, 2, 9), false, ((mkRat (114933) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [346, 10, 53], ⟨areaIndex (0, 4, 8), true, ((mkRat (274343) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [39, 338, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (75403) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [334, 340, 18], ⟨areaIndex (0, 3, 8), true, ((mkRat (888283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [334, 53, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (679361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [18, 349, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (571867) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 8)), [31, 32, 330], ⟨areaIndex (2, 7, 8), true, ((mkRat (197327) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [336, 350, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (465791) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [44, 336, 337], ⟨areaIndex (4, 7, 8), true, ((mkRat (18613) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [53, 347, 358, 338, 10, 354], ⟨areaIndex (0, 4, 6), true, ((mkRat (324777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [357, 348, 349, 338, 357], ⟨areaIndex (0, 3, 6), false, ((mkRat (34617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 3, 8, false⟩, [357, 348, 349, 338, 356, 334], ⟨areaIndex (3, 6, 8), true, ((mkRat (184867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 3, true⟩, [310, 46, 18, 349, 363, 53], ⟨areaIndex (0, 3, 9), false, ((mkRat (337949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 6, true⟩, [310, 46, 18, 349, 362, 137], ⟨areaIndex (4, 6, 9), false, ((mkRat (25471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [310, 46, 18, 349, 354, 360], ⟨areaIndex (4, 8, 9), true, ((mkRat (77147) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, false⟩, [63, 351, 31, 341, 49, 10, 355], ⟨areaIndex (0, 3, 6), true, ((mkRat (62999) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 8, false⟩, [63, 351, 31, 341, 352, 354, 57], ⟨areaIndex (0, 6, 8), false, ((mkRat (74211) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 7, 8, false⟩, [64, 367, 36, 331, 359, 361], ⟨areaIndex (7, 8, 9), true, ((mkRat (67223) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [66, 370, 367, 44, 10, 355, 356], ⟨areaIndex (0, 3, 9), true, ((mkRat (664371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 6, false⟩, [66, 370, 367, 44, 362, 17, 358], ⟨areaIndex (0, 6, 9), true, ((mkRat (398661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 370, 367, 44, 343, 39, 364], ⟨areaIndex (3, 6, 9), true, ((mkRat (31431) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 4, 6, false⟩, [66, 370, 367, 44, 351, 360], ⟨areaIndex (4, 6, 9), true, ((mkRat (58807) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [365, 373, 372], ⟨areaIndex (0, 3, 6), false, ((mkRat (151513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [18, 372, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (584661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [369, 18, 46], ⟨areaIndex (0, 6, 9), false, ((mkRat (50961) 125000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [367, 374, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (241261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 9⟩), [49, 377, 353, 375, 371], ⟨areaIndex (0, 2, 6), false, ((mkRat (31149) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [10, 376, 368, 354, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (66867) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 6, 7, 8, 9⟩), [66, 366, 44, 378, 367], ⟨areaIndex (4, 6, 7), false, ((mkRat (88451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [341, 17, 31, 380, 381], ⟨areaIndex (0, 2, 6), true, ((mkRat (61889) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 7⟩), [381, 379, 31, 380, 17], ⟨areaIndex (2, 4, 6), false, ((mkRat (279343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [32, 380, 378, 382, 369], ⟨areaIndex (2, 4, 6), true, ((mkRat (305947) 1000000))⟩⟩]⟩, .interval 384 383⟩

def ppmp_node_rpmmmmpEndInput : Box := [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))]

def ppmp_node_rpmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))

def ppmp_node_rpmmmmpEndSignData1 : List SignStep := (ppmp_node_rpmmmmpEnd.signs.drop 0).take 8
def ppmp_node_rpmmmmpEndFacts1 : List SFact := ppmp_node_rpmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmpEndFacts0
theorem ppmp_node_rpmmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts0 ppmp_node_rpmmmmpEndSignData1 = some ppmp_node_rpmmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmmmpEndSignData2 : List SignStep := (ppmp_node_rpmmmmpEnd.signs.drop 8).take 8
def ppmp_node_rpmmmmpEndFacts2 : List SFact := ppmp_node_rpmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmpEndFacts1
theorem ppmp_node_rpmmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts1 ppmp_node_rpmmmmpEndSignData2 = some ppmp_node_rpmmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmmmpEndSignData3 : List SignStep := (ppmp_node_rpmmmmpEnd.signs.drop 16).take 8
def ppmp_node_rpmmmmpEndFacts3 : List SFact := ppmp_node_rpmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmmmpEndFacts2
theorem ppmp_node_rpmmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts2 ppmp_node_rpmmmmpEndSignData3 = some ppmp_node_rpmmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts0 ppmp_node_rpmmmmpEnd.signs = some ppmp_node_rpmmmmpEndFacts3 := by
  let chunks := ppmp_node_rpmmmmpEndSignData1 ++ (ppmp_node_rpmmmmpEndSignData2 ++ (ppmp_node_rpmmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rpmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts0 steps = some ppmp_node_rpmmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rpmmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rpmmmmpEndSigns2_checked (ppmp_node_rpmmmmpEndSigns3_checked)))

theorem ppmp_node_rpmmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds8_checked :
    (listSlice ppmp_node_rpmmmmpEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndSeeds_checked : ppmp_node_rpmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmpEndSeeds0_checked, ppmp_node_rpmmmmpEndSeeds1_checked, ppmp_node_rpmmmmpEndSeeds2_checked, ppmp_node_rpmmmmpEndSeeds3_checked, ppmp_node_rpmmmmpEndSeeds4_checked, ppmp_node_rpmmmmpEndSeeds5_checked, ppmp_node_rpmmmmpEndSeeds6_checked, ppmp_node_rpmmmmpEndSeeds7_checked, ppmp_node_rpmmmmpEndSeeds8_checked]

def ppmp_node_rpmmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (95711687721) 500000000000))⟩,
    ⟨13, true, ((mkRat (208559) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (179044355997) 500000000000))⟩,
    ⟨18, true, ((mkRat (63510595239) 250000000000))⟩,
    ⟨19, true, ((mkRat (390213889) 1953125000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (458919) 1000000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (290836703817) 1000000000000))⟩,
    ⟨34, true, ((mkRat (29669907431) 31250000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (22609164909) 31250000000))⟩,
    ⟨48, true, ((mkRat (193377) 500000))⟩,
    ⟨49, true, ((mkRat (4465426211) 15625000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (8694543939) 62500000000))⟩,
    ⟨127, true, ((mkRat (373327117389) 1000000000000))⟩,
    ⟨128, true, ((mkRat (453008090163) 1000000000000))⟩,
    ⟨134, true, ((mkRat (85174613987) 500000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (224727) 250000))⟩,
    ⟨23, false, ((mkRat (96258265749) 500000000000))⟩,
    ⟨27, false, ((mkRat (256984085861) 500000000000))⟩,
    ⟨28, false, ((mkRat (846353) 1000000))⟩,
    ⟨34, false, ((mkRat (494372402827) 500000000000))⟩,
    ⟨38, false, ((mkRat (233385638761) 250000000000))⟩,
    ⟨46, false, ((mkRat (159875471207) 200000000000))⟩,
    ⟨47, false, ((mkRat (953550533519) 1000000000000))⟩,
    ⟨48, false, ((mkRat (725820838363) 1000000000000))⟩,
    ⟨78, false, ((mkRat (362867189717) 500000000000))⟩,
    ⟨123, false, ((mkRat (295385254401) 500000000000))⟩,
    ⟨127, false, ((mkRat (382535808177) 500000000000))⟩,
    ⟨178, false, ((mkRat (56265876039) 100000000000))⟩,
    ⟨234, false, ((mkRat (77750879219) 125000000000))⟩,
    ⟨238, false, ((mkRat (262349939243) 500000000000))⟩,
    ⟨247, false, ((mkRat (94641510691) 125000000000))⟩,
    ⟨248, false, ((mkRat (355209) 500000))⟩,
    ⟨278, false, ((mkRat (473477160271) 1000000000000))⟩,
    ⟨478, false, ((mkRat (195250217493) 500000000000))⟩,
    ⟨28, true, ((mkRat (119209) 250000))⟩,
    ⟨39, false, ((mkRat (747543) 1000000))⟩,
    ⟨79, false, ((mkRat (107947) 200000))⟩,
    ⟨489, false, ((mkRat (204501) 1000000))⟩,
    ⟨26, true, ((mkRat (7423) 50000))⟩,
    ⟨126, true, ((mkRat (40577) 250000))⟩,
    ⟨346, true, ((mkRat (115851) 1000000))⟩,
    ⟨234, true, ((mkRat (365921) 1000000))⟩,
    ⟨347, true, ((mkRat (35593) 200000))⟩,
    ⟨147, true, ((mkRat (2569) 20000))⟩,
    ⟨247, true, ((mkRat (87589) 250000))⟩,
    ⟨348, true, ((mkRat (349977) 1000000))⟩,
    ⟨137, true, ((mkRat (30629) 200000))⟩,
    ⟨467, true, ((mkRat (194307) 1000000))⟩,
    ⟨79, true, ((mkRat (150437) 500000))⟩,
    ⟨347, true, ((mkRat (199971) 1000000))⟩,
    ⟨249, true, ((mkRat (98921) 500000))⟩,
    ⟨247, true, ((mkRat (5497) 12500))⟩,
    ⟨249, true, ((mkRat (266141) 1000000))⟩,
    ⟨349, true, ((mkRat (164119) 1000000))⟩,
    ⟨246, true, ((mkRat (99743) 500000))⟩,
    ⟨247, true, ((mkRat (225579) 500000))⟩,
    ⟨16, true, ((mkRat (238741) 1000000))⟩,
    ⟨167, true, ((mkRat (19611) 125000))⟩,
    ⟨68, true, ((mkRat (3143) 10000))⟩,
    ⟨678, true, ((mkRat (13419) 100000))⟩,
    ⟨679, true, ((mkRat (53201) 500000))⟩,
    ⟨368, true, ((mkRat (24579) 200000))⟩,
    ⟨29, true, ((mkRat (393311) 1000000))⟩,
    ⟨69, true, ((mkRat (36679) 125000))⟩,
    ⟨169, true, ((mkRat (8957) 62500))⟩,
    ⟨467, true, ((mkRat (52467) 250000))⟩,
    ⟨179, true, ((mkRat (114037) 1000000))⟩,
    ⟨389, true, ((mkRat (26951) 200000))⟩,
    ⟨13, true, ((mkRat (424741) 1000000))⟩,
    ⟨24, false, ((mkRat (815341) 1000000))⟩,
    ⟨39, true, ((mkRat (239897) 500000))⟩,
    ⟨27, true, ((mkRat (16723) 50000))⟩,
    ⟨28, true, ((mkRat (579311) 1000000))⟩,
    ⟨49, true, ((mkRat (366013) 1000000))⟩,
    ⟨39, false, ((mkRat (176447) 250000))⟩,
    ⟨68, true, ((mkRat (59929) 125000))⟩,
    ⟨78, true, ((mkRat (243437) 500000))⟩,
    ⟨127, true, ((mkRat (103049) 250000))⟩,
    ⟨168, true, ((mkRat (10291) 31250))⟩,
    ⟨238, true, ((mkRat (61779) 200000))⟩,
    ⟨247, true, ((mkRat (251177) 500000))⟩,
    ⟨248, true, ((mkRat (452141) 1000000))⟩,
    ⟨278, true, ((mkRat (32019) 100000))⟩,
    ⟨279, true, ((mkRat (146201) 500000))⟩,
    ⟨46, false, ((mkRat (378001) 500000))⟩,
    ⟨68, false, ((mkRat (658369) 1000000))⟩,
    ⟨467, true, ((mkRat (221811) 1000000))⟩,
    ⟨468, true, ((mkRat (164913) 500000))⟩,
    ⟨469, true, ((mkRat (173729) 1000000))⟩,
    ⟨46, true, ((mkRat (526123) 1000000))⟩,
    ⟨146, true, ((mkRat (132723) 1000000))⟩,
    ⟨149, true, ((mkRat (20141) 200000))⟩,
    ⟨239, false, ((mkRat (424479) 1000000))⟩,
    ⟨79, false, ((mkRat (253783) 500000))⟩,
    ⟨379, true, ((mkRat (59637) 500000))⟩,
    ⟨489, true, ((mkRat (50611) 500000))⟩,
    ⟨679, true, ((mkRat (71777) 500000))⟩,
    ⟨369, true, ((mkRat (49529) 500000))⟩,
    ⟨678, true, ((mkRat (40781) 250000))⟩,
    ⟨16, true, ((mkRat (122187) 500000))⟩,
    ⟨26, true, ((mkRat (89741) 500000))⟩,
    ⟨68, false, ((mkRat (328211) 500000))⟩,
    ⟨126, true, ((mkRat (84971) 500000))⟩,
    ⟨368, false, ((mkRat (300311) 1000000))⟩,
    ⟨468, false, ((mkRat (508041) 1000000))⟩,
    ⟨49, false, ((mkRat (607291) 1000000))⟩,
    ⟨29, true, ((mkRat (422413) 1000000))⟩,
    ⟨129, true, ((mkRat (142327) 500000))⟩,
    ⟨169, true, ((mkRat (37161) 200000))⟩,
    ⟨369, true, ((mkRat (105561) 1000000))⟩,
    ⟨39, true, ((mkRat (544277) 1000000))⟩,
    ⟨13, true, ((mkRat (215187) 500000))⟩,
    ⟨27, true, ((mkRat (182741) 500000))⟩,
    ⟨28, true, ((mkRat (608413) 1000000))⟩,
    ⟨38, true, ((mkRat (12063) 15625))⟩,
    ⟨69, false, ((mkRat (235211) 500000))⟩,
    ⟨127, true, ((mkRat (41983) 100000))⟩,
    ⟨128, true, ((mkRat (235327) 500000))⟩,
    ⟨168, true, ((mkRat (74361) 200000))⟩,
    ⟨239, true, ((mkRat (291561) 1000000))⟩,
    ⟨247, true, ((mkRat (514297) 1000000))⟩,
    ⟨278, true, ((mkRat (87281) 250000))⟩,
    ⟨279, true, ((mkRat (164777) 500000))⟩,
    ⟨468, true, ((mkRat (367951) 1000000))⟩,
    ⟨478, true, ((mkRat (143611) 500000))⟩,
    ⟨24, true, ((mkRat (469091) 1000000))⟩,
    ⟨26, true, ((mkRat (191291) 1000000))⟩,
    ⟨126, true, ((mkRat (43727) 250000))⟩,
    ⟨234, true, ((mkRat (413837) 1000000))⟩,
    ⟨347, true, ((mkRat (9013) 40000))⟩,
    ⟨134, true, ((mkRat (91287) 500000))⟩,
    ⟨147, true, ((mkRat (16777) 125000))⟩,
    ⟨16, true, ((mkRat (26361) 100000))⟩,
    ⟨467, true, ((mkRat (55993) 250000))⟩,
    ⟨79, true, ((mkRat (71961) 200000))⟩,
    ⟨489, true, ((mkRat (26731) 250000))⟩,
    ⟨249, true, ((mkRat (315043) 1000000))⟩,
    ⟨789, true, ((mkRat (99511) 1000000))⟩,
    ⟨247, true, ((mkRat (36257) 62500))⟩,
    ⟨249, true, ((mkRat (40991) 125000))⟩,
    ⟨349, true, ((mkRat (19137) 100000))⟩,
    ⟨167, true, ((mkRat (185881) 1000000))⟩,
    ⟨246, true, ((mkRat (234677) 1000000))⟩,
    ⟨247, true, ((mkRat (73831) 125000))⟩,
    ⟨16, true, ((mkRat (267539) 1000000))⟩,
    ⟨248, true, ((mkRat (495799) 1000000))⟩,
    ⟨179, true, ((mkRat (4021) 31250))⟩,
    ⟨368, true, ((mkRat (187) 1250))⟩,
    ⟨29, true, ((mkRat (457867) 1000000))⟩,
    ⟨69, true, ((mkRat (21239) 62500))⟩,
    ⟨129, true, ((mkRat (284719) 1000000))⟩,
    ⟨467, true, ((mkRat (66639) 250000))⟩,
    ⟨348, true, ((mkRat (418483) 1000000))⟩,
    ⟨389, true, ((mkRat (721) 5000))⟩,
    ⟨13, true, ((mkRat (453539) 1000000))⟩,
    ⟨24, false, ((mkRat (30697) 40000))⟩,
    ⟨28, false, ((mkRat (163433) 200000))⟩,
    ⟨238, false, ((mkRat (517647) 1000000))⟩,
    ⟨39, true, ((mkRat (556911) 1000000))⟩,
    ⟨29, false, ((mkRat (75843) 125000))⟩,
    ⟨27, true, ((mkRat (377291) 1000000))⟩,
    ⟨28, true, ((mkRat (643867) 1000000))⟩,
    ⟨48, true, ((mkRat (434377) 1000000))⟩,
    ⟨49, true, ((mkRat (435019) 1000000))⟩,
    ⟨38, true, ((mkRat (794111) 1000000))⟩,
    ⟨39, false, ((mkRat (696343) 1000000))⟩,
    ⟨48, false, ((mkRat (89849) 125000))⟩,
    ⟨68, true, ((mkRat (8216) 15625))⟩,
    ⟨78, true, ((mkRat (138079) 250000))⟩,
    ⟨127, true, ((mkRat (453789) 1000000))⟩,
    ⟨128, true, ((mkRat (470719) 1000000))⟩,
    ⟨238, true, ((mkRat (839) 2500))⟩,
    ⟨246, false, ((mkRat (397577) 1000000))⟩,
    ⟨247, true, ((mkRat (594233) 1000000))⟩,
    ⟨468, true, ((mkRat (373653) 1000000))⟩,
    ⟨478, true, ((mkRat (59887) 200000))⟩,
    ⟨346, true, ((mkRat (29279) 250000))⟩,
    ⟨46, false, ((mkRat (186833) 250000))⟩,
    ⟨68, false, ((mkRat (317637) 500000))⟩,
    ⟨469, true, ((mkRat (39479) 200000))⟩,
    ⟨678, true, ((mkRat (83411) 500000))⟩,
    ⟨16, true, ((mkRat (140383) 500000))⟩,
    ⟨146, true, ((mkRat (143453) 1000000))⟩,
    ⟨149, true, ((mkRat (101923) 1000000))⟩,
    ⟨26, false, ((mkRat (156309) 500000))⟩,
    ⟨79, false, ((mkRat (99927) 200000))⟩,
    ⟨249, false, ((mkRat (122987) 250000))⟩,
    ⟨379, true, ((mkRat (120229) 1000000))⟩,
    ⟨489, true, ((mkRat (11829) 100000))⟩,
    ⟨789, true, ((mkRat (105277) 1000000))⟩,
    ⟨679, true, ((mkRat (15451) 100000))⟩,
    ⟨678, true, ((mkRat (17209) 100000))⟩,
    ⟨36, true, ((mkRat (939) 10000))⟩,
    ⟨69, false, ((mkRat (27849) 62500))⟩,
    ⟨26, true, ((mkRat (8023) 40000))⟩,
    ⟨126, true, ((mkRat (181591) 1000000))⟩,
    ⟨467, false, ((mkRat (400887) 1000000))⟩,
    ⟨49, false, ((mkRat (7493) 12500))⟩,
    ⟨29, true, ((mkRat (232763) 500000))⟩,
    ⟨39, true, ((mkRat (582423) 1000000))⟩,
    ⟨129, true, ((mkRat (4897) 15625))⟩,
    ⟨169, true, ((mkRat (3292) 15625))⟩,
    ⟨369, true, ((mkRat (112981) 1000000))⟩,
    ⟨13, true, ((mkRat (233833) 500000))⟩,
    ⟨27, true, ((mkRat (15463) 40000))⟩,
    ⟨28, true, ((mkRat (325763) 500000))⟩,
    ⟨37, true, ((mkRat (2799) 10000))⟩,
    ⟨38, true, ((mkRat (819623) 1000000))⟩,
    ⟨127, true, ((mkRat (57559) 125000))⟩,
    ⟨128, true, ((mkRat (31213) 62500))⟩,
    ⟨168, true, ((mkRat (24793) 62500))⟩,
    ⟨234, true, ((mkRat (444793) 1000000))⟩,
    ⟨239, true, ((mkRat (298981) 1000000))⟩,
    ⟨278, true, ((mkRat (35809) 100000))⟩,
    ⟨279, true, ((mkRat (34051) 100000))⟩,
    ⟨24, true, ((mkRat (128597) 250000))⟩,
    ⟨26, true, ((mkRat (101951) 500000))⟩,
    ⟨126, true, ((mkRat (94269) 500000))⟩,
    ⟨134, true, ((mkRat (191123) 1000000))⟩,
    ⟨147, true, ((mkRat (149413) 1000000))⟩,
    ⟨678, true, ((mkRat (46023) 250000))⟩,
    ⟨249, true, ((mkRat (95781) 250000))⟩,
    ⟨79, true, ((mkRat (38911) 100000))⟩,
    ⟨349, true, ((mkRat (21309) 100000))⟩,
    ⟨469, true, ((mkRat (197781) 1000000))⟩,
    ⟨489, true, ((mkRat (66037) 500000))⟩,
    ⟨789, true, ((mkRat (113461) 1000000))⟩,
    ⟨36, true, ((mkRat (101443) 1000000))⟩,
    ⟨478, true, ((mkRat (79313) 250000))⟩,
    ⟨246, true, ((mkRat (126797) 500000))⟩,
    ⟨39, true, ((mkRat (589229) 1000000))⟩,
    ⟨247, true, ((mkRat (160167) 250000))⟩,
    ⟨346, true, ((mkRat (118547) 1000000))⟩,
    ⟨16, true, ((mkRat (298941) 1000000))⟩,
    ⟨79, true, ((mkRat (15971) 40000))⟩,
    ⟨248, true, ((mkRat (567719) 1000000))⟩,
    ⟨348, true, ((mkRat (474367) 1000000))⟩,
    ⟨368, true, ((mkRat (16477) 100000))⟩,
    ⟨29, true, ((mkRat (480047) 1000000))⟩,
    ⟨69, true, ((mkRat (180507) 500000))⟩,
    ⟨467, true, ((mkRat (148613) 500000))⟩,
    ⟨179, true, ((mkRat (136899) 1000000))⟩,
    ⟨48, false, ((mkRat (693063) 1000000))⟩,
    ⟨389, true, ((mkRat (15083) 100000))⟩,
    ⟨24, false, ((mkRat (736469) 1000000))⟩,
    ⟨36, true, ((mkRat (20877) 200000))⟩,
    ⟨28, false, ((mkRat (39523) 50000))⟩,
    ⟨29, false, ((mkRat (589879) 1000000))⟩,
    ⟨27, true, ((mkRat (194951) 500000))⟩,
    ⟨28, true, ((mkRat (666047) 1000000))⟩,
    ⟨48, true, ((mkRat (490261) 1000000))⟩,
    ⟨49, true, ((mkRat (58273) 125000))⟩,
    ⟨37, true, ((mkRat (58077) 200000))⟩,
    ⟨38, true, ((mkRat (833059) 1000000))⟩,
    ⟨39, false, ((mkRat (689713) 1000000))⟩,
    ⟨68, true, ((mkRat (273507) 500000))⟩,
    ⟨78, true, ((mkRat (75717) 125000))⟩,
    ⟨246, false, ((mkRat (366907) 1000000))⟩,
    ⟨278, true, ((mkRat (92523) 250000))⟩,
    ⟨468, true, ((mkRat (84571) 200000))⟩,
    ⟨478, true, ((mkRat (67707) 200000))⟩,
    ⟨346, true, ((mkRat (120421) 1000000))⟩,
    ⟨46, false, ((mkRat (741731) 1000000))⟩,
    ⟨68, false, ((mkRat (621753) 1000000))⟩,
    ⟨469, true, ((mkRat (106511) 500000))⟩,
    ⟨146, true, ((mkRat (30099) 200000))⟩,
    ⟨149, true, ((mkRat (4111) 40000))⟩,
    ⟨26, false, ((mkRat (142631) 500000))⟩,
    ⟨36, false, ((mkRat (107859) 500000))⟩,
    ⟨39, false, ((mkRat (85817) 125000))⟩,
    ⟨79, false, ((mkRat (247359) 500000))⟩,
    ⟨249, false, ((mkRat (237917) 500000))⟩,
    ⟨379, true, ((mkRat (30631) 250000))⟩,
    ⟨489, true, ((mkRat (136581) 1000000))⟩,
    ⟨789, true, ((mkRat (5907) 50000))⟩,
    ⟨679, true, ((mkRat (79551) 500000))⟩,
    ⟨36, true, ((mkRat (54747) 500000))⟩,
    ⟨68, false, ((mkRat (152867) 250000))⟩,
    ⟨678, true, ((mkRat (186869) 1000000))⟩,
    ⟨26, true, ((mkRat (12963) 62500))⟩,
    ⟨467, false, ((mkRat (393207) 1000000))⟩,
    ⟨49, false, ((mkRat (585547) 1000000))⟩,
    ⟨29, true, ((mkRat (30833) 62500))⟩,
    ⟨39, true, ((mkRat (154753) 250000))⟩,
    ⟨369, true, ((mkRat (29597) 250000))⟩,
    ⟨27, true, ((mkRat (6147) 15625))⟩,
    ⟨28, true, ((mkRat (21229) 31250))⟩,
    ⟨37, true, ((mkRat (147747) 500000))⟩,
    ⟨38, true, ((mkRat (431421) 500000))⟩,
    ⟨69, false, ((mkRat (106367) 250000))⟩,
    ⟨78, true, ((mkRat (122083) 200000))⟩,
    ⟨239, true, ((mkRat (76097) 250000))⟩,
    ⟨278, true, ((mkRat (372869) 1000000))⟩,
    ⟨279, true, ((mkRat (172551) 500000))⟩,
    ⟨47, true, ((mkRat (77599) 100000))⟩,
    ⟨26, true, ((mkRat (42141) 200000))⟩,
    ⟨134, true, ((mkRat (200489) 1000000))⟩,
    ⟨678, true, ((mkRat (104327) 500000))⟩,
    ⟨249, true, ((mkRat (26121) 62500))⟩,
    ⟨79, true, ((mkRat (217261) 500000))⟩,
    ⟨349, true, ((mkRat (115911) 500000))⟩,
    ⟨389, true, ((mkRat (80591) 500000))⟩,
    ⟨469, true, ((mkRat (21779) 100000))⟩,
    ⟨489, true, ((mkRat (2336) 15625))⟩,
    ⟨789, true, ((mkRat (32439) 250000))⟩,
    ⟨36, true, ((mkRat (28903) 250000))⟩,
    ⟨478, true, ((mkRat (14427) 40000))⟩,
    ⟨39, true, ((mkRat (634101) 1000000))⟩,
    ⟨246, true, ((mkRat (1707) 6250))⟩,
    ⟨247, true, ((mkRat (673247) 1000000))⟩,
    ⟨346, true, ((mkRat (62251) 500000))⟩,
    ⟨238, true, ((mkRat (352899) 1000000))⟩,
    ⟨248, true, ((mkRat (312471) 500000))⟩,
    ⟨348, true, ((mkRat (66599) 125000))⟩,
    ⟨368, true, ((mkRat (182379) 1000000))⟩,
    ⟨369, true, ((mkRat (120409) 1000000))⟩,
    ⟨69, true, ((mkRat (385867) 1000000))⟩,
    ⟨469, true, ((mkRat (223287) 1000000))⟩,
    ⟨467, true, ((mkRat (157291) 500000))⟩,
    ⟨28, false, ((mkRat (773161) 1000000))⟩,
    ⟨29, false, ((mkRat (114933) 200000))⟩,
    ⟨48, true, ((mkRat (274343) 500000))⟩,
    ⟨37, true, ((mkRat (75403) 250000))⟩,
    ⟨38, true, ((mkRat (888283) 1000000))⟩,
    ⟨39, false, ((mkRat (679361) 1000000))⟩,
    ⟨68, true, ((mkRat (571867) 1000000))⟩,
    ⟨278, true, ((mkRat (197327) 500000))⟩,
    ⟨468, true, ((mkRat (465791) 1000000))⟩,
    ⟨478, true, ((mkRat (18613) 50000))⟩,
    ⟨46, true, ((mkRat (324777) 500000))⟩,
    ⟨36, false, ((mkRat (34617) 200000))⟩,
    ⟨368, true, ((mkRat (184867) 1000000))⟩,
    ⟨39, false, ((mkRat (337949) 500000))⟩,
    ⟨469, false, ((mkRat (25471) 100000))⟩,
    ⟨489, true, ((mkRat (77147) 500000))⟩,
    ⟨36, true, ((mkRat (62999) 500000))⟩,
    ⟨68, false, ((mkRat (74211) 125000))⟩,
    ⟨789, true, ((mkRat (67223) 500000))⟩,
    ⟨39, true, ((mkRat (664371) 1000000))⟩,
    ⟨69, true, ((mkRat (398661) 1000000))⟩,
    ⟨369, true, ((mkRat (31431) 250000))⟩,
    ⟨469, true, ((mkRat (58807) 250000))⟩,
    ⟨36, false, ((mkRat (151513) 1000000))⟩,
    ⟨68, true, ((mkRat (584661) 1000000))⟩,
    ⟨69, false, ((mkRat (50961) 125000))⟩,
    ⟨468, true, ((mkRat (241261) 500000))⟩,
    ⟨26, false, ((mkRat (31149) 125000))⟩,
    ⟨46, true, ((mkRat (66867) 100000))⟩,
    ⟨467, false, ((mkRat (88451) 250000))⟩,
    ⟨26, true, ((mkRat (61889) 250000))⟩,
    ⟨246, false, ((mkRat (279343) 1000000))⟩,
    ⟨246, true, ((mkRat (305947) 1000000))⟩]
theorem ppmp_node_rpmmmmpEndRecords_eq : ppmp_node_rpmmmmpEndRecords = ppmp_node_rpmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmmmpEndArea0_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea1_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea2_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea3_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea4_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea5_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea6_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea7_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea8_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea9_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea10_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea11_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea12_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea13_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea14_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea15_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea16_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea17_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea18_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea19_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea20_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea21_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea22_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea23_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea24_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea25_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea26_checked :
    ppmp_node_rpmmmmpEnd.area.checkSlice .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 ppmp_node_rpmmmmpEndRecords (312,6) = true := by
  decide +kernel

theorem ppmp_node_rpmmmmpEndArea_checked :
    ppmp_node_rpmmmmpEnd.area.check .ppmp ppmp_node_rpmmmmpEndInput ppmp_node_rpmmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 6)] ppmp_node_rpmmmmpEndRecords_eq (by decide +kernel) ppmp_node_rpmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmmmpEndArea0_checked, ppmp_node_rpmmmmpEndArea1_checked, ppmp_node_rpmmmmpEndArea2_checked, ppmp_node_rpmmmmpEndArea3_checked, ppmp_node_rpmmmmpEndArea4_checked, ppmp_node_rpmmmmpEndArea5_checked, ppmp_node_rpmmmmpEndArea6_checked, ppmp_node_rpmmmmpEndArea7_checked, ppmp_node_rpmmmmpEndArea8_checked, ppmp_node_rpmmmmpEndArea9_checked, ppmp_node_rpmmmmpEndArea10_checked, ppmp_node_rpmmmmpEndArea11_checked, ppmp_node_rpmmmmpEndArea12_checked, ppmp_node_rpmmmmpEndArea13_checked, ppmp_node_rpmmmmpEndArea14_checked, ppmp_node_rpmmmmpEndArea15_checked, ppmp_node_rpmmmmpEndArea16_checked, ppmp_node_rpmmmmpEndArea17_checked, ppmp_node_rpmmmmpEndArea18_checked, ppmp_node_rpmmmmpEndArea19_checked, ppmp_node_rpmmmmpEndArea20_checked, ppmp_node_rpmmmmpEndArea21_checked, ppmp_node_rpmmmmpEndArea22_checked, ppmp_node_rpmmmmpEndArea23_checked, ppmp_node_rpmmmmpEndArea24_checked, ppmp_node_rpmmmmpEndArea25_checked, ppmp_node_rpmmmmpEndArea26_checked]

theorem ppmp_node_rpmmmmpEnd_checked : ppmp_node_rpmmmmpEnd.check .ppmp ppmp_node_rpmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmmmpEndSigns_checked ppmp_node_rpmmmmpEndArea_checked
  rw [← ppmp_node_rpmmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmmmp : Branch :=
  .area ppmp_node_rpmmmmpEnd

theorem ppmp_node_rpmmmmp_checked : ppmp_node_rpmmmmp.check .ppmp [((mkRat (208559) 500000), (mkRat (224727) 250000)), ((mkRat (458919) 1000000), (mkRat (846353) 1000000)), ((mkRat (54559) 500000), (mkRat (113733) 500000)), ((mkRat (103147) 1000000), (mkRat (13893) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24111) 62500), (mkRat (12708) 15625)), ((mkRat (27019) 200000), (mkRat (466991) 1000000)), ((mkRat (858483) 1000000), 1), ((mkRat (450323) 1000000), (mkRat (303637) 500000)), ((mkRat (304521) 500000), (mkRat (162713) 200000)), ((mkRat (850671) 1000000), 1), ((mkRat (7484) 15625), (mkRat (773407) 1000000)), ((mkRat (633743) 1000000), (mkRat (217273) 250000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))) = true := by
  change ppmp_node_rpmmmmpEnd.check .ppmp ppmp_node_rpmmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))) = true
  rw [ppmp_node_rpmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
