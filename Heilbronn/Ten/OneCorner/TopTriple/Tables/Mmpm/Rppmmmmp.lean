module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (14444840427) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-17946692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2919381043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (-12153139017) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-93104330639) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-9659480479) 50000000000)),
    .box (0, 8, 9) true ((mkRat (41122437247) 500000000000)),
    .box (1, 2, 8) true ((mkRat (-80044105419) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-9266006637) 100000000000)),
    .box (1, 3, 9) true ((mkRat (1334090339) 62500000000)),
    .box (1, 6, 7) true ((mkRat (1540836123) 100000000000)),
    .box (1, 7, 8) false ((mkRat (-16299801069) 1000000000000)),
    .box (2, 4, 8) false ((mkRat (1995394169) 62500000000)),
    .box (2, 4, 9) false ((mkRat (580818103) 6250000000)),
    .box (2, 7, 9) true ((mkRat (-936967297) 100000000000)),
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .line ⟨1, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨1, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .capacity ⟨(2, 3, 7), [6], 8, ((2, 7, 8), true)⟩ true ((mkRat (272145920151) 500000000000)),
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (98612401) 97656250))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨2, 0, 6, 7, 8⟩ ((2, 6, 8), true),
    .plucker ⟨2, 0, 6, 7, 9⟩ ((2, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 2, 7) true, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (40383) 62500))),
    (.floor (0, 4, 8) false, ((mkRat (93104330639) 200000000000))),
    (.cost (0, 6, 7) true [8], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (63494660233) 500000000000))),
    (.cost (1, 2, 7) true [8, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (4784799299) 31250000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (4, 7, 8) false [9], ((mkRat (279) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (916791) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (308992382459) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (420609314271) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (9926104287) 15625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 6, 7) true .box, ((mkRat (868487004153) 1000000000000))),
    (.cap (1, 7, 8) false .box, ((mkRat (303913683877) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (272145920151) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (190627460251) 500000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (449281) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (213857306719) 500000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (170484617541) 500000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (272358185729) 500000000000))),
    (.cap (4, 6, 7) true .box, ((mkRat (79276980293) 100000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (276954330359) 500000000000))),
    (.cap (6, 7, 9) true .box, ((mkRat (515159761997) 1000000000000)))], #[⟨.relation (.fan (1, 2, 3) 6), [47, 22, 14], ⟨areaIndex (1, 2, 6), false, ((mkRat (449271) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 6), [52, 22, 26], ⟨areaIndex (3, 6, 7), false, ((mkRat (89573) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [54, 28, 36], ⟨areaIndex (2, 4, 8), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [13, 5, 14, 4, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (22343) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [24, 4, 30, 1, 44], ⟨areaIndex (2, 3, 4), true, ((mkRat (27629) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [24, 4, 30, 1, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (8261) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [31, 67, 34, 4, 45], ⟨areaIndex (3, 4, 8), true, ((mkRat (18811) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [29, 0, 16, 4, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (6703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [68, 35, 65, 36, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (10497) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [14, 9, 19, 5, 63], ⟨areaIndex (0, 1, 6), true, ((mkRat (63139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [22, 19, 26, 14, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (16291) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 7⟩), [22, 19, 26, 14, 63], ⟨areaIndex (1, 2, 6), true, ((mkRat (204277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 6, 9⟩), [35, 20, 16, 38, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (104191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 8⟩), [28, 35, 26, 36, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (3147) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [24, 36, 28, 68, 64], ⟨areaIndex (3, 7, 8), true, ((mkRat (174407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [76, 37, 34, 36, 56], ⟨areaIndex (7, 8, 9), true, ((mkRat (49293) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 7), [35, 1, 26, 4, 25, 5, 43], ⟨areaIndex (2, 4, 6), true, ((mkRat (119197) 500000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 6 8), [22, 8, 32, 2, 27, 4, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (444493) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 8), [66, 10, 68, 3, 24, 7, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (301853) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [68, 20, 37, 15, 34, 16, 50], ⟨areaIndex (3, 4, 9), true, ((mkRat (143439) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 4 6 8 9), [70, 20, 39, 16, 37, 19, 50], ⟨areaIndex (4, 6, 9), true, ((mkRat (146111) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 4 6 7 8), [35, 34, 75, 81, 36, 33, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (192639) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 6 7 9), [19, 37, 38, 17, 20, 83, 60], ⟨areaIndex (1, 6, 9), true, ((mkRat (48927) 250000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [23, 37, 28, 81, 24, 74, 57], ⟨areaIndex (2, 4, 9), true, ((mkRat (8019) 40000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 9), [69, 38, 81, 19, 18, 72, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (203653) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 8 9), [34, 19, 21, 72, 86, 75, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (38901) 200000))⟩⟩,
    ⟨.relation (.six 6 7 3 4 8 9), [37, 72, 34, 35, 81, 75, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (91367) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 77, 7, 34, 6, 37, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (67533) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 7), [69, 77, 16, 34, 15, 37, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (111109) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 2 3 4 7), [66, 77, 25, 34, 23, 37, 55], ⟨areaIndex (2, 8, 9), true, ((mkRat (166049) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 3 4 6 7), [65, 77, 35, 34, 72, 37, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (112341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [29, 4, 43], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [88, 4, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (256461) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [22, 73, 14], ⟨areaIndex (1, 2, 3), true, ((mkRat (390277) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [20, 90, 77], ⟨areaIndex (1, 7, 8), true, ((mkRat (60539) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 78, 65], ⟨areaIndex (2, 3, 4), true, ((mkRat (443109) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 7)), [22, 26, 72], ⟨areaIndex (2, 3, 7), true, ((mkRat (34891) 100000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [28, 91, 77], ⟨areaIndex (2, 7, 9), true, ((mkRat (71527) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [76, 34, 77], ⟨areaIndex (3, 7, 9), true, ((mkRat (365993) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [74, 37, 77], ⟨areaIndex (4, 7, 8), true, ((mkRat (295777) 1000000))⟩⟩,
    ⟨.relation (.affine (6, 7, 8, 9)), [77, 75, 92], ⟨areaIndex (6, 7, 9), true, ((mkRat (311631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 4, false⟩, [40, 14, 5, 71, 0, 42], ⟨areaIndex (0, 4, 6), false, ((mkRat (779483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [40, 14, 5, 71, 4, 69], ⟨areaIndex (3, 4, 6), true, ((mkRat (56591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 7, false⟩, [42, 104, 79, 5, 41, 48, 16], ⟨areaIndex (1, 6, 7), false, ((mkRat (406859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 8, 9, false⟩, [42, 104, 79, 5, 89, 34, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (14157) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 3, true⟩, [48, 76, 96, 87, 40, 43], ⟨areaIndex (0, 3, 8), false, ((mkRat (606781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [48, 100, 20, 86, 40, 43], ⟨areaIndex (0, 3, 9), false, ((mkRat (32827) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 1, 3, true⟩, [48, 100, 20, 86, 48], ⟨areaIndex (1, 3, 9), false, ((mkRat (439569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 1, 6, true⟩, [105, 102, 20, 84, 105], ⟨areaIndex (1, 6, 9), false, ((mkRat (409087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 4, 7, true⟩, [105, 102, 20, 84, 16, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (114933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 6, 4, 7, false⟩, [52, 72, 26, 22, 54, 55], ⟨areaIndex (4, 6, 7), false, ((mkRat (45591) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 6, 0, 4, true⟩, [53, 32, 27, 22, 2, 4, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (565621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 2, 4, false⟩, [54, 101, 28, 80, 54], ⟨areaIndex (2, 4, 8), false, ((mkRat (101957) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 4, false⟩, [54, 101, 28, 80, 97, 55], ⟨areaIndex (3, 4, 8), false, ((mkRat (312217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 3, 7, false⟩, [54, 101, 28, 80, 98, 29], ⟨areaIndex (3, 7, 8), true, ((mkRat (186677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 8, 6, 7, false⟩, [54, 101, 28, 80, 26, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (2561) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 3, false⟩, [55, 101, 116, 88, 69, 15], ⟨areaIndex (1, 3, 8), true, ((mkRat (19581) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 2, false⟩, [55, 111, 100, 81, 95, 11, 12], ⟨areaIndex (1, 2, 9), true, ((mkRat (132599) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 2, false⟩, [58, 77, 34, 116, 95, 12, 119], ⟨areaIndex (1, 2, 8), true, ((mkRat (72209) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 2, 4, true⟩, [58, 77, 34, 116, 97, 25, 85], ⟨areaIndex (2, 4, 8), true, ((mkRat (41081) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [58, 77, 34, 116, 104, 35, 82], ⟨areaIndex (4, 6, 8), true, ((mkRat (22363) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 8, 0, 4, false⟩, [112, 117, 101, 122, 103, 46], ⟨areaIndex (0, 4, 8), false, ((mkRat (45619) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 8, 4, 7, false⟩, [112, 117, 101, 122, 112], ⟨areaIndex (4, 7, 8), false, ((mkRat (201693) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 8, 6, 7, true⟩, [112, 117, 101, 122, 112], ⟨areaIndex (6, 7, 8), false, ((mkRat (210049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 0, 4, false⟩, [112, 102, 111, 82, 103, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (250621) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 3, 4, false⟩, [112, 102, 111, 82, 104, 55], ⟨areaIndex (3, 4, 9), false, ((mkRat (31743) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 7), 9, 4, 6, true⟩, [112, 102, 111, 82, 112], ⟨areaIndex (4, 6, 9), false, ((mkRat (75723) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [124, 77, 37, 111, 11, 12, 120], ⟨areaIndex (1, 2, 9), true, ((mkRat (811) 2500))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [124, 77, 37, 111, 69, 15, 118], ⟨areaIndex (1, 3, 9), true, ((mkRat (148493) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 4, true⟩, [124, 77, 37, 111, 25, 121], ⟨areaIndex (2, 4, 9), true, ((mkRat (253639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 8, true⟩, [124, 77, 37, 111, 114, 28], ⟨areaIndex (2, 8, 9), false, ((mkRat (112783) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [124, 77, 37, 111, 29, 88], ⟨areaIndex (3, 4, 9), true, ((mkRat (42413) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 4, 6, false⟩, [124, 77, 37, 111, 35, 122], ⟨areaIndex (4, 6, 9), true, ((mkRat (223717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 6, 7, true⟩, [124, 77, 37, 111, 112, 125], ⟨areaIndex (6, 7, 9), false, ((mkRat (103323) 250000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 1, 9, false⟩, [135, 77, 106, 117, 110, 20], ⟨areaIndex (1, 8, 9), false, ((mkRat (170101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 2, 4, true⟩, [135, 77, 106, 117, 78, 25, 131], ⟨areaIndex (2, 4, 8), true, ((mkRat (22939) 62500))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 9), 8, 4, 6, false⟩, [135, 77, 106, 117, 35, 134], ⟨areaIndex (4, 6, 8), true, ((mkRat (24563) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [99, 129, 20], ⟨areaIndex (1, 2, 7), true, ((mkRat (155007) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [100, 130, 20], ⟨areaIndex (1, 3, 7), true, ((mkRat (755979) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 8), [137, 28, 101], ⟨areaIndex (2, 4, 7), true, ((mkRat (755801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [55, 133, 111], ⟨areaIndex (3, 7, 9), false, ((mkRat (15013) 31250))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [116, 34, 77], ⟨areaIndex (3, 7, 9), true, ((mkRat (378263) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [142, 34, 77], ⟨areaIndex (3, 7, 8), false, ((mkRat (28883) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 8), [112, 138, 117], ⟨areaIndex (4, 7, 8), false, ((mkRat (190693) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [111, 37, 77], ⟨areaIndex (4, 7, 8), true, ((mkRat (306519) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [145, 111, 37], ⟨areaIndex (7, 8, 9), false, ((mkRat (173453) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 9) 8), [77, 117, 106], ⟨areaIndex (6, 7, 9), true, ((mkRat (157141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [24, 4, 88, 1, 107], ⟨areaIndex (2, 3, 4), true, ((mkRat (23199) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [24, 4, 88, 1, 51], ⟨areaIndex (0, 3, 8), true, ((mkRat (425667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [133, 150, 34, 4, 108], ⟨areaIndex (3, 4, 8), true, ((mkRat (217441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [116, 130, 34, 140, 142], ⟨areaIndex (1, 3, 8), true, ((mkRat (52349) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [133, 0, 18, 4, 126], ⟨areaIndex (1, 3, 4), true, ((mkRat (215269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 9⟩), [134, 0, 18, 113, 126], ⟨areaIndex (1, 4, 6), true, ((mkRat (146453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [151, 93, 146, 4, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (278383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [111, 155, 37, 93, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (34599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [151, 18, 37, 153, 127], ⟨areaIndex (1, 4, 8), true, ((mkRat (63387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 7, 8⟩), [149, 146, 141, 151, 55], ⟨areaIndex (2, 4, 8), true, ((mkRat (189841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 6, 7, 8, 9⟩), [111, 138, 37, 35, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (60813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 7, 9⟩), [159, 19, 154, 148, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (147263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 7⟩), [24, 96, 28, 152, 144], ⟨areaIndex (1, 2, 8), true, ((mkRat (11771) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [24, 90, 34, 161, 132], ⟨areaIndex (1, 3, 8), true, ((mkRat (292729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [34, 157, 37, 162, 136], ⟨areaIndex (3, 4, 8), true, ((mkRat (57339) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [24, 146, 28, 163, 114], ⟨areaIndex (3, 7, 8), true, ((mkRat (52399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [24, 37, 158, 34, 115], ⟨areaIndex (2, 8, 9), true, ((mkRat (196201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [132, 115, 24, 37, 34], ⟨areaIndex (2, 4, 8), false, ((mkRat (59783) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [164, 37, 34, 146, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (69181) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [164, 37, 34, 146, 115], ⟨areaIndex (7, 8, 9), true, ((mkRat (30747) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 7, 9⟩), [115, 147, 164, 37, 34], ⟨areaIndex (4, 7, 8), false, ((mkRat (93179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 8⟩), [37, 160, 18, 106, 128], ⟨areaIndex (1, 8, 9), true, ((mkRat (25041) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 7, 8⟩), [37, 20, 18, 168, 136], ⟨areaIndex (4, 7, 9), true, ((mkRat (67449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [99, 37, 165, 171, 147], ⟨areaIndex (2, 4, 9), true, ((mkRat (172171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [143, 37, 34, 171, 147], ⟨areaIndex (3, 4, 9), true, ((mkRat (13757) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 7, 8⟩), [127, 147, 34, 171, 37], ⟨areaIndex (3, 7, 9), false, ((mkRat (457137) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 3 7 8 9), [164, 156, 168, 4, 34, 93, 123], ⟨areaIndex (3, 7, 9), true, ((mkRat (15687) 40000))⟩⟩,
    ⟨.relation (.six 1 2 3 4 7 9), [171, 95, 175, 11, 173, 139, 55], ⟨areaIndex (1, 2, 9), true, ((mkRat (24437) 62500))⟩⟩,
    ⟨.relation (.six 1 2 3 7 8 9), [164, 176, 168, 95, 34, 139, 174], ⟨areaIndex (1, 2, 8), true, ((mkRat (468191) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 4 7 8 9), [168, 11, 37, 139, 171, 177, 169], ⟨areaIndex (1, 2, 9), true, ((mkRat (415219) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 8), [166, 109, 149, 170, 24, 18, 167], ⟨areaIndex (1, 2, 9), false, ((mkRat (28501) 62500))⟩⟩,
    ⟨.relation (.six 1 9 2 3 4 8), [149, 170, 167, 178, 24, 18, 166], ⟨areaIndex (1, 3, 9), true, ((mkRat (103991) 250000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [98, 170, 28, 180, 24, 20, 179], ⟨areaIndex (3, 7, 8), true, ((mkRat (29691) 125000))⟩⟩,
    ⟨.relation (.six 2 4 3 7 8 9), [174, 166, 168, 149, 34, 141, 172], ⟨areaIndex (3, 7, 8), false, ((mkRat (55913) 250000))⟩⟩]⟩, .interval 181 182⟩

def mmpm_node_rppmmmmpEndInput : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))]

def mmpm_node_rppmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))

def mmpm_node_rppmmmmpEndSignData1 : List SignStep := (mmpm_node_rppmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmmmpEndFacts1 : List SFact := mmpm_node_rppmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmpEndFacts0
theorem mmpm_node_rppmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts0 mmpm_node_rppmmmmpEndSignData1 = some mmpm_node_rppmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmmpEndSignData2 : List SignStep := (mmpm_node_rppmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmmmpEndFacts2 : List SFact := mmpm_node_rppmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmpEndFacts1
theorem mmpm_node_rppmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts1 mmpm_node_rppmmmmpEndSignData2 = some mmpm_node_rppmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmmpEndSignData3 : List SignStep := (mmpm_node_rppmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmmmpEndFacts3 : List SFact := mmpm_node_rppmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmpEndFacts2
theorem mmpm_node_rppmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts2 mmpm_node_rppmmmmpEndSignData3 = some mmpm_node_rppmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmmpEndSignData4 : List SignStep := (mmpm_node_rppmmmmpEnd.signs.drop 24).take 8
def mmpm_node_rppmmmmpEndFacts4 : List SFact := mmpm_node_rppmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmpEndFacts3
theorem mmpm_node_rppmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts3 mmpm_node_rppmmmmpEndSignData4 = some mmpm_node_rppmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts0 mmpm_node_rppmmmmpEnd.signs = some mmpm_node_rppmmmmpEndFacts4 := by
  let chunks := mmpm_node_rppmmmmpEndSignData1 ++ (mmpm_node_rppmmmmpEndSignData2 ++ (mmpm_node_rppmmmmpEndSignData3 ++ (mmpm_node_rppmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts0 steps = some mmpm_node_rppmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmmpEndSigns3_checked (mmpm_node_rppmmmmpEndSigns4_checked))))

theorem mmpm_node_rppmmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds5_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds6_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds7_checked :
    (listSlice mmpm_node_rppmmmmpEnd.area.seeds (56,6)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndSeeds_checked : mmpm_node_rppmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmpEndSeeds0_checked, mmpm_node_rppmmmmpEndSeeds1_checked, mmpm_node_rppmmmmpEndSeeds2_checked, mmpm_node_rppmmmmpEndSeeds3_checked, mmpm_node_rppmmmmpEndSeeds4_checked, mmpm_node_rppmmmmpEndSeeds5_checked, mmpm_node_rppmmmmpEndSeeds6_checked, mmpm_node_rppmmmmpEndSeeds7_checked]

def mmpm_node_rppmmmmpEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨27, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (40383) 62500))⟩,
    ⟨48, true, ((mkRat (93104330639) 200000000000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (63494660233) 500000000000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (4784799299) 31250000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (347) 500))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨348, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (347) 500))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (916791) 1000000))⟩,
    ⟨17, false, ((mkRat (916791) 1000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨38, false, ((mkRat (308992382459) 500000000000))⟩,
    ⟨39, false, ((mkRat (420609314271) 500000000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨123, false, ((mkRat (9926104287) 15625000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨167, false, ((mkRat (868487004153) 1000000000000))⟩,
    ⟨178, false, ((mkRat (303913683877) 500000000000))⟩,
    ⟨234, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨237, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨238, false, ((mkRat (190627460251) 500000000000))⟩,
    ⟨247, false, ((mkRat (449281) 500000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨348, false, ((mkRat (213857306719) 500000000000))⟩,
    ⟨378, false, ((mkRat (170484617541) 500000000000))⟩,
    ⟨379, false, ((mkRat (272358185729) 500000000000))⟩,
    ⟨467, false, ((mkRat (79276980293) 100000000000))⟩,
    ⟨478, false, ((mkRat (276954330359) 500000000000))⟩,
    ⟨679, false, ((mkRat (515159761997) 1000000000000))⟩,
    ⟨126, false, ((mkRat (449271) 1000000))⟩,
    ⟨367, false, ((mkRat (89573) 250000))⟩,
    ⟨248, false, ((mkRat (263281) 500000))⟩,
    ⟨346, true, ((mkRat (22343) 200000))⟩,
    ⟨234, true, ((mkRat (27629) 62500))⟩,
    ⟨38, true, ((mkRat (8261) 20000))⟩,
    ⟨348, true, ((mkRat (18811) 125000))⟩,
    ⟨134, true, ((mkRat (6703) 40000))⟩,
    ⟨468, true, ((mkRat (10497) 62500))⟩,
    ⟨16, true, ((mkRat (63139) 250000))⟩,
    ⟨367, true, ((mkRat (16291) 100000))⟩,
    ⟨126, true, ((mkRat (204277) 1000000))⟩,
    ⟨479, true, ((mkRat (104191) 1000000))⟩,
    ⟨678, true, ((mkRat (3147) 31250))⟩,
    ⟨378, true, ((mkRat (174407) 1000000))⟩,
    ⟨789, true, ((mkRat (49293) 500000))⟩,
    ⟨246, true, ((mkRat (119197) 500000))⟩,
    ⟨46, true, ((mkRat (444493) 1000000))⟩,
    ⟨248, true, ((mkRat (301853) 1000000))⟩,
    ⟨349, true, ((mkRat (143439) 1000000))⟩,
    ⟨469, true, ((mkRat (146111) 1000000))⟩,
    ⟨468, true, ((mkRat (192639) 1000000))⟩,
    ⟨169, true, ((mkRat (48927) 250000))⟩,
    ⟨249, true, ((mkRat (8019) 40000))⟩,
    ⟨139, true, ((mkRat (203653) 1000000))⟩,
    ⟨138, true, ((mkRat (38901) 200000))⟩,
    ⟨348, true, ((mkRat (91367) 500000))⟩,
    ⟨89, true, ((mkRat (67533) 250000))⟩,
    ⟨189, true, ((mkRat (111109) 1000000))⟩,
    ⟨289, true, ((mkRat (166049) 1000000))⟩,
    ⟨689, true, ((mkRat (112341) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨48, true, ((mkRat (256461) 500000))⟩,
    ⟨123, true, ((mkRat (390277) 1000000))⟩,
    ⟨178, true, ((mkRat (60539) 200000))⟩,
    ⟨234, true, ((mkRat (443109) 1000000))⟩,
    ⟨237, true, ((mkRat (34891) 100000))⟩,
    ⟨279, true, ((mkRat (71527) 200000))⟩,
    ⟨379, true, ((mkRat (365993) 1000000))⟩,
    ⟨478, true, ((mkRat (295777) 1000000))⟩,
    ⟨679, true, ((mkRat (311631) 1000000))⟩,
    ⟨46, false, ((mkRat (779483) 1000000))⟩,
    ⟨346, true, ((mkRat (56591) 500000))⟩,
    ⟨167, false, ((mkRat (406859) 500000))⟩,
    ⟨689, true, ((mkRat (14157) 125000))⟩,
    ⟨38, false, ((mkRat (606781) 1000000))⟩,
    ⟨39, false, ((mkRat (32827) 40000))⟩,
    ⟨139, false, ((mkRat (439569) 1000000))⟩,
    ⟨169, false, ((mkRat (409087) 1000000))⟩,
    ⟨479, true, ((mkRat (114933) 1000000))⟩,
    ⟨467, false, ((mkRat (45591) 62500))⟩,
    ⟨46, true, ((mkRat (565621) 1000000))⟩,
    ⟨248, false, ((mkRat (101957) 200000))⟩,
    ⟨348, false, ((mkRat (312217) 1000000))⟩,
    ⟨378, true, ((mkRat (186677) 1000000))⟩,
    ⟨678, true, ((mkRat (2561) 25000))⟩,
    ⟨138, true, ((mkRat (19581) 100000))⟩,
    ⟨129, true, ((mkRat (132599) 500000))⟩,
    ⟨128, true, ((mkRat (72209) 200000))⟩,
    ⟨248, true, ((mkRat (41081) 125000))⟩,
    ⟨468, true, ((mkRat (22363) 100000))⟩,
    ⟨48, false, ((mkRat (45619) 62500))⟩,
    ⟨478, false, ((mkRat (201693) 500000))⟩,
    ⟨678, false, ((mkRat (210049) 1000000))⟩,
    ⟨49, false, ((mkRat (250621) 500000))⟩,
    ⟨349, false, ((mkRat (31743) 100000))⟩,
    ⟨469, false, ((mkRat (75723) 250000))⟩,
    ⟨129, true, ((mkRat (811) 2500))⟩,
    ⟨139, true, ((mkRat (148493) 500000))⟩,
    ⟨249, true, ((mkRat (253639) 1000000))⟩,
    ⟨289, false, ((mkRat (112783) 500000))⟩,
    ⟨349, true, ((mkRat (42413) 200000))⟩,
    ⟨469, true, ((mkRat (223717) 1000000))⟩,
    ⟨679, false, ((mkRat (103323) 250000))⟩,
    ⟨189, false, ((mkRat (170101) 1000000))⟩,
    ⟨248, true, ((mkRat (22939) 62500))⟩,
    ⟨468, true, ((mkRat (24563) 100000))⟩,
    ⟨127, true, ((mkRat (155007) 200000))⟩,
    ⟨137, true, ((mkRat (755979) 1000000))⟩,
    ⟨247, true, ((mkRat (755801) 1000000))⟩,
    ⟨379, false, ((mkRat (15013) 31250))⟩,
    ⟨379, true, ((mkRat (378263) 1000000))⟩,
    ⟨378, false, ((mkRat (28883) 100000))⟩,
    ⟨478, false, ((mkRat (190693) 500000))⟩,
    ⟨478, true, ((mkRat (306519) 1000000))⟩,
    ⟨789, false, ((mkRat (173453) 1000000))⟩,
    ⟨679, true, ((mkRat (157141) 500000))⟩,
    ⟨234, true, ((mkRat (23199) 50000))⟩,
    ⟨38, true, ((mkRat (425667) 1000000))⟩,
    ⟨348, true, ((mkRat (217441) 1000000))⟩,
    ⟨138, true, ((mkRat (52349) 200000))⟩,
    ⟨134, true, ((mkRat (215269) 1000000))⟩,
    ⟨146, true, ((mkRat (146453) 1000000))⟩,
    ⟨48, true, ((mkRat (278383) 500000))⟩,
    ⟨49, true, ((mkRat (34599) 100000))⟩,
    ⟨148, true, ((mkRat (63387) 500000))⟩,
    ⟨248, true, ((mkRat (189841) 500000))⟩,
    ⟨469, true, ((mkRat (60813) 250000))⟩,
    ⟨169, true, ((mkRat (147263) 500000))⟩,
    ⟨128, true, ((mkRat (11771) 31250))⟩,
    ⟨138, true, ((mkRat (292729) 1000000))⟩,
    ⟨348, true, ((mkRat (57339) 250000))⟩,
    ⟨378, true, ((mkRat (52399) 250000))⟩,
    ⟨289, true, ((mkRat (196201) 1000000))⟩,
    ⟨248, false, ((mkRat (59783) 125000))⟩,
    ⟨348, true, ((mkRat (69181) 250000))⟩,
    ⟨789, true, ((mkRat (30747) 200000))⟩,
    ⟨478, false, ((mkRat (93179) 250000))⟩,
    ⟨189, true, ((mkRat (25041) 200000))⟩,
    ⟨479, true, ((mkRat (67449) 500000))⟩,
    ⟨249, true, ((mkRat (172171) 500000))⟩,
    ⟨349, true, ((mkRat (13757) 50000))⟩,
    ⟨379, false, ((mkRat (457137) 1000000))⟩,
    ⟨379, true, ((mkRat (15687) 40000))⟩,
    ⟨129, true, ((mkRat (24437) 62500))⟩,
    ⟨128, true, ((mkRat (468191) 1000000))⟩,
    ⟨129, true, ((mkRat (415219) 1000000))⟩,
    ⟨129, false, ((mkRat (28501) 62500))⟩,
    ⟨139, true, ((mkRat (103991) 250000))⟩,
    ⟨378, true, ((mkRat (29691) 125000))⟩,
    ⟨378, false, ((mkRat (55913) 250000))⟩]
theorem mmpm_node_rppmmmmpEndRecords_eq : mmpm_node_rppmmmmpEndRecords = mmpm_node_rppmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmpEndArea0_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea1_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea2_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea3_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea4_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea5_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea6_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea7_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea8_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea9_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea10_checked :
    mmpm_node_rppmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 mmpm_node_rppmmmmpEndRecords (120,1) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmpEndArea_checked :
    mmpm_node_rppmmmmpEnd.area.check .mmpm mmpm_node_rppmmmmpEndInput mmpm_node_rppmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 1)] mmpm_node_rppmmmmpEndRecords_eq (by decide +kernel) mmpm_node_rppmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmpEndArea0_checked, mmpm_node_rppmmmmpEndArea1_checked, mmpm_node_rppmmmmpEndArea2_checked, mmpm_node_rppmmmmpEndArea3_checked, mmpm_node_rppmmmmpEndArea4_checked, mmpm_node_rppmmmmpEndArea5_checked, mmpm_node_rppmmmmpEndArea6_checked, mmpm_node_rppmmmmpEndArea7_checked, mmpm_node_rppmmmmpEndArea8_checked, mmpm_node_rppmmmmpEndArea9_checked, mmpm_node_rppmmmmpEndArea10_checked]

theorem mmpm_node_rppmmmmpEnd_checked : mmpm_node_rppmmmmpEnd.check .mmpm mmpm_node_rppmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmmmpEndSigns_checked mmpm_node_rppmmmmpEndArea_checked
  rw [← mmpm_node_rppmmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmmmp : Branch :=
  .area mmpm_node_rppmmmmpEnd

theorem mmpm_node_rppmmmmp_checked : mmpm_node_rppmmmmp.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24387) 100000), (mkRat (834417) 1000000)), ((mkRat (23547) 200000), (mkRat (268693) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (620539) 1000000), (mkRat (448253) 500000)), ((mkRat (383561) 1000000), (mkRat (680931) 1000000)), ((mkRat (393791) 1000000), (mkRat (21547) 31250)), ((mkRat (62407) 100000), (mkRat (220291) 250000))] (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true := by
  change mmpm_node_rppmmmmpEnd.check .mmpm mmpm_node_rppmmmmpEndInput (Bracket.fact (2, 6, 7) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))) = true
  rw [mmpm_node_rppmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
