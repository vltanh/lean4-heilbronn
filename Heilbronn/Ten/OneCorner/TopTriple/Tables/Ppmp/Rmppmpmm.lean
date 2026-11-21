module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmpmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-13330778583) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-23028064821) 50000000000)),
    .box (0, 4, 6) false ((mkRat (-3237391373) 20000000000)),
    .box (0, 4, 9) false ((mkRat (-26617779221) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-170871503631) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-208726634067) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-65283742909) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (7104786681) 250000000000)),
    .box (1, 7, 9) true ((mkRat (3845170673) 50000000000)),
    .box (2, 4, 9) false ((mkRat (-19041571557) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (26162062407) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-45345348039) 500000000000)),
    .box (3, 6, 8) false ((mkRat (10751982067) 200000000000)),
    .box (6, 7, 9) true ((mkRat (92327044131) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 7, 9), [], 4, ((4, 6, 9), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (597156316357) 1000000000000)),
    .capacity ⟨(2, 4, 8), [6], 9, ((2, 8, 9), false)⟩ false ((mkRat (41569) 62500)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (45070118373) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (429841) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (395188508103) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (245446518297) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (104853) 250000))),
    (.floor (0, 2, 7) true, ((mkRat (10354338603) 62500000000))),
    (.floor (0, 2, 8) true, ((mkRat (96400065699) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (47603717517) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (86681) 500000))),
    (.floor (0, 3, 9) true, ((mkRat (23028064821) 50000000000))),
    (.floor (0, 4, 7) false, ((mkRat (16069263563) 20000000000))),
    (.floor (0, 4, 8) false, ((mkRat (354787) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 2, 8) true, ((mkRat (450766307601) 1000000000000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (731787189) 4000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (246814037143) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (233439935983) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239151511393) 250000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (193611500233) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (420091) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (813370435357) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (597156316357) 1000000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (79896991647) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (64919838931) 100000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (28150060679) 50000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (26035170929) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (9186707431) 15625000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (180211897453) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (6287269681) 15625000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [39, 31, 11], ⟨areaIndex (0, 8, 9), false, ((mkRat (380199) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [42, 19, 23], ⟨areaIndex (3, 6, 7), false, ((mkRat (234091) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [43, 31, 24], ⟨areaIndex (1, 3, 9), false, ((mkRat (627371) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [47, 26, 31], ⟨areaIndex (2, 3, 9), false, ((mkRat (188501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 16, 10, 13, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (755009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [19, 3, 23, 1, 42], ⟨areaIndex (0, 1, 6), true, ((mkRat (36529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [28, 1, 19, 56, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (233769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [28, 23, 19, 34, 53], ⟨areaIndex (1, 6, 8), true, ((mkRat (221683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [29, 12, 32, 10, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (158939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [33, 16, 12, 36, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (21631) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [26, 16, 8, 36, 48], ⟨areaIndex (0, 8, 9), true, ((mkRat (192821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [32, 62, 13, 36, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (11207) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [26, 21, 31, 17, 45], ⟨areaIndex (2, 3, 8), true, ((mkRat (166563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 3, 9⟩), [26, 21, 31, 17, 47], ⟨areaIndex (1, 8, 9), true, ((mkRat (189099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [29, 22, 32, 21, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (33873) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [31, 15, 11, 35, 52], ⟨areaIndex (3, 6, 9), true, ((mkRat (27081) 200000))⟩⟩,
    ⟨.relation (.six 0 2 1 3 6 8), [19, 8, 28, 0, 59, 5, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (5251) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [19, 12, 23, 9, 53, 37, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (35837) 125000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 8 9), [64, 15, 31, 68, 26, 58, 55], ⟨areaIndex (0, 6, 8), true, ((mkRat (86113) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [18, 70, 27, 4, 19, 13, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (111241) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [35, 1, 62, 19, 15, 21, 54], ⟨areaIndex (0, 6, 8), true, ((mkRat (97589) 500000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 8 9), [31, 2, 62, 18, 11, 22, 39], ⟨areaIndex (1, 4, 9), true, ((mkRat (56373) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 4 7), [6, 29, 12, 64, 7, 66, 39], ⟨areaIndex (2, 4, 7), true, ((mkRat (12141) 31250))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [64, 33, 31, 74, 26, 60, 51], ⟨areaIndex (2, 3, 9), true, ((mkRat (636) 3125))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [20, 63, 29, 73, 21, 33, 44], ⟨areaIndex (3, 4, 9), true, ((mkRat (178001) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 8), [1, 35, 21, 15, 4, 67, 39], ⟨areaIndex (1, 6, 9), true, ((mkRat (147523) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [18, 36, 22, 30, 21, 33, 49], ⟨areaIndex (1, 7, 9), true, ((mkRat (21077) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [1, 35, 19, 62, 57, 31, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (29293) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 63, 9, 26, 6, 31, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (53131) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 6 7), [19, 36, 23, 31, 20, 35, 45], ⟨areaIndex (3, 6, 7), true, ((mkRat (67657) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [66, 9, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (89261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [67, 79, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (462749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [31, 83, 80], ⟨areaIndex (0, 3, 8), true, ((mkRat (768273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [31, 39, 80], ⟨areaIndex (0, 3, 9), false, ((mkRat (157059) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [41, 80, 36], ⟨areaIndex (0, 7, 9), false, ((mkRat (468923) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [27, 19, 71], ⟨areaIndex (1, 3, 4), true, ((mkRat (297241) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [81, 19, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (160657) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [75, 26, 31], ⟨areaIndex (2, 3, 8), true, ((mkRat (4869) 12500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [76, 31, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (383071) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 67, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (64281) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [33, 63, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (29807) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [38, 27, 69, 79, 61, 30, 33], ⟨areaIndex (6, 7, 9), true, ((mkRat (116841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [39, 31, 80, 83, 1, 43], ⟨areaIndex (1, 3, 9), false, ((mkRat (504427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [39, 31, 80, 83, 2, 87, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (27897) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [85, 67, 15, 79, 2, 87, 95], ⟨areaIndex (1, 4, 6), true, ((mkRat (70287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 8, true⟩, [85, 67, 15, 79, 4, 21, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (55197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [41, 36, 80, 61, 5, 25, 89], ⟨areaIndex (2, 3, 9), true, ((mkRat (225513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [41, 36, 80, 61, 82, 92], ⟨areaIndex (4, 8, 9), true, ((mkRat (1948) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 8, true⟩, [86, 93, 15, 14, 82, 92, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (216961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 3, 8, true⟩, [42, 81, 23, 19, 43, 29], ⟨areaIndex (3, 6, 8), false, ((mkRat (216327) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 7, 8, true⟩, [42, 81, 23, 19, 44, 50], ⟨areaIndex (6, 7, 8), false, ((mkRat (74531) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [43, 91, 97, 19, 43], ⟨areaIndex (1, 6, 8), false, ((mkRat (199483) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [43, 91, 97, 19, 88, 29], ⟨areaIndex (3, 6, 7), true, ((mkRat (137601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [47, 31, 26, 98, 5, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (60991) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [47, 31, 26, 98, 6, 9, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (465637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 1, true⟩, [101, 35, 31, 67, 1, 57, 4], ⟨areaIndex (0, 1, 9), true, ((mkRat (127717) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [101, 35, 31, 67, 87, 96, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (18391) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 6, true⟩, [101, 35, 31, 67, 19, 103], ⟨areaIndex (1, 6, 9), false, ((mkRat (207459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 7, true⟩, [101, 35, 31, 67, 88, 23, 44], ⟨areaIndex (1, 7, 9), false, ((mkRat (251379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 8, true⟩, [101, 35, 31, 67, 21, 97], ⟨areaIndex (1, 8, 9), true, ((mkRat (417) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 3, 6, false⟩, [101, 35, 31, 67, 101], ⟨areaIndex (3, 6, 9), false, ((mkRat (123327) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, true⟩, [101, 35, 31, 67, 90, 100], ⟨areaIndex (4, 8, 9), true, ((mkRat (64489) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [51, 36, 113, 33, 9, 10, 84], ⟨areaIndex (0, 3, 9), true, ((mkRat (122709) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [51, 36, 113, 33, 87, 88, 21], ⟨areaIndex (1, 3, 9), true, ((mkRat (24791) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [51, 36, 113, 33, 27, 104, 91], ⟨areaIndex (3, 6, 9), true, ((mkRat (32017) 200000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 0, 8, true⟩, [102, 36, 35, 93, 72, 16], ⟨areaIndex (0, 8, 9), true, ((mkRat (221903) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [31, 114, 117], ⟨areaIndex (0, 3, 8), true, ((mkRat (805739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [105, 116, 15], ⟨areaIndex (0, 3, 6), false, ((mkRat (14273) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [27, 19, 96], ⟨areaIndex (1, 3, 4), true, ((mkRat (163287) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [104, 19, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (323601) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [31, 115, 111], ⟨areaIndex (1, 3, 8), true, ((mkRat (174539) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [116, 19, 77], ⟨areaIndex (1, 3, 9), true, ((mkRat (12519) 31250))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [78, 111, 36], ⟨areaIndex (1, 7, 8), true, ((mkRat (117529) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [31, 116, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (69217) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [33, 113, 36], ⟨areaIndex (4, 7, 8), true, ((mkRat (157489) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [36, 93, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (302841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [120, 124, 121, 22, 43], ⟨areaIndex (1, 4, 7), true, ((mkRat (45151) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [27, 1, 19, 9, 119], ⟨areaIndex (1, 3, 4), true, ((mkRat (360171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [125, 1, 19, 118, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (137511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [125, 9, 49, 119, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (25639) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 8, 9⟩), [125, 15, 130, 35, 112], ⟨areaIndex (0, 6, 8), true, ((mkRat (117093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [125, 23, 19, 127, 103], ⟨areaIndex (3, 6, 7), true, ((mkRat (75633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [29, 128, 126, 121, 44], ⟨areaIndex (3, 4, 7), true, ((mkRat (102923) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [16, 35, 132, 36, 102], ⟨areaIndex (0, 8, 9), true, ((mkRat (115819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [30, 108, 33, 123, 110], ⟨areaIndex (3, 4, 9), true, ((mkRat (2533) 12500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [129, 15, 131, 107, 19, 106, 105], ⟨areaIndex (1, 4, 6), true, ((mkRat (179609) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 6 7), [131, 61, 133, 106, 134, 15, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (6863) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [35, 1, 135, 19, 15, 122, 94], ⟨areaIndex (0, 6, 8), true, ((mkRat (15667) 62500))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [33, 19, 30, 137, 136, 23, 109], ⟨areaIndex (3, 4, 7), true, ((mkRat (42609) 200000))⟩⟩,
    ⟨.relation (.six 4 7 3 6 8 9), [125, 33, 35, 140, 31, 138, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (35997) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 8), [1, 35, 122, 15, 4, 141, 39], ⟨areaIndex (1, 6, 9), true, ((mkRat (19957) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [1, 35, 19, 135, 57, 31, 119], ⟨areaIndex (1, 8, 9), true, ((mkRat (44001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [39, 130, 139], ⟨areaIndex (3, 6, 8), false, ((mkRat (204033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [141, 130, 15], ⟨areaIndex (0, 3, 9), true, ((mkRat (548007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [31, 145, 135], ⟨areaIndex (0, 3, 8), true, ((mkRat (174529) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [31, 39, 135], ⟨areaIndex (0, 3, 9), false, ((mkRat (304561) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [141, 19, 142], ⟨areaIndex (1, 3, 9), true, ((mkRat (432641) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [31, 148, 143], ⟨areaIndex (1, 3, 8), true, ((mkRat (372823) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [31, 141, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (73197) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 8, false⟩, [39, 150, 139, 130, 39], ⟨areaIndex (0, 6, 8), false, ((mkRat (292753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 8, true⟩, [147, 141, 15, 130, 4, 149, 143], ⟨areaIndex (1, 6, 8), true, ((mkRat (4809) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 3, false⟩, [43, 150, 152, 19, 1, 146], ⟨areaIndex (0, 3, 6), true, ((mkRat (293189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 6, true⟩, [144, 35, 31, 141, 153, 151], ⟨areaIndex (0, 6, 9), false, ((mkRat (18499) 200000))⟩⟩]⟩, .interval 15 154⟩

def ppmp_node_rmppmpmmEndInput : Box := [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))]

def ppmp_node_rmppmpmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmppmpmmEndSignData1 : List SignStep := (ppmp_node_rmppmpmmEnd.signs.drop 0).take 8
def ppmp_node_rmppmpmmEndFacts1 : List SFact := ppmp_node_rmppmpmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmmEndFacts0
theorem ppmp_node_rmppmpmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts0 ppmp_node_rmppmpmmEndSignData1 = some ppmp_node_rmppmpmmEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmpmmEndSignData2 : List SignStep := (ppmp_node_rmppmpmmEnd.signs.drop 8).take 8
def ppmp_node_rmppmpmmEndFacts2 : List SFact := ppmp_node_rmppmpmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmmEndFacts1
theorem ppmp_node_rmppmpmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts1 ppmp_node_rmppmpmmEndSignData2 = some ppmp_node_rmppmpmmEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmpmmEndSignData3 : List SignStep := (ppmp_node_rmppmpmmEnd.signs.drop 16).take 7
def ppmp_node_rmppmpmmEndFacts3 : List SFact := ppmp_node_rmppmpmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmpmmEndFacts2
theorem ppmp_node_rmppmpmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts2 ppmp_node_rmppmpmmEndSignData3 = some ppmp_node_rmppmpmmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts0 ppmp_node_rmppmpmmEnd.signs = some ppmp_node_rmppmpmmEndFacts3 := by
  let chunks := ppmp_node_rmppmpmmEndSignData1 ++ (ppmp_node_rmppmpmmEndSignData2 ++ (ppmp_node_rmppmpmmEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts0 steps = some ppmp_node_rmppmpmmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmpmmEndSigns1_checked (replaySigns_compose ppmp_node_rmppmpmmEndSigns2_checked (ppmp_node_rmppmpmmEndSigns3_checked)))

theorem ppmp_node_rmppmpmmEndSeeds0_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds1_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds2_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds3_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds4_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds5_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds6_checked :
    (listSlice ppmp_node_rmppmpmmEnd.area.seeds (48,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndSeeds_checked : ppmp_node_rmppmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpmmEndSeeds0_checked, ppmp_node_rmppmpmmEndSeeds1_checked, ppmp_node_rmppmpmmEndSeeds2_checked, ppmp_node_rmppmpmmEndSeeds3_checked, ppmp_node_rmppmpmmEndSeeds4_checked, ppmp_node_rmppmpmmEndSeeds5_checked, ppmp_node_rmppmpmmEndSeeds6_checked]

def ppmp_node_rmppmpmmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (45070118373) 250000000000))⟩,
    ⟨13, true, ((mkRat (429841) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (395188508103) 1000000000000))⟩,
    ⟨18, true, ((mkRat (245446518297) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (104853) 250000))⟩,
    ⟨27, true, ((mkRat (10354338603) 62500000000))⟩,
    ⟨28, true, ((mkRat (96400065699) 250000000000))⟩,
    ⟨34, true, ((mkRat (47603717517) 50000000000))⟩,
    ⟨37, true, ((mkRat (86681) 500000))⟩,
    ⟨39, true, ((mkRat (23028064821) 50000000000))⟩,
    ⟨47, true, ((mkRat (16069263563) 20000000000))⟩,
    ⟨48, true, ((mkRat (354787) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨128, true, ((mkRat (450766307601) 1000000000000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (731787189) 4000000000))⟩,
    ⟨34, false, ((mkRat (246814037143) 250000000000))⟩,
    ⟨38, false, ((mkRat (233439935983) 250000000000))⟩,
    ⟨47, false, ((mkRat (239151511393) 250000000000))⟩,
    ⟨78, false, ((mkRat (193611500233) 250000000000))⟩,
    ⟨137, false, ((mkRat (420091) 1000000))⟩,
    ⟨138, false, ((mkRat (813370435357) 1000000000000))⟩,
    ⟨178, false, ((mkRat (597156316357) 1000000000000))⟩,
    ⟨189, false, ((mkRat (79896991647) 250000000000))⟩,
    ⟨234, false, ((mkRat (64919838931) 100000000000))⟩,
    ⟨238, false, ((mkRat (28150060679) 50000000000))⟩,
    ⟨278, false, ((mkRat (26035170929) 50000000000))⟩,
    ⟨348, false, ((mkRat (9186707431) 15625000000))⟩,
    ⟨378, false, ((mkRat (180211897453) 1000000000000))⟩,
    ⟨478, false, ((mkRat (6287269681) 15625000000))⟩,
    ⟨89, false, ((mkRat (380199) 1000000))⟩,
    ⟨367, false, ((mkRat (234091) 1000000))⟩,
    ⟨139, false, ((mkRat (627371) 1000000))⟩,
    ⟨239, false, ((mkRat (188501) 500000))⟩,
    ⟨38, true, ((mkRat (755009) 1000000))⟩,
    ⟨16, true, ((mkRat (36529) 200000))⟩,
    ⟨36, true, ((mkRat (233769) 1000000))⟩,
    ⟨168, true, ((mkRat (221683) 1000000))⟩,
    ⟨347, true, ((mkRat (158939) 1000000))⟩,
    ⟨79, true, ((mkRat (21631) 62500))⟩,
    ⟨89, true, ((mkRat (192821) 1000000))⟩,
    ⟨489, true, ((mkRat (11207) 100000))⟩,
    ⟨238, true, ((mkRat (166563) 500000))⟩,
    ⟨189, true, ((mkRat (189099) 1000000))⟩,
    ⟨348, true, ((mkRat (33873) 100000))⟩,
    ⟨369, true, ((mkRat (27081) 200000))⟩,
    ⟨26, true, ((mkRat (5251) 40000))⟩,
    ⟨46, true, ((mkRat (35837) 125000))⟩,
    ⟨68, true, ((mkRat (86113) 500000))⟩,
    ⟨146, true, ((mkRat (111241) 1000000))⟩,
    ⟨68, true, ((mkRat (97589) 500000))⟩,
    ⟨149, true, ((mkRat (56373) 500000))⟩,
    ⟨247, true, ((mkRat (12141) 31250))⟩,
    ⟨239, true, ((mkRat (636) 3125))⟩,
    ⟨349, true, ((mkRat (178001) 1000000))⟩,
    ⟨169, true, ((mkRat (147523) 1000000))⟩,
    ⟨179, true, ((mkRat (21077) 125000))⟩,
    ⟨36, true, ((mkRat (29293) 125000))⟩,
    ⟨89, true, ((mkRat (53131) 250000))⟩,
    ⟨367, true, ((mkRat (67657) 500000))⟩,
    ⟨48, true, ((mkRat (89261) 250000))⟩,
    ⟨39, true, ((mkRat (462749) 1000000))⟩,
    ⟨38, true, ((mkRat (768273) 1000000))⟩,
    ⟨39, false, ((mkRat (157059) 250000))⟩,
    ⟨79, false, ((mkRat (468923) 1000000))⟩,
    ⟨134, true, ((mkRat (297241) 1000000))⟩,
    ⟨137, true, ((mkRat (160657) 500000))⟩,
    ⟨238, true, ((mkRat (4869) 12500))⟩,
    ⟨348, true, ((mkRat (383071) 1000000))⟩,
    ⟨368, true, ((mkRat (64281) 200000))⟩,
    ⟨478, true, ((mkRat (29807) 100000))⟩,
    ⟨679, true, ((mkRat (116841) 1000000))⟩,
    ⟨139, false, ((mkRat (504427) 1000000))⟩,
    ⟨149, true, ((mkRat (27897) 200000))⟩,
    ⟨146, true, ((mkRat (70287) 500000))⟩,
    ⟨168, true, ((mkRat (55197) 200000))⟩,
    ⟨239, true, ((mkRat (225513) 1000000))⟩,
    ⟨489, true, ((mkRat (1948) 15625))⟩,
    ⟨468, true, ((mkRat (216961) 1000000))⟩,
    ⟨368, false, ((mkRat (216327) 500000))⟩,
    ⟨678, false, ((mkRat (74531) 200000))⟩,
    ⟨168, false, ((mkRat (199483) 500000))⟩,
    ⟨367, true, ((mkRat (137601) 1000000))⟩,
    ⟨39, false, ((mkRat (60991) 100000))⟩,
    ⟨49, true, ((mkRat (465637) 1000000))⟩,
    ⟨19, true, ((mkRat (127717) 500000))⟩,
    ⟨149, true, ((mkRat (18391) 125000))⟩,
    ⟨169, false, ((mkRat (207459) 1000000))⟩,
    ⟨179, false, ((mkRat (251379) 1000000))⟩,
    ⟨189, true, ((mkRat (417) 2000))⟩,
    ⟨369, false, ((mkRat (123327) 500000))⟩,
    ⟨489, true, ((mkRat (64489) 500000))⟩,
    ⟨39, true, ((mkRat (122709) 250000))⟩,
    ⟨139, true, ((mkRat (24791) 62500))⟩,
    ⟨369, true, ((mkRat (32017) 200000))⟩,
    ⟨89, true, ((mkRat (221903) 1000000))⟩,
    ⟨38, true, ((mkRat (805739) 1000000))⟩,
    ⟨36, false, ((mkRat (14273) 40000))⟩,
    ⟨134, true, ((mkRat (163287) 500000))⟩,
    ⟨137, true, ((mkRat (323601) 1000000))⟩,
    ⟨138, true, ((mkRat (174539) 250000))⟩,
    ⟨139, true, ((mkRat (12519) 31250))⟩,
    ⟨178, true, ((mkRat (117529) 250000))⟩,
    ⟨368, true, ((mkRat (69217) 200000))⟩,
    ⟨478, true, ((mkRat (157489) 500000))⟩,
    ⟨678, true, ((mkRat (302841) 1000000))⟩,
    ⟨147, true, ((mkRat (45151) 200000))⟩,
    ⟨134, true, ((mkRat (360171) 1000000))⟩,
    ⟨36, true, ((mkRat (137511) 500000))⟩,
    ⟨346, true, ((mkRat (25639) 200000))⟩,
    ⟨68, true, ((mkRat (117093) 500000))⟩,
    ⟨367, true, ((mkRat (75633) 500000))⟩,
    ⟨347, true, ((mkRat (102923) 500000))⟩,
    ⟨89, true, ((mkRat (115819) 500000))⟩,
    ⟨349, true, ((mkRat (2533) 12500))⟩,
    ⟨146, true, ((mkRat (179609) 1000000))⟩,
    ⟨467, true, ((mkRat (6863) 31250))⟩,
    ⟨68, true, ((mkRat (15667) 62500))⟩,
    ⟨347, true, ((mkRat (42609) 200000))⟩,
    ⟨369, true, ((mkRat (35997) 200000))⟩,
    ⟨169, true, ((mkRat (19957) 125000))⟩,
    ⟨189, true, ((mkRat (44001) 200000))⟩,
    ⟨368, false, ((mkRat (204033) 500000))⟩,
    ⟨39, true, ((mkRat (548007) 1000000))⟩,
    ⟨38, true, ((mkRat (174529) 200000))⟩,
    ⟨39, false, ((mkRat (304561) 500000))⟩,
    ⟨139, true, ((mkRat (432641) 1000000))⟩,
    ⟨138, true, ((mkRat (372823) 500000))⟩,
    ⟨368, true, ((mkRat (73197) 200000))⟩,
    ⟨68, false, ((mkRat (292753) 1000000))⟩,
    ⟨168, true, ((mkRat (4809) 15625))⟩,
    ⟨36, true, ((mkRat (293189) 1000000))⟩,
    ⟨69, false, ((mkRat (18499) 200000))⟩]
theorem ppmp_node_rmppmpmmEndRecords_eq : ppmp_node_rmppmpmmEndRecords = ppmp_node_rmppmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmpmmEndArea0_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea1_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea2_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea3_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea4_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea5_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea6_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea7_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea8_checked :
    ppmp_node_rmppmpmmEnd.area.checkSlice .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 ppmp_node_rmppmpmmEndRecords (96,7) = true := by
  decide +kernel

theorem ppmp_node_rmppmpmmEndArea_checked :
    ppmp_node_rmppmpmmEnd.area.check .ppmp ppmp_node_rmppmpmmEndInput ppmp_node_rmppmpmmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 7)] ppmp_node_rmppmpmmEndRecords_eq (by decide +kernel) ppmp_node_rmppmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmpmmEndArea0_checked, ppmp_node_rmppmpmmEndArea1_checked, ppmp_node_rmppmpmmEndArea2_checked, ppmp_node_rmppmpmmEndArea3_checked, ppmp_node_rmppmpmmEndArea4_checked, ppmp_node_rmppmpmmEndArea5_checked, ppmp_node_rmppmpmmEndArea6_checked, ppmp_node_rmppmpmmEndArea7_checked, ppmp_node_rmppmpmmEndArea8_checked]

theorem ppmp_node_rmppmpmmEnd_checked : ppmp_node_rmppmpmmEnd.check .ppmp ppmp_node_rmppmpmmEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmpmmEndSigns_checked ppmp_node_rmppmpmmEndArea_checked
  rw [← ppmp_node_rmppmpmmEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmpmm : Branch :=
  .area ppmp_node_rmppmpmmEnd

theorem ppmp_node_rmppmpmm_checked : ppmp_node_rmppmpmm.check .ppmp [((mkRat (429841) 1000000), (mkRat (33843) 40000)), ((mkRat (104853) 250000), (mkRat (800881) 1000000)), ((mkRat (29001) 250000), (mkRat (110821) 500000)), ((mkRat (109857) 1000000), (mkRat (21623) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (30431) 100000), (mkRat (194277) 250000)), ((mkRat (139443) 500000), (mkRat (131749) 200000)), ((mkRat (919383) 1000000), 1), ((mkRat (98751) 250000), (mkRat (107219) 200000)), ((mkRat (571017) 1000000), (mkRat (774961) 1000000)), ((mkRat (919383) 1000000), 1), ((mkRat (452173) 1000000), (mkRat (75999) 100000)), ((mkRat (629007) 1000000), (mkRat (860173) 1000000))] (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmppmpmmEnd.check .ppmp ppmp_node_rmppmpmmEndInput (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmppmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
