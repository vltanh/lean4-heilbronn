module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpppm of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rmmmmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-21637402417) 200000000000)),
    .box (0, 3, 8) true ((mkRat (-16159692657) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-2636931043) 6250000000)),
    .box (0, 4, 6) false ((mkRat (7712386031) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-2836556043) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-16797792657) 100000000000)),
    .box (1, 2, 8) true ((mkRat (-27374462469) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-31316663769) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (1273512347) 15625000000)),
    .box (1, 7, 8) false ((mkRat (-1601950839) 500000000000)),
    .box (2, 4, 8) false ((mkRat (3372635439) 62500000000)),
    .box (2, 6, 7) false ((mkRat (30474751349) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (5828427031) 500000000000)),
    .support ⟨(0, 6, 8), [], 7, ((6, 7, 8), false)⟩ 3 7 true,
    .support ⟨(1, 4, 8), [], 3, ((1, 3, 8), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), true)⟩ 0 2 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .plucker ⟨8, 0, 4, 6, 9⟩ ((6, 8, 9), true),
    .capacity ⟨(1, 7, 8), [6], 9, ((1, 7, 9), true)⟩ false ((mkRat (312848683877) 500000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40742689) 244140625))),
    (.floor (0, 1, 3) false, ((mkRat (6383) 15625))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5577356889) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (1949425647) 7812500000))),
    (.cost (0, 1, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (6383) 15625))),
    (.floor (0, 3, 4) true, ((mkRat (37926928039) 40000000000))),
    (.floor (0, 3, 7) true, ((mkRat (40383) 62500))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (41742411021) 200000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247427583039) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (53672735029) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (455682600023) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (429705518171) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (66139493147) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (449281) 500000))),
    (.cap (1, 3, 9) true .box, ((mkRat (10933167989) 15625000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (272145920151) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (540020955683) 1000000000000))),
    (.cap (1, 8, 9) true .box, ((mkRat (116753699937) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (201853416961) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (35264514971) 62500000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (284982981829) 500000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [38, 31, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (269683) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 8), [41, 27, 20], ⟨areaIndex (1, 3, 8), false, ((mkRat (263281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 5, 19, 4, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (105249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 15, 28, 14, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (1283) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [24, 28, 25, 27, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [53, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (36179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [31, 3, 21, 11, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (179569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [27, 22, 28, 20, 50], ⟨areaIndex (7, 8, 9), true, ((mkRat (12319) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [31, 5, 21, 12, 49], ⟨areaIndex (1, 4, 9), true, ((mkRat (24053) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [26, 2, 18, 8, 52, 10, 39], ⟨areaIndex (1, 3, 6), true, ((mkRat (130023) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [33, 1, 55, 58, 13, 14, 42], ⟨areaIndex (0, 6, 7), true, ((mkRat (89951) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 16, 53, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (74789) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 8), [17, 53, 20, 23, 18, 24, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (31011) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 33, 24, 13, 9, 30, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (233509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 51, 59], ⟨areaIndex (0, 1, 7), true, ((mkRat (378151) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 51, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (291249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 8, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [24, 8, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (91351) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [62, 60, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (476087) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 57, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (70553) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (68211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (35569) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, true⟩, [38, 29, 59, 10, 35, 36], ⟨areaIndex (0, 3, 6), false, ((mkRat (169683) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 16, 60, 22, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (119153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [41, 27, 69, 52, 41], ⟨areaIndex (1, 3, 8), false, ((mkRat (464507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 69, 52, 21, 70], ⟨areaIndex (7, 8, 9), true, ((mkRat (29407) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [42, 62, 19, 60, 1, 64], ⟨areaIndex (0, 1, 6), true, ((mkRat (58277) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 3, 9, true⟩, [45, 72, 19, 18, 42, 28], ⟨areaIndex (3, 6, 9), false, ((mkRat (201261) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 74, 28, 27, 1, 63, 64], ⟨areaIndex (0, 1, 8), true, ((mkRat (330019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [47, 74, 28, 27, 14, 67], ⟨areaIndex (1, 3, 8), true, ((mkRat (9643) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 7, false⟩, [47, 74, 28, 27, 41, 21], ⟨areaIndex (1, 7, 8), false, ((mkRat (587021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [47, 74, 28, 27, 24, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (138241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 4, 6, false⟩, [47, 74, 28, 27, 23, 29, 30], ⟨areaIndex (4, 6, 8), true, ((mkRat (123657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 75, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (151277) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [81, 16, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (309657) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [18, 19, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (305153) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 74], ⟨areaIndex (3, 7, 9), true, ((mkRat (75907) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 65, 7, 66, 35], ⟨areaIndex (0, 2, 7), true, ((mkRat (370319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 82, 19, 77, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (7873) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 6, 7, 8⟩), [68, 18, 83, 17, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (11721) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [80, 66, 27, 8, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (117169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [54, 89, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (35543) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [90, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (3719) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [27, 84, 28, 69, 73], ⟨areaIndex (7, 8, 9), true, ((mkRat (64689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [91, 21, 31, 67, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (10299) 100000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 88, 90, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (18967) 125000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 69, 62, 18, 85, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (166531) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 7), [1, 33, 14, 13, 66, 19, 76], ⟨areaIndex (0, 1, 7), true, ((mkRat (52947) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 33, 24, 13, 66, 30, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (4843) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 87, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (9749) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 94, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (243443) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [81, 88, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (12417) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 93, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (28899) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 95], ⟨areaIndex (1, 7, 8), true, ((mkRat (352531) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 92], ⟨areaIndex (3, 7, 9), true, ((mkRat (157689) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 92], ⟨areaIndex (4, 7, 8), true, ((mkRat (157689) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 88, 94, 84, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (122831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [41, 27, 102, 78, 41], ⟨areaIndex (1, 3, 8), false, ((mkRat (453031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 102, 78, 21, 103], ⟨areaIndex (7, 8, 9), true, ((mkRat (33339) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 88, 1, 8, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (198577) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 6, 1, 4, true⟩, [79, 95, 18, 17, 101, 100], ⟨areaIndex (1, 4, 6), true, ((mkRat (94963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 105, 19, 18, 77, 98], ⟨areaIndex (0, 1, 6), true, ((mkRat (127843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 104, 27, 90, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (29737) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 107, 28, 27, 1, 96, 98], ⟨areaIndex (0, 1, 8), true, ((mkRat (353181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [47, 107, 28, 27, 14, 99], ⟨areaIndex (1, 3, 8), true, ((mkRat (2433) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 110, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (313843) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [81, 109, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (15581) 50000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [18, 19, 105], ⟨areaIndex (1, 8, 9), true, ((mkRat (308831) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 107], ⟨areaIndex (3, 7, 9), true, ((mkRat (79839) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 114, 19, 112, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (132829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 6, 7, 8⟩), [101, 18, 115, 17, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (5947) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [91, 111, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (35973) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [120, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (74659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [27, 116, 28, 102, 106], ⟨areaIndex (7, 8, 9), true, ((mkRat (135767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [121, 21, 31, 99, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (52431) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [14, 13, 117, 118, 21, 108, 42], ⟨areaIndex (0, 6, 7), true, ((mkRat (12853) 62500))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 119, 120, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (76121) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 102, 97, 18, 117, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (35361) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 118, 124], ⟨areaIndex (0, 1, 7), true, ((mkRat (431477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 118, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (318829) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 125, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (15231) 31250))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [81, 119, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (311809) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 123, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (145431) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 126], ⟨areaIndex (1, 7, 8), true, ((mkRat (72561) 200000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 122], ⟨areaIndex (3, 7, 9), true, ((mkRat (321767) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 122], ⟨areaIndex (4, 7, 8), true, ((mkRat (321767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 119, 125, 116, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (30837) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 1, 3, true⟩, [41, 27, 132, 113, 41], ⟨areaIndex (1, 3, 8), false, ((mkRat (442757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 132, 113, 21, 133], ⟨areaIndex (7, 8, 9), true, ((mkRat (69771) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 119, 1, 8, 111], ⟨areaIndex (0, 3, 6), true, ((mkRat (79857) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 6, 1, 4, true⟩, [79, 126, 18, 17, 131, 130], ⟨areaIndex (1, 4, 6), true, ((mkRat (95479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 135, 19, 18, 112, 128], ⟨areaIndex (0, 1, 6), true, ((mkRat (66911) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 134, 27, 120, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (59863) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [46, 31, 133, 121, 35, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (580807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 137, 28, 27, 1, 127, 128], ⟨areaIndex (0, 1, 8), true, ((mkRat (44947) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [47, 137, 28, 27, 14, 129], ⟨areaIndex (1, 3, 8), true, ((mkRat (194723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 140, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (159911) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [81, 139, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (39017) 125000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [18, 19, 135], ⟨areaIndex (1, 8, 9), true, ((mkRat (77337) 250000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 137], ⟨areaIndex (3, 7, 9), true, ((mkRat (162771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 145, 19, 143, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (135293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 6, 7, 8⟩), [131, 18, 146, 17, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (95531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [121, 141, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (144317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [151, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (9341) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 7, 9⟩), [27, 147, 28, 132, 136], ⟨areaIndex (7, 8, 9), true, ((mkRat (2206) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [152, 21, 31, 129, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (13121) 125000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [14, 13, 148, 149, 21, 138, 42], ⟨areaIndex (0, 6, 7), true, ((mkRat (52063) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 150, 151, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (152373) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 132, 97, 18, 148, 42], ⟨areaIndex (6, 7, 8), true, ((mkRat (90591) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 149, 155], ⟨areaIndex (0, 1, 7), true, ((mkRat (87309) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 149, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (321293) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 156, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (487523) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [81, 150, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (78047) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 154, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (36371) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 157], ⟨areaIndex (1, 7, 8), true, ((mkRat (183591) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 153], ⟨areaIndex (3, 7, 9), true, ((mkRat (20449) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 153], ⟨areaIndex (4, 7, 8), true, ((mkRat (20449) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [142, 30, 13, 10, 66, 24, 164], ⟨areaIndex (3, 6, 7), true, ((mkRat (112637) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 150, 156, 147, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (123421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 163, 144, 21, 164], ⟨areaIndex (7, 8, 9), true, ((mkRat (143323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 150, 1, 8, 141], ⟨areaIndex (0, 3, 6), true, ((mkRat (400217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 6, 1, 4, true⟩, [79, 157, 18, 17, 162, 161], ⟨areaIndex (1, 4, 6), true, ((mkRat (23889) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 167, 19, 18, 143, 159], ⟨areaIndex (0, 1, 6), true, ((mkRat (67793) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 165, 27, 151, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (239837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [46, 31, 164, 152, 35, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (287077) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 164, 152, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (349479) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 168, 28, 27, 1, 158, 159], ⟨areaIndex (0, 1, 8), true, ((mkRat (90611) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 171, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (160793) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [166, 156, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (695921) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [81, 170, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (312213) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [18, 19, 167], ⟨areaIndex (1, 8, 9), true, ((mkRat (309421) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 168], ⟨areaIndex (3, 7, 9), true, ((mkRat (329323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 176, 19, 175, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (27243) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 6, 7, 8⟩), [162, 18, 178, 17, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (2389) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [152, 172, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (72211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 160, 28, 177, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (97531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [183, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (14949) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 180, 163, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (144197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [185, 21, 31, 160, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (26249) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [177, 13, 180, 181, 21, 169, 174], ⟨areaIndex (0, 6, 7), true, ((mkRat (105013) 500000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 182, 183, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (30479) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 163, 97, 18, 180, 174], ⟨areaIndex (6, 7, 8), true, ((mkRat (917) 5000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 181, 188], ⟨areaIndex (0, 1, 7), true, ((mkRat (439241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 181, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (64443) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 189, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (97509) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [81, 182, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (312217) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 187, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (72749) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 190], ⟨areaIndex (1, 7, 8), true, ((mkRat (1847) 5000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 186], ⟨areaIndex (3, 7, 9), true, ((mkRat (330197) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 186], ⟨areaIndex (4, 7, 8), true, ((mkRat (330197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [173, 30, 13, 10, 66, 24, 197], ⟨areaIndex (3, 6, 7), true, ((mkRat (227007) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 182, 189, 179, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (123431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 196, 184, 21, 197], ⟨areaIndex (7, 8, 9), true, ((mkRat (145369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 182, 1, 8, 172], ⟨areaIndex (0, 3, 6), true, ((mkRat (400447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 6, 1, 4, true⟩, [79, 190, 18, 17, 195, 194], ⟨areaIndex (1, 4, 6), true, ((mkRat (19113) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 200, 19, 18, 175, 192], ⟨areaIndex (0, 1, 6), true, ((mkRat (136341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 198, 27, 183, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (59983) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, false⟩, [46, 31, 197, 185, 35, 38], ⟨areaIndex (0, 4, 9), false, ((mkRat (570457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 197, 185, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (698073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 201, 28, 27, 1, 191, 192], ⟨areaIndex (0, 1, 8), true, ((mkRat (363737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 204, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (322341) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [199, 189, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (699409) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [81, 203, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (156111) 500000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [18, 19, 200], ⟨areaIndex (1, 8, 9), true, ((mkRat (309431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 201], ⟨areaIndex (3, 7, 9), true, ((mkRat (331369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 209, 19, 208, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (136623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 4, 6, 7, 8⟩), [195, 18, 211, 17, 79], ⟨areaIndex (1, 4, 6), true, ((mkRat (47783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [185, 205, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (2257) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 193, 28, 210, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (4891) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 195, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (373567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [216, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (149499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 213, 196, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (145851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [219, 21, 31, 193, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (105001) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [210, 13, 213, 214, 21, 202, 207], ⟨areaIndex (0, 6, 7), true, ((mkRat (10569) 50000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 215, 216, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (381) 2500))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 196, 97, 18, 213, 207], ⟨areaIndex (6, 7, 8), true, ((mkRat (92337) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [218, 35, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (103107) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [195, 38, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (414541) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 214, 222], ⟨areaIndex (0, 1, 7), true, ((mkRat (441003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 214, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (322623) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 223, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (9751) 20000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [81, 215, 18], ⟨areaIndex (1, 4, 8), true, ((mkRat (312223) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 221, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (291001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 224], ⟨areaIndex (1, 7, 8), true, ((mkRat (185337) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 220], ⟨areaIndex (3, 7, 9), true, ((mkRat (331851) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 220], ⟨areaIndex (4, 7, 8), true, ((mkRat (331851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [206, 30, 13, 10, 66, 24, 233], ⟨areaIndex (3, 6, 7), true, ((mkRat (455931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 8, 9, false⟩, [40, 23, 215, 223, 212, 28, 32], ⟨areaIndex (6, 8, 9), true, ((mkRat (15429) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 232, 217, 21, 233], ⟨areaIndex (7, 8, 9), true, ((mkRat (3663) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 215, 1, 8, 205], ⟨areaIndex (0, 3, 6), true, ((mkRat (50063) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 236, 19, 18, 208, 228], ⟨areaIndex (0, 1, 6), true, ((mkRat (136679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 234, 27, 216, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (59989) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, false⟩, [46, 31, 233, 219, 225, 34, 226], ⟨areaIndex (0, 1, 9), false, ((mkRat (573621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 233, 219, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (697587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 237, 28, 27, 1, 227, 228], ⟨areaIndex (0, 1, 8), true, ((mkRat (182219) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 239, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (322679) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [235, 223, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (701331) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 237], ⟨areaIndex (3, 7, 9), true, ((mkRat (8313) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 244, 19, 243, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (13683) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [219, 240, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (28891) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 229, 28, 245, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (97979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 231, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (93393) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [248, 12, 32, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (149501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 246, 232, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (36699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [251, 21, 31, 229, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (52501) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [245, 13, 246, 247, 21, 238, 242], ⟨areaIndex (0, 6, 7), true, ((mkRat (53029) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 215, 248, 17, 48], ⟨areaIndex (1, 3, 6), true, ((mkRat (76201) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 232, 97, 18, 246, 242], ⟨areaIndex (6, 7, 8), true, ((mkRat (185399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [250, 35, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (824851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [231, 38, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (829077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 247, 254], ⟨areaIndex (0, 1, 7), true, ((mkRat (220973) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 247, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (32283) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [235, 255, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (701333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 255, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (7618) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 253, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (145501) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 256], ⟨areaIndex (1, 7, 8), true, ((mkRat (371399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [46, 248, 27], ⟨areaIndex (4, 7, 8), false, ((mkRat (569959) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 252], ⟨areaIndex (3, 7, 9), true, ((mkRat (83199) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 252], ⟨areaIndex (4, 7, 8), true, ((mkRat (83199) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [241, 19, 13, 247, 66, 261, 266], ⟨areaIndex (3, 6, 7), true, ((mkRat (18283) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [241, 19, 13, 247, 240, 249, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (66759) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 264, 249, 21, 266], ⟨areaIndex (7, 8, 9), true, ((mkRat (73589) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 215, 1, 8, 240], ⟨areaIndex (0, 3, 6), true, ((mkRat (200259) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 6, 1, 4, true⟩, [79, 256, 18, 17, 263, 230], ⟨areaIndex (1, 4, 6), true, ((mkRat (95567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 236, 19, 18, 243, 260], ⟨areaIndex (0, 1, 6), true, ((mkRat (6843) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, false⟩, [46, 267, 27, 248, 6, 7, 86], ⟨areaIndex (0, 2, 8), true, ((mkRat (44739) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 267, 27, 248, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (119981) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, false⟩, [46, 31, 266, 251, 257, 34, 258], ⟨areaIndex (0, 1, 9), false, ((mkRat (143223) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 266, 251, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (697309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 270, 28, 27, 1, 259, 260], ⟨areaIndex (0, 1, 8), true, ((mkRat (364813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 273, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (16143) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [268, 255, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (702477) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 270], ⟨areaIndex (3, 7, 9), true, ((mkRat (166589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 279, 19, 278, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (136941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [251, 275, 28, 8, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (144457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 262, 28, 280, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (196147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 263, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (373573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 281, 264, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (18417) 125000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [280, 13, 281, 282, 21, 271, 277], ⟨areaIndex (0, 6, 7), true, ((mkRat (212537) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [24, 18, 27, 272, 283, 17, 265], ⟨areaIndex (1, 3, 6), true, ((mkRat (38101) 250000))⟩⟩,
    ⟨.relation (.six 1 7 3 6 8 9), [269, 21, 28, 17, 97, 264, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (123531) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 264, 97, 18, 281, 277], ⟨areaIndex (6, 7, 8), true, ((mkRat (46453) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [285, 35, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (16497) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [263, 38, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (207269) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 282, 287], ⟨areaIndex (0, 1, 7), true, ((mkRat (221239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 282, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (322941) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [268, 288, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (702479) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [41, 288, 17], ⟨areaIndex (3, 6, 7), false, ((mkRat (326579) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [97, 288, 19], ⟨areaIndex (1, 3, 9), true, ((mkRat (243777) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 290], ⟨areaIndex (1, 7, 8), true, ((mkRat (92953) 250000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 286], ⟨areaIndex (3, 7, 9), true, ((mkRat (41667) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 286], ⟨areaIndex (4, 7, 8), true, ((mkRat (41667) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [276, 19, 13, 282, 66, 295, 299], ⟨areaIndex (3, 6, 7), true, ((mkRat (457783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [276, 19, 13, 282, 275, 284, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (133601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 298, 284, 21, 299], ⟨areaIndex (7, 8, 9), true, ((mkRat (29511) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [44, 81, 18, 272, 0, 7, 274], ⟨areaIndex (0, 2, 6), true, ((mkRat (210631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 272, 1, 8, 275], ⟨areaIndex (0, 3, 6), true, ((mkRat (200261) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 289, 19, 18, 278, 294], ⟨areaIndex (0, 1, 6), true, ((mkRat (136957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 3, false⟩, [46, 300, 27, 283, 8, 66], ⟨areaIndex (0, 3, 8), true, ((mkRat (59991) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, false⟩, [46, 31, 299, 251, 291, 34, 292], ⟨areaIndex (0, 1, 9), false, ((mkRat (143119) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 299, 251, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (697151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 303, 28, 27, 1, 293, 294], ⟨areaIndex (0, 1, 8), true, ((mkRat (365021) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 306, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (322957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [301, 288, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (703187) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 303], ⟨areaIndex (3, 7, 9), true, ((mkRat (66711) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 311, 19, 310, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (137001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 297, 28, 312, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (24533) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 313, 298, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (29529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [251, 21, 31, 297, 47], ⟨areaIndex (1, 4, 9), true, ((mkRat (105003) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [312, 13, 313, 314, 21, 305, 309], ⟨areaIndex (0, 6, 7), true, ((mkRat (212783) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 3 6 8 9), [302, 21, 28, 17, 97, 298, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (123651) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 298, 97, 18, 313, 309], ⟨areaIndex (6, 7, 8), true, ((mkRat (2907) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 314, 318], ⟨areaIndex (0, 1, 7), true, ((mkRat (13837) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 314, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (323001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [31, 317, 21], ⟨areaIndex (1, 4, 7), true, ((mkRat (291003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 320], ⟨areaIndex (1, 7, 8), true, ((mkRat (23253) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 316], ⟨areaIndex (3, 7, 9), true, ((mkRat (66729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [308, 19, 13, 314, 66, 312, 325], ⟨areaIndex (3, 6, 7), true, ((mkRat (458197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 8, false⟩, [308, 19, 13, 314, 307, 315, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (2673) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 7, 9, false⟩, [41, 27, 324, 315, 21, 325], ⟨areaIndex (7, 8, 9), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [44, 81, 18, 272, 1, 8, 307], ⟨areaIndex (0, 3, 6), true, ((mkRat (400523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 319, 19, 18, 310, 322], ⟨areaIndex (0, 1, 6), true, ((mkRat (13701) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, false⟩, [46, 31, 325, 251, 291, 34, 292], ⟨areaIndex (0, 1, 9), false, ((mkRat (572239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 3, true⟩, [46, 31, 325, 251, 40, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (34853) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 0, 1, true⟩, [47, 328, 28, 27, 1, 321, 322], ⟨areaIndex (0, 1, 8), true, ((mkRat (365139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [17, 330, 318], ⟨areaIndex (0, 1, 7), true, ((mkRat (442793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [19, 330, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (32301) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [326, 288, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (703601) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [27, 28, 328], ⟨areaIndex (3, 7, 9), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [18, 335, 19, 333, 45], ⟨areaIndex (0, 1, 6), true, ((mkRat (34259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [27, 297, 28, 336, 47], ⟨areaIndex (1, 3, 8), true, ((mkRat (196333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [24, 2, 323, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (186787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 9⟩), [337, 334, 21, 66, 41], ⟨areaIndex (0, 7, 9), true, ((mkRat (15007) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 8, 9⟩), [27, 21, 337, 324, 41], ⟨areaIndex (7, 8, 9), true, ((mkRat (73911) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 9), [336, 13, 337, 338, 21, 329, 332], ⟨areaIndex (0, 6, 7), true, ((mkRat (8517) 40000))⟩⟩,
    ⟨.relation (.six 1 7 3 6 8 9), [327, 21, 28, 17, 97, 324, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (123719) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 6 7 8), [17, 28, 324, 97, 18, 337, 332], ⟨areaIndex (6, 7, 8), true, ((mkRat (186183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [340, 35, 34], ⟨areaIndex (0, 1, 3), false, ((mkRat (824849) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [323, 38, 34], ⟨areaIndex (0, 1, 7), false, ((mkRat (33163) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 338, 343], ⟨areaIndex (0, 1, 7), true, ((mkRat (442961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [19, 338, 13], ⟨areaIndex (0, 1, 9), true, ((mkRat (80759) 250000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 8)), [17, 18, 345], ⟨areaIndex (1, 7, 8), true, ((mkRat (372183) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [18, 19, 344], ⟨areaIndex (1, 8, 9), true, ((mkRat (309719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [27, 28, 342], ⟨areaIndex (3, 7, 9), true, ((mkRat (166911) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 32, 342], ⟨areaIndex (4, 7, 8), true, ((mkRat (166911) 500000))⟩⟩,
    ⟨.relation (.contact 0), [346], ⟨areaIndex (0, 2, 4), false, ((mkRat (824849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [331, 19, 13, 338, 66, 336, 352], ⟨areaIndex (3, 6, 7), true, ((mkRat (114609) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 7, true⟩, [41, 355, 17, 288, 347, 66], ⟨areaIndex (0, 6, 7), false, ((mkRat (527011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 3, 4, false⟩, [41, 27, 350, 339, 340, 46], ⟨areaIndex (3, 4, 8), false, ((mkRat (175377) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 9), 6, 0, 1, true⟩, [45, 344, 19, 18, 333, 349], ⟨areaIndex (0, 1, 6), true, ((mkRat (137041) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 354 (0, 2, 4) true, [((mkRat (824849) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 346 (0, 1, 3) false, [((mkRat (824849) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 348 (0, 1, 7) false, [((mkRat (-442961) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 340 (1, 3, 4) true, [((mkRat (313213) 500000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 323 (1, 4, 7) false, [((mkRat (-291003) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 304 (0, 2, 6) true, [((mkRat (-210631) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 355 (3, 6, 7) false, [((mkRat (-114609) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (4, 6, 7) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 358 (0, 1, 6) false, [((mkRat (-137041) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 353 (4, 7, 8) false, [((mkRat (-166911) 500000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 283 (3, 4, 8) false, [((mkRat (-1144457) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 352 (3, 7, 9) true, [((mkRat (-166911) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 251 (3, 4, 9) false, [((mkRat (-1149501) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 349 (0, 1, 9) false, [((mkRat (-80759) 250000), []), (1, [0, 12])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 343 (0, 6, 7) false, [((mkRat (-8517) 40000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 341 (0, 7, 9) true, [((mkRat (-15007) 62500), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 288 (1, 3, 6) true, [((mkRat (-38101) 250000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 18 (1, 6, 8) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 297 (1, 3, 9) true, [((mkRat (-243777) 500000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 350 (1, 7, 8) false, [((mkRat (-372183) 1000000), []), (1, [0, 8]), (-1, [0, 10]), (-1, [8, 11]), (1, [9, 10])]⟩,
    ⟨.endpoint 97 (3, 6, 9) false, [((mkRat (-4843) 20000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    ⟨.endpoint 351 (1, 8, 9) true, [((mkRat (-309719) 1000000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 21 (1, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.pentagon ⟨⟨(3, 8, 9, 4, 0), true, ((mkRat (3049) 10000), (mkRat (3049) 10000), (mkRat (2641) 5000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 12, (mkRat (279) 1000)⟩, ⟨.record 307, (mkRat (59991) 250000)⟩, ⟨.record 357, (mkRat (175377) 500000)⟩, ⟨.record 8, (mkRat (37926928039) 40000000000)⟩, ⟨.record 39, (mkRat (429705518171) 500000000000)⟩⟩, false, ⟨.record 35, (mkRat (247427583039) 250000000000)⟩⟩, [((mkRat (-1383806164633) 1000000000000), []), ((mkRat (1383806164633) 1000000000000), [2, 3]), ((mkRat (-247427583039) 250000000000), [2, 10]), ((mkRat (-1383806164633) 1000000000000), [3, 11]), ((mkRat (1383806164633) 1000000000000), [10]), ((mkRat (247427583039) 250000000000), [11])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 9, 6, 0), true, ((mkRat (5777) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 352, (mkRat (166911) 500000)⟩, ⟨.record 33, (mkRat (93) 1000)⟩, ⟨.record 13, (mkRat (93) 1000)⟩, ⟨.record 66, (mkRat (91351) 125000)⟩, ⟨.record 296, (mkRat (326579) 500000)⟩, ⟨.record 329, (mkRat (400523) 1000000)⟩, ⟨.record 356, (mkRat (527011) 1000000)⟩⟩, false, ⟨.record 71, (mkRat (169683) 250000)⟩⟩, [((mkRat (238049) 160000), [2, 6]), ((mkRat (-169683) 250000), [2, 8]), ((mkRat (-238049) 160000), [6, 9]), ((mkRat (-238049) 160000), [7]), ((mkRat (238049) 160000), [7, 8]), ((mkRat (169683) 250000), [9])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 272 (1, 4, 6) false, [((mkRat (-95567) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 13 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 19 (1, 6, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.relation (.quad (1, 6, 7, 4) [9] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 9]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 1, false, ((mkRat (824849) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (824849) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (442961) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (112747) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (217811) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (221273) 250000))⟩,
    ⟨4, 9, true, ((mkRat (883627) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (781171) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (686807) 1000000))⟩,
    ⟨7, 7, true, ((mkRat (255357) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (122453) 250000))⟩,
    ⟨9, 7, false, ((mkRat (685547) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (199533) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (311879) 500000))⟩,
    ⟨12, 10, true, ((mkRat (322509) 500000))⟩,
    ⟨12, 11, true, ((mkRat (46133) 125000))⟩,
    ⟨13, 12, false, ((mkRat (314247) 500000))⟩,
    ⟨14, 13, false, ((mkRat (895183) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (191311) 500000))⟩,
    ⟨15, 13, true, ((mkRat (646177) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (8031) 15625))⟩,
    ⟨16, 12, true, ((mkRat (58793) 125000))⟩,
    ⟨17, 10, true, ((mkRat (331433) 500000))⟩,
    ⟨17, 11, true, ((mkRat (47933) 125000))⟩,
    ⟨18, 7, true, ((mkRat (389237) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (16393) 25000))⟩,
    ⟨20, 7, true, ((mkRat (232159) 500000))⟩,
    ⟨21, 7, true, ((mkRat (546409) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (148451) 200000))⟩,
    ⟨23, 11, false, ((mkRat (148851) 250000))⟩,
    ⟨24, 6, false, ((mkRat (486663) 1000000))⟩,
    ⟨25, 11, false, ((mkRat (1819) 3125))⟩,
    ⟨25, 13, true, ((mkRat (191989) 250000))⟩,
    ⟨26, 13, true, ((mkRat (780843) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (686807) 1000000))⟩,
    ⟨28, 10, true, ((mkRat (34389) 50000))⟩,
    ⟨29, 6, false, ((mkRat (456197) 1000000))⟩,
    ⟨30, 1, true, ((mkRat (17079) 40000))⟩,
    ⟨30, 2, true, ((mkRat (135409) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (135409) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (197309) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (197309) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (9381) 10000))⟩,
    ⟨4, 9, true, ((mkRat (9381) 10000))⟩,
    ⟨6, 0, false, ((mkRat (168279) 250000))⟩,
    ⟨31, 6, true, ((mkRat (205667) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (135461) 200000))⟩,
    ⟨32, 10, false, ((mkRat (178487) 200000))⟩,
    ⟨12, 10, true, ((mkRat (72041) 100000))⟩,
    ⟨12, 11, true, ((mkRat (82011) 200000))⟩,
    ⟨13, 12, false, ((mkRat (613897) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (178487) 200000))⟩,
    ⟨16, 0, true, ((mkRat (105241) 200000))⟩,
    ⟨16, 12, true, ((mkRat (479911) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (392081) 500000))⟩,
    ⟨17, 11, true, ((mkRat (447713) 1000000))⟩,
    ⟨33, 6, false, ((mkRat (206697) 500000))⟩,
    ⟨21, 7, true, ((mkRat (118811) 200000))⟩,
    ⟨25, 11, false, ((mkRat (280937) 500000))⟩,
    ⟨25, 13, true, ((mkRat (40963) 50000))⟩,
    ⟨26, 0, false, ((mkRat (671483) 1000000))⟩,
    ⟨34, 6, true, ((mkRat (102889) 500000))⟩,
    ⟨34, 7, false, ((mkRat (33439) 50000))⟩,
    ⟨27, 1, false, ((mkRat (671483) 1000000))⟩,
    ⟨35, 6, true, ((mkRat (226281) 1000000))⟩,
    ⟨30, 1, true, ((mkRat (471341) 1000000))⟩,
    ⟨30, 2, true, ((mkRat (138499) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (138499) 1000000))⟩,
    ⟨4, 2, false, ((mkRat (19443) 100000))⟩,
    ⟨4, 3, false, ((mkRat (19443) 100000))⟩,
    ⟨4, 8, true, ((mkRat (944069) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (944069) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (335603) 500000))⟩,
    ⟨32, 10, false, ((mkRat (892049) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (19141) 31250))⟩,
    ⟨14, 13, false, ((mkRat (892049) 1000000))⟩,
    ⟨16, 0, true, ((mkRat (105479) 200000))⟩,
    ⟨16, 12, true, ((mkRat (120319) 250000))⟩,
    ⟨17, 10, true, ((mkRat (814009) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (459457) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (606759) 1000000))⟩,
    ⟨33, 6, false, ((mkRat (190897) 500000))⟩,
    ⟨21, 0, false, ((mkRat (643143) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (150643) 250000))⟩,
    ⟨25, 11, false, ((mkRat (559747) 1000000))⟩,
    ⟨25, 13, true, ((mkRat (25887) 31250))⟩,
    ⟨34, 6, true, ((mkRat (137367) 500000))⟩,
    ⟨34, 7, false, ((mkRat (647363) 1000000))⟩,
    ⟨27, 1, false, ((mkRat (643143) 1000000))⟩],
    [((mkRat (105479) 200000), (mkRat (643143) 1000000)), ((mkRat (471341) 1000000), (mkRat (643143) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (137367) 500000), (mkRat (190897) 500000)), ((mkRat (150643) 250000), (mkRat (647363) 1000000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (814009) 1000000), (mkRat (892049) 1000000)), ((mkRat (459457) 1000000), (mkRat (559747) 1000000)), ((mkRat (120319) 250000), (mkRat (606759) 1000000)), ((mkRat (25887) 31250), (mkRat (892049) 1000000))]⟩⟩

def mmpm_node_rmmmmpppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-26416989629) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-28601591293) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-71041184763) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-14886721191) 100000000000)),
    .box (0, 4, 8) false ((mkRat (-70517739079) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-30783491293) 100000000000)),
    .box (0, 8, 9) true ((mkRat (-334680501483) 1000000000000)),
    .box (1, 2, 8) true ((mkRat (-385610427421) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-395691012269) 1000000000000)),
    .box (1, 3, 8) true ((mkRat (-181570420417) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-100298949447) 250000000000)),
    .box (1, 6, 9) true ((mkRat (-4950124107) 500000000000)),
    .box (1, 7, 8) false ((mkRat (-153412193033) 500000000000)),
    .box (1, 7, 9) true ((mkRat (20822955417) 500000000000)),
    .box (1, 8, 9) true ((mkRat (-38184866893) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-377030328841) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-6557489681) 31250000000)),
    .box (2, 6, 7) false ((mkRat (-369391203159) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-44607538969) 200000000000)),
    .box (2, 6, 9) false ((mkRat (-20041463717) 250000000000)),
    .box (2, 7, 8) false ((mkRat (1537613657) 40000000000)),
    .box (2, 7, 9) true ((mkRat (-2001424309) 7812500000)),
    .box (2, 8, 9) true ((mkRat (-4945610751) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-79599819959) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-19620868629) 125000000000)),
    .box (4, 6, 8) true ((mkRat (-21339682137) 200000000000)),
    .box (4, 6, 9) true ((mkRat (-34498926339) 500000000000)),
    .box (6, 7, 8) false ((mkRat (-17167955273) 100000000000)),
    .box (6, 7, 9) true ((mkRat (-407939111) 100000000000)),
    .box (6, 8, 9) true ((mkRat (-86956206427) 1000000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (105479) 200000))),
    (.floor (0, 1, 6) false, ((mkRat (14489333793) 100000000000))),
    (.floor (0, 1, 8) false, ((mkRat (85860855311) 200000000000))),
    (.floor (0, 3, 6) true, ((mkRat (26416989629) 50000000000))),
    (.floor (0, 3, 7) true, ((mkRat (749639) 1000000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 6) true, ((mkRat (47099121171) 500000000000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.floor (3, 6, 9) false, ((mkRat (19620868629) 125000000000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 9) false .box, ((mkRat (390232803537) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (980818026999) 1000000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (18769379627) 31250000000))),
    (.cap (1, 8, 9) true .box, ((mkRat (91627807247) 250000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (111720311181) 250000000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [7, 1, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (330893) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [13, 7, 5], ⟨areaIndex (0, 1, 6), false, ((mkRat (204233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 8, 9) 6), [16, 6, 7], ⟨areaIndex (6, 8, 9), false, ((mkRat (5641) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [15, 19, 7, 0, 18], ⟨areaIndex (1, 3, 6), false, ((mkRat (44497) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 8, 9⟩), [6, 18, 7, 2, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (38579) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [9, 3, 8, 4, 14], ⟨areaIndex (3, 6, 7), true, ((mkRat (222917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 6, 7, 8, 9⟩), [11, 10, 12, 23, 17], ⟨areaIndex (3, 6, 8), true, ((mkRat (15681) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [24, 22, 6, 3, 21], ⟨areaIndex (0, 6, 8), true, ((mkRat (82403) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [6, 5, 7, 25, 20], ⟨areaIndex (0, 1, 6), true, ((mkRat (21773) 100000))⟩⟩]⟩, .interval 26 19⟩

def mmpm_node_rmmmmpppmStage0Input : Box := [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]

def mmpm_node_rmmmmpppmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpppmStage0SignData1 : List SignStep := (mmpm_node_rmmmmpppmStage0.signs.drop 0).take 8
def mmpm_node_rmmmmpppmStage0Facts1 : List SFact := mmpm_node_rmmmmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmStage0Facts0
theorem mmpm_node_rmmmmpppmStage0Signs1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts0 mmpm_node_rmmmmpppmStage0SignData1 = some mmpm_node_rmmmmpppmStage0Facts1 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0SignData2 : List SignStep := (mmpm_node_rmmmmpppmStage0.signs.drop 8).take 8
def mmpm_node_rmmmmpppmStage0Facts2 : List SFact := mmpm_node_rmmmmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmStage0Facts1
theorem mmpm_node_rmmmmpppmStage0Signs2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts1 mmpm_node_rmmmmpppmStage0SignData2 = some mmpm_node_rmmmmpppmStage0Facts2 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0SignData3 : List SignStep := (mmpm_node_rmmmmpppmStage0.signs.drop 16).take 8
def mmpm_node_rmmmmpppmStage0Facts3 : List SFact := mmpm_node_rmmmmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmStage0Facts2
theorem mmpm_node_rmmmmpppmStage0Signs3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts2 mmpm_node_rmmmmpppmStage0SignData3 = some mmpm_node_rmmmmpppmStage0Facts3 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0SignData4 : List SignStep := (mmpm_node_rmmmmpppmStage0.signs.drop 24).take 5
def mmpm_node_rmmmmpppmStage0Facts4 : List SFact := mmpm_node_rmmmmpppmStage0SignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmStage0Facts3
theorem mmpm_node_rmmmmpppmStage0Signs4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts3 mmpm_node_rmmmmpppmStage0SignData4 = some mmpm_node_rmmmmpppmStage0Facts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Signs_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts0 mmpm_node_rmmmmpppmStage0.signs = some mmpm_node_rmmmmpppmStage0Facts4 := by
  let chunks := mmpm_node_rmmmmpppmStage0SignData1 ++ (mmpm_node_rmmmmpppmStage0SignData2 ++ (mmpm_node_rmmmmpppmStage0SignData3 ++ (mmpm_node_rmmmmpppmStage0SignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts0 steps = some mmpm_node_rmmmmpppmStage0Facts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpppmStage0Signs1_checked (replaySigns_compose mmpm_node_rmmmmpppmStage0Signs2_checked (replaySigns_compose mmpm_node_rmmmmpppmStage0Signs3_checked (mmpm_node_rmmmmpppmStage0Signs4_checked))))

theorem mmpm_node_rmmmmpppmStage0Seeds0_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds1_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds2_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds3_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds4_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds5_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds6_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Seeds_checked : mmpm_node_rmmmmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppmStage0Seeds0_checked, mmpm_node_rmmmmpppmStage0Seeds1_checked, mmpm_node_rmmmmpppmStage0Seeds2_checked, mmpm_node_rmmmmpppmStage0Seeds3_checked, mmpm_node_rmmmmpppmStage0Seeds4_checked, mmpm_node_rmmmmpppmStage0Seeds5_checked, mmpm_node_rmmmmpppmStage0Seeds6_checked]

def mmpm_node_rmmmmpppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40742689) 244140625))⟩,
    ⟨13, true, ((mkRat (6383) 15625))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5577356889) 15625000000))⟩,
    ⟨18, true, ((mkRat (1949425647) 7812500000))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (6383) 15625))⟩,
    ⟨34, true, ((mkRat (37926928039) 40000000000))⟩,
    ⟨37, true, ((mkRat (40383) 62500))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (41742411021) 200000000000))⟩,
    ⟨34, false, ((mkRat (247427583039) 250000000000))⟩,
    ⟨37, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨39, false, ((mkRat (53672735029) 62500000000))⟩,
    ⟨47, false, ((mkRat (455682600023) 500000000000))⟩,
    ⟨48, false, ((mkRat (429705518171) 500000000000))⟩,
    ⟨134, false, ((mkRat (66139493147) 100000000000))⟩,
    ⟨137, false, ((mkRat (449281) 500000))⟩,
    ⟨139, false, ((mkRat (10933167989) 15625000000))⟩,
    ⟨147, false, ((mkRat (272145920151) 500000000000))⟩,
    ⟨148, false, ((mkRat (540020955683) 1000000000000))⟩,
    ⟨189, false, ((mkRat (116753699937) 250000000000))⟩,
    ⟨347, false, ((mkRat (201853416961) 250000000000))⟩,
    ⟨379, false, ((mkRat (35264514971) 62500000000))⟩,
    ⟨478, false, ((mkRat (284982981829) 500000000000))⟩,
    ⟨79, false, ((mkRat (269683) 500000))⟩,
    ⟨138, false, ((mkRat (263281) 500000))⟩,
    ⟨16, true, ((mkRat (105249) 1000000))⟩,
    ⟨138, true, ((mkRat (1283) 8000))⟩,
    ⟨348, true, ((mkRat (129717) 1000000))⟩,
    ⟨349, true, ((mkRat (36179) 250000))⟩,
    ⟨79, true, ((mkRat (179569) 1000000))⟩,
    ⟨789, true, ((mkRat (12319) 125000))⟩,
    ⟨149, true, ((mkRat (24053) 250000))⟩,
    ⟨136, true, ((mkRat (130023) 1000000))⟩,
    ⟨67, true, ((mkRat (89951) 500000))⟩,
    ⟨136, true, ((mkRat (74789) 500000))⟩,
    ⟨678, true, ((mkRat (31011) 200000))⟩,
    ⟨369, true, ((mkRat (233509) 1000000))⟩,
    ⟨17, true, ((mkRat (378151) 1000000))⟩,
    ⟨19, true, ((mkRat (291249) 1000000))⟩,
    ⟨47, true, ((mkRat (91351) 125000))⟩,
    ⟨37, true, ((mkRat (91351) 125000))⟩,
    ⟨139, true, ((mkRat (476087) 1000000))⟩,
    ⟨147, true, ((mkRat (70553) 250000))⟩,
    ⟨178, true, ((mkRat (68211) 200000))⟩,
    ⟨379, true, ((mkRat (35569) 125000))⟩,
    ⟨36, false, ((mkRat (169683) 250000))⟩,
    ⟨689, true, ((mkRat (119153) 1000000))⟩,
    ⟨138, false, ((mkRat (464507) 1000000))⟩,
    ⟨789, true, ((mkRat (29407) 250000))⟩,
    ⟨16, true, ((mkRat (58277) 500000))⟩,
    ⟨369, false, ((mkRat (201261) 500000))⟩,
    ⟨18, true, ((mkRat (330019) 1000000))⟩,
    ⟨138, true, ((mkRat (9643) 50000))⟩,
    ⟨178, false, ((mkRat (587021) 1000000))⟩,
    ⟨348, true, ((mkRat (138241) 1000000))⟩,
    ⟨468, true, ((mkRat (123657) 1000000))⟩,
    ⟨19, true, ((mkRat (151277) 500000))⟩,
    ⟨148, true, ((mkRat (309657) 1000000))⟩,
    ⟨189, true, ((mkRat (305153) 1000000))⟩,
    ⟨379, true, ((mkRat (75907) 250000))⟩,
    ⟨27, true, ((mkRat (370319) 1000000))⟩,
    ⟨16, true, ((mkRat (7873) 62500))⟩,
    ⟨146, true, ((mkRat (11721) 125000))⟩,
    ⟨38, true, ((mkRat (117169) 500000))⟩,
    ⟨348, true, ((mkRat (35543) 250000))⟩,
    ⟨349, true, ((mkRat (3719) 25000))⟩,
    ⟨789, true, ((mkRat (64689) 500000))⟩,
    ⟨149, true, ((mkRat (10299) 100000))⟩,
    ⟨136, true, ((mkRat (18967) 125000))⟩,
    ⟨678, true, ((mkRat (166531) 1000000))⟩,
    ⟨17, true, ((mkRat (52947) 125000))⟩,
    ⟨369, true, ((mkRat (4843) 20000))⟩,
    ⟨19, true, ((mkRat (9749) 31250))⟩,
    ⟨139, true, ((mkRat (243443) 500000))⟩,
    ⟨148, true, ((mkRat (12417) 40000))⟩,
    ⟨147, true, ((mkRat (28899) 100000))⟩,
    ⟨178, true, ((mkRat (352531) 1000000))⟩,
    ⟨379, true, ((mkRat (157689) 500000))⟩,
    ⟨478, true, ((mkRat (157689) 500000))⟩,
    ⟨689, true, ((mkRat (122831) 1000000))⟩,
    ⟨138, false, ((mkRat (453031) 1000000))⟩,
    ⟨789, true, ((mkRat (33339) 250000))⟩,
    ⟨36, true, ((mkRat (198577) 500000))⟩,
    ⟨146, true, ((mkRat (94963) 1000000))⟩,
    ⟨16, true, ((mkRat (127843) 1000000))⟩,
    ⟨38, true, ((mkRat (29737) 125000))⟩,
    ⟨18, true, ((mkRat (353181) 1000000))⟩,
    ⟨138, true, ((mkRat (2433) 12500))⟩,
    ⟨19, true, ((mkRat (313843) 1000000))⟩,
    ⟨148, true, ((mkRat (15581) 50000))⟩,
    ⟨189, true, ((mkRat (308831) 1000000))⟩,
    ⟨379, true, ((mkRat (79839) 250000))⟩,
    ⟨16, true, ((mkRat (132829) 1000000))⟩,
    ⟨146, true, ((mkRat (5947) 62500))⟩,
    ⟨348, true, ((mkRat (35973) 250000))⟩,
    ⟨349, true, ((mkRat (74659) 500000))⟩,
    ⟨789, true, ((mkRat (135767) 1000000))⟩,
    ⟨149, true, ((mkRat (52431) 500000))⟩,
    ⟨67, true, ((mkRat (12853) 62500))⟩,
    ⟨136, true, ((mkRat (76121) 500000))⟩,
    ⟨678, true, ((mkRat (35361) 200000))⟩,
    ⟨17, true, ((mkRat (431477) 1000000))⟩,
    ⟨19, true, ((mkRat (318829) 1000000))⟩,
    ⟨139, true, ((mkRat (15231) 31250))⟩,
    ⟨148, true, ((mkRat (311809) 1000000))⟩,
    ⟨147, true, ((mkRat (145431) 500000))⟩,
    ⟨178, true, ((mkRat (72561) 200000))⟩,
    ⟨379, true, ((mkRat (321767) 1000000))⟩,
    ⟨478, true, ((mkRat (321767) 1000000))⟩,
    ⟨689, true, ((mkRat (30837) 250000))⟩,
    ⟨138, false, ((mkRat (442757) 1000000))⟩,
    ⟨789, true, ((mkRat (69771) 500000))⟩,
    ⟨36, true, ((mkRat (79857) 200000))⟩,
    ⟨146, true, ((mkRat (95479) 1000000))⟩,
    ⟨16, true, ((mkRat (66911) 500000))⟩,
    ⟨38, true, ((mkRat (59863) 250000))⟩,
    ⟨49, false, ((mkRat (580807) 1000000))⟩,
    ⟨18, true, ((mkRat (44947) 125000))⟩,
    ⟨138, true, ((mkRat (194723) 1000000))⟩,
    ⟨19, true, ((mkRat (159911) 500000))⟩,
    ⟨148, true, ((mkRat (39017) 125000))⟩,
    ⟨189, true, ((mkRat (77337) 250000))⟩,
    ⟨379, true, ((mkRat (162771) 500000))⟩,
    ⟨16, true, ((mkRat (135293) 1000000))⟩,
    ⟨146, true, ((mkRat (95531) 1000000))⟩,
    ⟨348, true, ((mkRat (144317) 1000000))⟩,
    ⟨349, true, ((mkRat (9341) 62500))⟩,
    ⟨789, true, ((mkRat (2206) 15625))⟩,
    ⟨149, true, ((mkRat (13121) 125000))⟩,
    ⟨67, true, ((mkRat (52063) 250000))⟩,
    ⟨136, true, ((mkRat (152373) 1000000))⟩,
    ⟨678, true, ((mkRat (90591) 500000))⟩,
    ⟨17, true, ((mkRat (87309) 200000))⟩,
    ⟨19, true, ((mkRat (321293) 1000000))⟩,
    ⟨139, true, ((mkRat (487523) 1000000))⟩,
    ⟨148, true, ((mkRat (78047) 250000))⟩,
    ⟨147, true, ((mkRat (36371) 125000))⟩,
    ⟨178, true, ((mkRat (183591) 500000))⟩,
    ⟨379, true, ((mkRat (20449) 62500))⟩,
    ⟨478, true, ((mkRat (20449) 62500))⟩,
    ⟨367, true, ((mkRat (112637) 250000))⟩,
    ⟨689, true, ((mkRat (123421) 1000000))⟩,
    ⟨789, true, ((mkRat (143323) 1000000))⟩,
    ⟨36, true, ((mkRat (400217) 1000000))⟩,
    ⟨146, true, ((mkRat (23889) 250000))⟩,
    ⟨16, true, ((mkRat (67793) 500000))⟩,
    ⟨38, true, ((mkRat (239837) 1000000))⟩,
    ⟨49, false, ((mkRat (287077) 500000))⟩,
    ⟨139, false, ((mkRat (349479) 500000))⟩,
    ⟨18, true, ((mkRat (90611) 250000))⟩,
    ⟨19, true, ((mkRat (160793) 500000))⟩,
    ⟨137, true, ((mkRat (695921) 1000000))⟩,
    ⟨148, true, ((mkRat (312213) 1000000))⟩,
    ⟨189, true, ((mkRat (309421) 1000000))⟩,
    ⟨379, true, ((mkRat (329323) 1000000))⟩,
    ⟨16, true, ((mkRat (27243) 200000))⟩,
    ⟨146, true, ((mkRat (2389) 25000))⟩,
    ⟨348, true, ((mkRat (72211) 500000))⟩,
    ⟨138, true, ((mkRat (97531) 500000))⟩,
    ⟨349, true, ((mkRat (14949) 100000))⟩,
    ⟨789, true, ((mkRat (144197) 1000000))⟩,
    ⟨149, true, ((mkRat (26249) 250000))⟩,
    ⟨67, true, ((mkRat (105013) 500000))⟩,
    ⟨136, true, ((mkRat (30479) 200000))⟩,
    ⟨678, true, ((mkRat (917) 5000))⟩,
    ⟨17, true, ((mkRat (439241) 1000000))⟩,
    ⟨19, true, ((mkRat (64443) 200000))⟩,
    ⟨139, true, ((mkRat (97509) 200000))⟩,
    ⟨148, true, ((mkRat (312217) 1000000))⟩,
    ⟨147, true, ((mkRat (72749) 250000))⟩,
    ⟨178, true, ((mkRat (1847) 5000))⟩,
    ⟨379, true, ((mkRat (330197) 1000000))⟩,
    ⟨478, true, ((mkRat (330197) 1000000))⟩,
    ⟨367, true, ((mkRat (227007) 500000))⟩,
    ⟨689, true, ((mkRat (123431) 1000000))⟩,
    ⟨789, true, ((mkRat (145369) 1000000))⟩,
    ⟨36, true, ((mkRat (400447) 1000000))⟩,
    ⟨146, true, ((mkRat (19113) 200000))⟩,
    ⟨16, true, ((mkRat (136341) 1000000))⟩,
    ⟨38, true, ((mkRat (59983) 250000))⟩,
    ⟨49, false, ((mkRat (570457) 1000000))⟩,
    ⟨139, false, ((mkRat (698073) 1000000))⟩,
    ⟨18, true, ((mkRat (363737) 1000000))⟩,
    ⟨19, true, ((mkRat (322341) 1000000))⟩,
    ⟨137, true, ((mkRat (699409) 1000000))⟩,
    ⟨148, true, ((mkRat (156111) 500000))⟩,
    ⟨189, true, ((mkRat (309431) 1000000))⟩,
    ⟨379, true, ((mkRat (331369) 1000000))⟩,
    ⟨16, true, ((mkRat (136623) 1000000))⟩,
    ⟨146, true, ((mkRat (47783) 500000))⟩,
    ⟨348, true, ((mkRat (2257) 15625))⟩,
    ⟨138, true, ((mkRat (4891) 25000))⟩,
    ⟨134, true, ((mkRat (373567) 1000000))⟩,
    ⟨349, true, ((mkRat (149499) 1000000))⟩,
    ⟨789, true, ((mkRat (145851) 1000000))⟩,
    ⟨149, true, ((mkRat (105001) 1000000))⟩,
    ⟨67, true, ((mkRat (10569) 50000))⟩,
    ⟨136, true, ((mkRat (381) 2500))⟩,
    ⟨678, true, ((mkRat (92337) 500000))⟩,
    ⟨13, false, ((mkRat (103107) 125000))⟩,
    ⟨17, false, ((mkRat (414541) 500000))⟩,
    ⟨17, true, ((mkRat (441003) 1000000))⟩,
    ⟨19, true, ((mkRat (322623) 1000000))⟩,
    ⟨139, true, ((mkRat (9751) 20000))⟩,
    ⟨148, true, ((mkRat (312223) 1000000))⟩,
    ⟨147, true, ((mkRat (291001) 1000000))⟩,
    ⟨178, true, ((mkRat (185337) 500000))⟩,
    ⟨379, true, ((mkRat (331851) 1000000))⟩,
    ⟨478, true, ((mkRat (331851) 1000000))⟩,
    ⟨367, true, ((mkRat (455931) 1000000))⟩,
    ⟨689, true, ((mkRat (15429) 125000))⟩,
    ⟨789, true, ((mkRat (3663) 25000))⟩,
    ⟨36, true, ((mkRat (50063) 125000))⟩,
    ⟨16, true, ((mkRat (136679) 1000000))⟩,
    ⟨38, true, ((mkRat (59989) 250000))⟩,
    ⟨19, false, ((mkRat (573621) 1000000))⟩,
    ⟨139, false, ((mkRat (697587) 1000000))⟩,
    ⟨18, true, ((mkRat (182219) 500000))⟩,
    ⟨19, true, ((mkRat (322679) 1000000))⟩,
    ⟨137, true, ((mkRat (701331) 1000000))⟩,
    ⟨379, true, ((mkRat (8313) 25000))⟩,
    ⟨16, true, ((mkRat (13683) 100000))⟩,
    ⟨348, true, ((mkRat (28891) 200000))⟩,
    ⟨138, true, ((mkRat (97979) 500000))⟩,
    ⟨134, true, ((mkRat (93393) 250000))⟩,
    ⟨349, true, ((mkRat (149501) 1000000))⟩,
    ⟨789, true, ((mkRat (36699) 250000))⟩,
    ⟨149, true, ((mkRat (52501) 500000))⟩,
    ⟨67, true, ((mkRat (53029) 250000))⟩,
    ⟨136, true, ((mkRat (76201) 500000))⟩,
    ⟨678, true, ((mkRat (185399) 1000000))⟩,
    ⟨13, false, ((mkRat (824851) 1000000))⟩,
    ⟨17, false, ((mkRat (829077) 1000000))⟩,
    ⟨17, true, ((mkRat (220973) 500000))⟩,
    ⟨19, true, ((mkRat (32283) 100000))⟩,
    ⟨137, true, ((mkRat (701333) 1000000))⟩,
    ⟨139, true, ((mkRat (7618) 15625))⟩,
    ⟨147, true, ((mkRat (145501) 500000))⟩,
    ⟨178, true, ((mkRat (371399) 1000000))⟩,
    ⟨478, false, ((mkRat (569959) 1000000))⟩,
    ⟨379, true, ((mkRat (83199) 250000))⟩,
    ⟨478, true, ((mkRat (83199) 250000))⟩,
    ⟨367, true, ((mkRat (18283) 40000))⟩,
    ⟨368, true, ((mkRat (66759) 500000))⟩,
    ⟨789, true, ((mkRat (73589) 500000))⟩,
    ⟨36, true, ((mkRat (200259) 500000))⟩,
    ⟨146, true, ((mkRat (95567) 1000000))⟩,
    ⟨16, true, ((mkRat (6843) 50000))⟩,
    ⟨28, true, ((mkRat (44739) 250000))⟩,
    ⟨38, true, ((mkRat (119981) 500000))⟩,
    ⟨19, false, ((mkRat (143223) 250000))⟩,
    ⟨139, false, ((mkRat (697309) 1000000))⟩,
    ⟨18, true, ((mkRat (364813) 1000000))⟩,
    ⟨19, true, ((mkRat (16143) 50000))⟩,
    ⟨137, true, ((mkRat (702477) 1000000))⟩,
    ⟨379, true, ((mkRat (166589) 500000))⟩,
    ⟨16, true, ((mkRat (136941) 1000000))⟩,
    ⟨348, true, ((mkRat (144457) 1000000))⟩,
    ⟨138, true, ((mkRat (196147) 1000000))⟩,
    ⟨134, true, ((mkRat (373573) 1000000))⟩,
    ⟨789, true, ((mkRat (18417) 125000))⟩,
    ⟨67, true, ((mkRat (212537) 1000000))⟩,
    ⟨136, true, ((mkRat (38101) 250000))⟩,
    ⟨689, true, ((mkRat (123531) 1000000))⟩,
    ⟨678, true, ((mkRat (46453) 250000))⟩,
    ⟨13, false, ((mkRat (16497) 20000))⟩,
    ⟨17, false, ((mkRat (207269) 250000))⟩,
    ⟨17, true, ((mkRat (221239) 500000))⟩,
    ⟨19, true, ((mkRat (322941) 1000000))⟩,
    ⟨137, true, ((mkRat (702479) 1000000))⟩,
    ⟨367, false, ((mkRat (326579) 500000))⟩,
    ⟨139, true, ((mkRat (243777) 500000))⟩,
    ⟨178, true, ((mkRat (92953) 250000))⟩,
    ⟨379, true, ((mkRat (41667) 125000))⟩,
    ⟨478, true, ((mkRat (41667) 125000))⟩,
    ⟨367, true, ((mkRat (457783) 1000000))⟩,
    ⟨368, true, ((mkRat (133601) 1000000))⟩,
    ⟨789, true, ((mkRat (29511) 200000))⟩,
    ⟨26, true, ((mkRat (210631) 1000000))⟩,
    ⟨36, true, ((mkRat (200261) 500000))⟩,
    ⟨16, true, ((mkRat (136957) 1000000))⟩,
    ⟨38, true, ((mkRat (59991) 250000))⟩,
    ⟨19, false, ((mkRat (143119) 250000))⟩,
    ⟨139, false, ((mkRat (697151) 1000000))⟩,
    ⟨18, true, ((mkRat (365021) 1000000))⟩,
    ⟨19, true, ((mkRat (322957) 1000000))⟩,
    ⟨137, true, ((mkRat (703187) 1000000))⟩,
    ⟨379, true, ((mkRat (66711) 200000))⟩,
    ⟨16, true, ((mkRat (137001) 1000000))⟩,
    ⟨138, true, ((mkRat (24533) 125000))⟩,
    ⟨789, true, ((mkRat (29529) 200000))⟩,
    ⟨149, true, ((mkRat (105003) 1000000))⟩,
    ⟨67, true, ((mkRat (212783) 1000000))⟩,
    ⟨689, true, ((mkRat (123651) 1000000))⟩,
    ⟨678, true, ((mkRat (2907) 15625))⟩,
    ⟨17, true, ((mkRat (13837) 31250))⟩,
    ⟨19, true, ((mkRat (323001) 1000000))⟩,
    ⟨147, true, ((mkRat (291003) 1000000))⟩,
    ⟨178, true, ((mkRat (23253) 62500))⟩,
    ⟨379, true, ((mkRat (66729) 200000))⟩,
    ⟨367, true, ((mkRat (458197) 1000000))⟩,
    ⟨368, true, ((mkRat (2673) 20000))⟩,
    ⟨789, true, ((mkRat (14777) 100000))⟩,
    ⟨36, true, ((mkRat (400523) 1000000))⟩,
    ⟨16, true, ((mkRat (13701) 100000))⟩,
    ⟨19, false, ((mkRat (572239) 1000000))⟩,
    ⟨139, false, ((mkRat (34853) 50000))⟩,
    ⟨18, true, ((mkRat (365139) 1000000))⟩,
    ⟨17, true, ((mkRat (442793) 1000000))⟩,
    ⟨19, true, ((mkRat (32301) 100000))⟩,
    ⟨137, true, ((mkRat (703601) 1000000))⟩,
    ⟨379, true, ((mkRat (33377) 100000))⟩,
    ⟨16, true, ((mkRat (34259) 250000))⟩,
    ⟨138, true, ((mkRat (196333) 1000000))⟩,
    ⟨134, true, ((mkRat (186787) 500000))⟩,
    ⟨79, true, ((mkRat (15007) 62500))⟩,
    ⟨789, true, ((mkRat (73911) 500000))⟩,
    ⟨67, true, ((mkRat (8517) 40000))⟩,
    ⟨689, true, ((mkRat (123719) 1000000))⟩,
    ⟨678, true, ((mkRat (186183) 1000000))⟩,
    ⟨13, false, ((mkRat (824849) 1000000))⟩,
    ⟨17, false, ((mkRat (33163) 40000))⟩,
    ⟨17, true, ((mkRat (442961) 1000000))⟩,
    ⟨19, true, ((mkRat (80759) 250000))⟩,
    ⟨178, true, ((mkRat (372183) 1000000))⟩,
    ⟨189, true, ((mkRat (309719) 1000000))⟩,
    ⟨379, true, ((mkRat (166911) 500000))⟩,
    ⟨478, true, ((mkRat (166911) 500000))⟩,
    ⟨24, false, ((mkRat (824849) 1000000))⟩,
    ⟨367, true, ((mkRat (114609) 250000))⟩,
    ⟨67, false, ((mkRat (527011) 1000000))⟩,
    ⟨348, false, ((mkRat (175377) 500000))⟩,
    ⟨16, true, ((mkRat (137041) 1000000))⟩]
theorem mmpm_node_rmmmmpppmStage0Records_eq : mmpm_node_rmmmmpppmStage0Records = mmpm_node_rmmmmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpppmStage0Area0_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area1_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area2_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area3_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area4_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (48,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area5_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (60,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area6_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (72,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area7_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (84,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area8_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (96,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area9_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (108,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area10_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (120,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area11_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (132,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area12_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (144,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area13_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (156,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area14_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (168,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area15_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (180,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area16_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (192,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area17_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (204,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area18_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (216,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area19_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (228,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area20_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (240,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area21_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (252,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area22_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (264,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area23_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (276,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area24_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (288,12) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area25_checked :
    mmpm_node_rmmmmpppmStage0.area.checkSlice .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records (300,10) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Area_checked :
    mmpm_node_rmmmmpppmStage0.area.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 10)] mmpm_node_rmmmmpppmStage0Records_eq (by decide +kernel) mmpm_node_rmmmmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppmStage0Area0_checked, mmpm_node_rmmmmpppmStage0Area1_checked, mmpm_node_rmmmmpppmStage0Area2_checked, mmpm_node_rmmmmpppmStage0Area3_checked, mmpm_node_rmmmmpppmStage0Area4_checked, mmpm_node_rmmmmpppmStage0Area5_checked, mmpm_node_rmmmmpppmStage0Area6_checked, mmpm_node_rmmmmpppmStage0Area7_checked, mmpm_node_rmmmmpppmStage0Area8_checked, mmpm_node_rmmmmpppmStage0Area9_checked, mmpm_node_rmmmmpppmStage0Area10_checked, mmpm_node_rmmmmpppmStage0Area11_checked, mmpm_node_rmmmmpppmStage0Area12_checked, mmpm_node_rmmmmpppmStage0Area13_checked, mmpm_node_rmmmmpppmStage0Area14_checked, mmpm_node_rmmmmpppmStage0Area15_checked, mmpm_node_rmmmmpppmStage0Area16_checked, mmpm_node_rmmmmpppmStage0Area17_checked, mmpm_node_rmmmmpppmStage0Area18_checked, mmpm_node_rmmmmpppmStage0Area19_checked, mmpm_node_rmmmmpppmStage0Area20_checked, mmpm_node_rmmmmpppmStage0Area21_checked, mmpm_node_rmmmmpppmStage0Area22_checked, mmpm_node_rmmmmpppmStage0Area23_checked, mmpm_node_rmmmmpppmStage0Area24_checked, mmpm_node_rmmmmpppmStage0Area25_checked]

theorem mmpm_node_rmmmmpppmStage0Factors0_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Factors1_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Factors2_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Factors3_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Factors4_checked :
    (listSlice mmpm_node_rmmmmpppmStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Factors_checked : mmpm_node_rmmmmpppmStage0.coordinate.factors.all (CoordinateFactor.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppmStage0Factors0_checked, mmpm_node_rmmmmpppmStage0Factors1_checked, mmpm_node_rmmmmpppmStage0Factors2_checked, mmpm_node_rmmmmpppmStage0Factors3_checked, mmpm_node_rmmmmpppmStage0Factors4_checked]

def mmpm_node_rmmmmpppmStage0CutData1 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 0).take 5
def mmpm_node_rmmmmpppmStage0CutBox1 : Box := [((mkRat (442961) 1000000), (mkRat (824849) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpppmStage0Cut1_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0CutData1 = some mmpm_node_rmmmmpppmStage0CutBox1 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData2 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 5).take 5
def mmpm_node_rmmmmpppmStage0CutBox2 : Box := [((mkRat (442961) 1000000), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (255357) 1000000), (mkRat (425501) 500000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpppmStage0Cut2_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox1 mmpm_node_rmmmmpppmStage0CutData2 = some mmpm_node_rmmmmpppmStage0CutBox2 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData3 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 10).take 5
def mmpm_node_rmmmmpppmStage0CutBox3 : Box := [((mkRat (442961) 1000000), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (122453) 250000)), ((mkRat (255357) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (322509) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (311879) 500000)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))]
theorem mmpm_node_rmmmmpppmStage0Cut3_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox2 mmpm_node_rmmmmpppmStage0CutData3 = some mmpm_node_rmmmmpppmStage0CutBox3 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData4 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 15).take 5
def mmpm_node_rmmmmpppmStage0CutBox4 : Box := [((mkRat (442961) 1000000), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (122453) 250000)), ((mkRat (255357) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (322509) 500000), (mkRat (448253) 500000)), ((mkRat (46133) 125000), (mkRat (311879) 500000)), ((mkRat (191311) 500000), (mkRat (314247) 500000)), ((mkRat (646177) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut4_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox3 mmpm_node_rmmmmpppmStage0CutData4 = some mmpm_node_rmmmmpppmStage0CutBox4 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData5 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 20).take 5
def mmpm_node_rmmmmpppmStage0CutBox5 : Box := [((mkRat (8031) 15625), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (122453) 250000)), ((mkRat (389237) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (331433) 500000), (mkRat (448253) 500000)), ((mkRat (47933) 125000), (mkRat (311879) 500000)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (646177) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut5_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox4 mmpm_node_rmmmmpppmStage0CutData5 = some mmpm_node_rmmmmpppmStage0CutBox5 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData6 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 25).take 5
def mmpm_node_rmmmmpppmStage0CutBox6 : Box := [((mkRat (8031) 15625), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (824849) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (122453) 250000)), ((mkRat (546409) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (331433) 500000), (mkRat (448253) 500000)), ((mkRat (47933) 125000), (mkRat (148851) 250000)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (148451) 200000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut6_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox5 mmpm_node_rmmmmpppmStage0CutData6 = some mmpm_node_rmmmmpppmStage0CutBox6 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData7 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 30).take 5
def mmpm_node_rmmmmpppmStage0CutBox7 : Box := [((mkRat (8031) 15625), (mkRat (686807) 1000000)), ((mkRat (6383) 15625), (mkRat (686807) 1000000)), ((mkRat (50719) 500000), (mkRat (217811) 1000000)), ((mkRat (112747) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (486663) 1000000)), ((mkRat (546409) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (331433) 500000), (mkRat (448253) 500000)), ((mkRat (47933) 125000), (mkRat (1819) 3125)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (780843) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut7_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox6 mmpm_node_rmmmmpppmStage0CutData7 = some mmpm_node_rmmmmpppmStage0CutBox7 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData8 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 35).take 5
def mmpm_node_rmmmmpppmStage0CutBox8 : Box := [((mkRat (8031) 15625), (mkRat (686807) 1000000)), ((mkRat (17079) 40000), (mkRat (686807) 1000000)), ((mkRat (135409) 1000000), (mkRat (217811) 1000000)), ((mkRat (135409) 1000000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (456197) 1000000)), ((mkRat (546409) 1000000), (mkRat (685547) 1000000)), ((mkRat (221273) 250000), 1), ((mkRat (883627) 1000000), 1), ((mkRat (34389) 50000), (mkRat (448253) 500000)), ((mkRat (47933) 125000), (mkRat (1819) 3125)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (780843) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut8_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox7 mmpm_node_rmmmmpppmStage0CutData8 = some mmpm_node_rmmmmpppmStage0CutBox8 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData9 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 40).take 5
def mmpm_node_rmmmmpppmStage0CutBox9 : Box := [((mkRat (8031) 15625), (mkRat (168279) 250000)), ((mkRat (17079) 40000), (mkRat (686807) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (199533) 1000000), (mkRat (456197) 1000000)), ((mkRat (546409) 1000000), (mkRat (685547) 1000000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (34389) 50000), (mkRat (448253) 500000)), ((mkRat (47933) 125000), (mkRat (1819) 3125)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (780843) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut9_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox8 mmpm_node_rmmmmpppmStage0CutData9 = some mmpm_node_rmmmmpppmStage0CutBox9 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData10 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 45).take 5
def mmpm_node_rmmmmpppmStage0CutBox10 : Box := [((mkRat (8031) 15625), (mkRat (168279) 250000)), ((mkRat (17079) 40000), (mkRat (686807) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205667) 1000000), (mkRat (456197) 1000000)), ((mkRat (546409) 1000000), (mkRat (135461) 200000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (72041) 100000), (mkRat (178487) 200000)), ((mkRat (82011) 200000), (mkRat (1819) 3125)), ((mkRat (58793) 125000), (mkRat (314247) 500000)), ((mkRat (780843) 1000000), (mkRat (895183) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut10_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox9 mmpm_node_rmmmmpppmStage0CutData10 = some mmpm_node_rmmmmpppmStage0CutBox10 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData11 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 50).take 5
def mmpm_node_rmmmmpppmStage0CutBox11 : Box := [((mkRat (105241) 200000), (mkRat (168279) 250000)), ((mkRat (17079) 40000), (mkRat (686807) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205667) 1000000), (mkRat (456197) 1000000)), ((mkRat (546409) 1000000), (mkRat (135461) 200000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (392081) 500000), (mkRat (178487) 200000)), ((mkRat (82011) 200000), (mkRat (1819) 3125)), ((mkRat (479911) 1000000), (mkRat (613897) 1000000)), ((mkRat (780843) 1000000), (mkRat (178487) 200000))]
theorem mmpm_node_rmmmmpppmStage0Cut11_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox10 mmpm_node_rmmmmpppmStage0CutData11 = some mmpm_node_rmmmmpppmStage0CutBox11 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData12 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 55).take 5
def mmpm_node_rmmmmpppmStage0CutBox12 : Box := [((mkRat (105241) 200000), (mkRat (168279) 250000)), ((mkRat (17079) 40000), (mkRat (686807) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (205667) 1000000), (mkRat (206697) 500000)), ((mkRat (118811) 200000), (mkRat (135461) 200000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (392081) 500000), (mkRat (178487) 200000)), ((mkRat (447713) 1000000), (mkRat (280937) 500000)), ((mkRat (479911) 1000000), (mkRat (613897) 1000000)), ((mkRat (40963) 50000), (mkRat (178487) 200000))]
theorem mmpm_node_rmmmmpppmStage0Cut12_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox11 mmpm_node_rmmmmpppmStage0CutData12 = some mmpm_node_rmmmmpppmStage0CutBox12 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData13 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 60).take 5
def mmpm_node_rmmmmpppmStage0CutBox13 : Box := [((mkRat (105241) 200000), (mkRat (671483) 1000000)), ((mkRat (17079) 40000), (mkRat (671483) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (135409) 1000000), (mkRat (197309) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226281) 1000000), (mkRat (206697) 500000)), ((mkRat (118811) 200000), (mkRat (33439) 50000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (392081) 500000), (mkRat (178487) 200000)), ((mkRat (447713) 1000000), (mkRat (280937) 500000)), ((mkRat (479911) 1000000), (mkRat (613897) 1000000)), ((mkRat (40963) 50000), (mkRat (178487) 200000))]
theorem mmpm_node_rmmmmpppmStage0Cut13_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox12 mmpm_node_rmmmmpppmStage0CutData13 = some mmpm_node_rmmmmpppmStage0CutBox13 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData14 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 65).take 5
def mmpm_node_rmmmmpppmStage0CutBox14 : Box := [((mkRat (105241) 200000), (mkRat (671483) 1000000)), ((mkRat (471341) 1000000), (mkRat (671483) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226281) 1000000), (mkRat (206697) 500000)), ((mkRat (118811) 200000), (mkRat (33439) 50000)), ((mkRat (9381) 10000), 1), ((mkRat (9381) 10000), 1), ((mkRat (392081) 500000), (mkRat (178487) 200000)), ((mkRat (447713) 1000000), (mkRat (280937) 500000)), ((mkRat (479911) 1000000), (mkRat (613897) 1000000)), ((mkRat (40963) 50000), (mkRat (178487) 200000))]
theorem mmpm_node_rmmmmpppmStage0Cut14_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox13 mmpm_node_rmmmmpppmStage0CutData14 = some mmpm_node_rmmmmpppmStage0CutBox14 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData15 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 70).take 5
def mmpm_node_rmmmmpppmStage0CutBox15 : Box := [((mkRat (105241) 200000), (mkRat (335603) 500000)), ((mkRat (471341) 1000000), (mkRat (671483) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226281) 1000000), (mkRat (206697) 500000)), ((mkRat (118811) 200000), (mkRat (33439) 50000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (392081) 500000), (mkRat (892049) 1000000)), ((mkRat (447713) 1000000), (mkRat (280937) 500000)), ((mkRat (479911) 1000000), (mkRat (19141) 31250)), ((mkRat (40963) 50000), (mkRat (178487) 200000))]
theorem mmpm_node_rmmmmpppmStage0Cut15_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox14 mmpm_node_rmmmmpppmStage0CutData15 = some mmpm_node_rmmmmpppmStage0CutBox15 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData16 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 75).take 5
def mmpm_node_rmmmmpppmStage0CutBox16 : Box := [((mkRat (105479) 200000), (mkRat (335603) 500000)), ((mkRat (471341) 1000000), (mkRat (671483) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226281) 1000000), (mkRat (206697) 500000)), ((mkRat (118811) 200000), (mkRat (33439) 50000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (814009) 1000000), (mkRat (892049) 1000000)), ((mkRat (459457) 1000000), (mkRat (280937) 500000)), ((mkRat (120319) 250000), (mkRat (19141) 31250)), ((mkRat (40963) 50000), (mkRat (892049) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut16_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox15 mmpm_node_rmmmmpppmStage0CutData16 = some mmpm_node_rmmmmpppmStage0CutBox16 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData17 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 80).take 5
def mmpm_node_rmmmmpppmStage0CutBox17 : Box := [((mkRat (105479) 200000), (mkRat (643143) 1000000)), ((mkRat (471341) 1000000), (mkRat (671483) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (226281) 1000000), (mkRat (190897) 500000)), ((mkRat (150643) 250000), (mkRat (33439) 50000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (814009) 1000000), (mkRat (892049) 1000000)), ((mkRat (459457) 1000000), (mkRat (559747) 1000000)), ((mkRat (120319) 250000), (mkRat (606759) 1000000)), ((mkRat (40963) 50000), (mkRat (892049) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut17_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox16 mmpm_node_rmmmmpppmStage0CutData17 = some mmpm_node_rmmmmpppmStage0CutBox17 := by
  decide +kernel

def mmpm_node_rmmmmpppmStage0CutData18 : List Cut := (mmpm_node_rmmmmpppmStage0.coordinate.updates.drop 85).take 4
def mmpm_node_rmmmmpppmStage0CutBox18 : Box := [((mkRat (105479) 200000), (mkRat (643143) 1000000)), ((mkRat (471341) 1000000), (mkRat (643143) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (137367) 500000), (mkRat (190897) 500000)), ((mkRat (150643) 250000), (mkRat (647363) 1000000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (814009) 1000000), (mkRat (892049) 1000000)), ((mkRat (459457) 1000000), (mkRat (559747) 1000000)), ((mkRat (120319) 250000), (mkRat (606759) 1000000)), ((mkRat (25887) 31250), (mkRat (892049) 1000000))]
theorem mmpm_node_rmmmmpppmStage0Cut18_checked : fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0CutBox17 mmpm_node_rmmmmpppmStage0CutData18 = some mmpm_node_rmmmmpppmStage0CutBox18 := by
  decide +kernel

theorem mmpm_node_rmmmmpppmStage0Cuts_checked :
    fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0.coordinate.updates = some mmpm_node_rmmmmpppmStage0.coordinate.final := by
  let chunks := mmpm_node_rmmmmpppmStage0CutData1 ++ (mmpm_node_rmmmmpppmStage0CutData2 ++ (mmpm_node_rmmmmpppmStage0CutData3 ++ (mmpm_node_rmmmmpppmStage0CutData4 ++ (mmpm_node_rmmmmpppmStage0CutData5 ++ (mmpm_node_rmmmmpppmStage0CutData6 ++ (mmpm_node_rmmmmpppmStage0CutData7 ++ (mmpm_node_rmmmmpppmStage0CutData8 ++ (mmpm_node_rmmmmpppmStage0CutData9 ++ (mmpm_node_rmmmmpppmStage0CutData10 ++ (mmpm_node_rmmmmpppmStage0CutData11 ++ (mmpm_node_rmmmmpppmStage0CutData12 ++ (mmpm_node_rmmmmpppmStage0CutData13 ++ (mmpm_node_rmmmmpppmStage0CutData14 ++ (mmpm_node_rmmmmpppmStage0CutData15 ++ (mmpm_node_rmmmmpppmStage0CutData16 ++ (mmpm_node_rmmmmpppmStage0CutData17 ++ (mmpm_node_rmmmmpppmStage0CutData18)))))))))))))))))
  have hUpdates : chunks = mmpm_node_rmmmmpppmStage0.coordinate.updates := by rfl
  have hFinal : mmpm_node_rmmmmpppmStage0CutBox18 = mmpm_node_rmmmmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0Input updates = some mmpm_node_rmmmmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmpm_node_rmmmmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) mmpm_node_rmmmmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut1_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut2_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut3_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut4_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut5_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut6_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut7_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut8_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut9_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut10_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut11_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut12_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut13_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut14_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut15_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut16_checked (fastRefineBox_compose mmpm_node_rmmmmpppmStage0Cut17_checked (mmpm_node_rmmmmpppmStage0Cut18_checked)))))))))))))))))))

theorem mmpm_node_rmmmmpppmStage0Coordinate_checked :
    mmpm_node_rmmmmpppmStage0.coordinate.check .mmpm mmpm_node_rmmmmpppmStage0Input mmpm_node_rmmmmpppmStage0Facts4 mmpm_node_rmmmmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts mmpm_node_rmmmmpppmStage0Factors_checked mmpm_node_rmmmmpppmStage0Cuts_checked

theorem mmpm_node_rmmmmpppmStage0_checked : mmpm_node_rmmmmpppmStage0.check .mmpm mmpm_node_rmmmmpppmStage0Input (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  exact Stage.check_of_parts mmpm_node_rmmmmpppmStage0Signs_checked mmpm_node_rmmmmpppmStage0Area_checked (mmpm_node_rmmmmpppmStage0Records_eq ▸ mmpm_node_rmmmmpppmStage0Coordinate_checked)

def mmpm_node_rmmmmpppmEndInput : Box := [((mkRat (105479) 200000), (mkRat (643143) 1000000)), ((mkRat (471341) 1000000), (mkRat (643143) 1000000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (138499) 1000000), (mkRat (19443) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (137367) 500000), (mkRat (190897) 500000)), ((mkRat (150643) 250000), (mkRat (647363) 1000000)), ((mkRat (944069) 1000000), 1), ((mkRat (944069) 1000000), 1), ((mkRat (814009) 1000000), (mkRat (892049) 1000000)), ((mkRat (459457) 1000000), (mkRat (559747) 1000000)), ((mkRat (120319) 250000), (mkRat (606759) 1000000)), ((mkRat (25887) 31250), (mkRat (892049) 1000000))]

def mmpm_node_rmmmmpppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))

def mmpm_node_rmmmmpppmEndSignData1 : List SignStep := (mmpm_node_rmmmmpppmEnd.signs.drop 0).take 8
def mmpm_node_rmmmmpppmEndFacts1 : List SFact := mmpm_node_rmmmmpppmEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmEndFacts0
theorem mmpm_node_rmmmmpppmEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts0 mmpm_node_rmmmmpppmEndSignData1 = some mmpm_node_rmmmmpppmEndFacts1 := by
  decide +kernel

def mmpm_node_rmmmmpppmEndSignData2 : List SignStep := (mmpm_node_rmmmmpppmEnd.signs.drop 8).take 8
def mmpm_node_rmmmmpppmEndFacts2 : List SFact := mmpm_node_rmmmmpppmEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmEndFacts1
theorem mmpm_node_rmmmmpppmEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts1 mmpm_node_rmmmmpppmEndSignData2 = some mmpm_node_rmmmmpppmEndFacts2 := by
  decide +kernel

def mmpm_node_rmmmmpppmEndSignData3 : List SignStep := (mmpm_node_rmmmmpppmEnd.signs.drop 16).take 8
def mmpm_node_rmmmmpppmEndFacts3 : List SFact := mmpm_node_rmmmmpppmEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmEndFacts2
theorem mmpm_node_rmmmmpppmEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts2 mmpm_node_rmmmmpppmEndSignData3 = some mmpm_node_rmmmmpppmEndFacts3 := by
  decide +kernel

def mmpm_node_rmmmmpppmEndSignData4 : List SignStep := (mmpm_node_rmmmmpppmEnd.signs.drop 24).take 6
def mmpm_node_rmmmmpppmEndFacts4 : List SFact := mmpm_node_rmmmmpppmEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rmmmmpppmEndFacts3
theorem mmpm_node_rmmmmpppmEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts3 mmpm_node_rmmmmpppmEndSignData4 = some mmpm_node_rmmmmpppmEndFacts4 := by
  decide +kernel

theorem mmpm_node_rmmmmpppmEndSigns_checked :
    replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts0 mmpm_node_rmmmmpppmEnd.signs = some mmpm_node_rmmmmpppmEndFacts4 := by
  let chunks := mmpm_node_rmmmmpppmEndSignData1 ++ (mmpm_node_rmmmmpppmEndSignData2 ++ (mmpm_node_rmmmmpppmEndSignData3 ++ (mmpm_node_rmmmmpppmEndSignData4)))
  have hSteps : chunks = mmpm_node_rmmmmpppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts0 steps = some mmpm_node_rmmmmpppmEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rmmmmpppmEndSigns1_checked (replaySigns_compose mmpm_node_rmmmmpppmEndSigns2_checked (replaySigns_compose mmpm_node_rmmmmpppmEndSigns3_checked (mmpm_node_rmmmmpppmEndSigns4_checked))))

theorem mmpm_node_rmmmmpppmEndSeeds0_checked :
    (listSlice mmpm_node_rmmmmpppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmEndSeeds1_checked :
    (listSlice mmpm_node_rmmmmpppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmEndSeeds2_checked :
    (listSlice mmpm_node_rmmmmpppmEnd.area.seeds (16,2)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmEndSeeds_checked : mmpm_node_rmmmmpppmEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppmEndSeeds0_checked, mmpm_node_rmmmmpppmEndSeeds1_checked, mmpm_node_rmmmmpppmEndSeeds2_checked]

def mmpm_node_rmmmmpppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (105479) 200000))⟩,
    ⟨16, true, ((mkRat (14489333793) 100000000000))⟩,
    ⟨18, true, ((mkRat (85860855311) 200000000000))⟩,
    ⟨36, true, ((mkRat (26416989629) 50000000000))⟩,
    ⟨37, true, ((mkRat (749639) 1000000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (47099121171) 500000000000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨369, true, ((mkRat (19620868629) 125000000000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨19, false, ((mkRat (390232803537) 1000000000000))⟩,
    ⟨34, false, ((mkRat (980818026999) 1000000000000))⟩,
    ⟨139, false, ((mkRat (18769379627) 31250000000))⟩,
    ⟨189, false, ((mkRat (91627807247) 250000000000))⟩,
    ⟨379, false, ((mkRat (111720311181) 250000000000))⟩,
    ⟨19, true, ((mkRat (330893) 1000000))⟩,
    ⟨16, false, ((mkRat (204233) 1000000))⟩,
    ⟨689, false, ((mkRat (5641) 31250))⟩,
    ⟨136, false, ((mkRat (44497) 200000))⟩,
    ⟨16, true, ((mkRat (38579) 200000))⟩,
    ⟨367, true, ((mkRat (222917) 500000))⟩,
    ⟨368, true, ((mkRat (15681) 125000))⟩,
    ⟨68, true, ((mkRat (82403) 250000))⟩,
    ⟨16, true, ((mkRat (21773) 100000))⟩]
theorem mmpm_node_rmmmmpppmEndRecords_eq : mmpm_node_rmmmmpppmEndRecords = mmpm_node_rmmmmpppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rmmmmpppmEndArea0_checked :
    mmpm_node_rmmmmpppmEnd.area.checkSlice .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 mmpm_node_rmmmmpppmEndRecords (0,9) = true := by
  decide +kernel

theorem mmpm_node_rmmmmpppmEndArea_checked :
    mmpm_node_rmmmmpppmEnd.area.check .mmpm mmpm_node_rmmmmpppmEndInput mmpm_node_rmmmmpppmEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rmmmmpppmEndRecords [(0, 9)] mmpm_node_rmmmmpppmEndRecords_eq (by decide +kernel) mmpm_node_rmmmmpppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rmmmmpppmEndArea0_checked]

theorem mmpm_node_rmmmmpppmEnd_checked : mmpm_node_rmmmmpppmEnd.check .mmpm mmpm_node_rmmmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rmmmmpppmEndSigns_checked mmpm_node_rmmmmpppmEndArea_checked
  rw [← mmpm_node_rmmmmpppmEndRecords_eq]
  decide +kernel

def mmpm_node_rmmmmpppm : Branch :=
  .refine mmpm_node_rmmmmpppmStage0 (.area mmpm_node_rmmmmpppmEnd)

theorem mmpm_node_rmmmmpppm_checked : mmpm_node_rmmmmpppm.check .mmpm [((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (6383) 15625), (mkRat (916791) 1000000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (50719) 500000), (mkRat (45531) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (116611) 1000000), (mkRat (547293) 1000000)), ((mkRat (232781) 1000000), (mkRat (425501) 500000)), ((mkRat (873783) 1000000), 1), ((mkRat (873783) 1000000), 1), ((mkRat (305409) 500000), (mkRat (448253) 500000)), ((mkRat (365691) 1000000), (mkRat (21547) 31250)), ((mkRat (46509) 125000), (mkRat (21547) 31250)), ((mkRat (289439) 500000), (mkRat (448253) 500000))] (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) = true := by
  change mmpm_node_rmmmmpppmStage0.check .mmpm mmpm_node_rmmmmpppmStage0Input (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm))))))))) && (mmpm_node_rmmmmpppmEnd.check .mmpm mmpm_node_rmmmmpppmEndInput (Bracket.fact (1, 6, 8) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rmmmmpppmStage0_checked, mmpm_node_rmmmmpppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
