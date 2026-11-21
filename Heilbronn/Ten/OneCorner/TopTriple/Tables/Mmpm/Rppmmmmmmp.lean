module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmmmmmmp of the mmpm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmpm_node_rppmmmmmmpEnd : AreaLeaf :=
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
    .quadrilateral ⟨(0, 2, 3, 7), [6, 8], 9, ((0, 7, 9), true), ((mkRat (39920904841) 40000000000))⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 8, 9), true),
    .plucker ⟨6, 0, 2, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 1, 4, 9⟩ ((1, 8, 9), true),
    .capacity ⟨(2, 7, 9), [6], 8, ((2, 7, 8), false)⟩ true ((mkRat (36467265889) 62500000000)),
    .plucker ⟨7, 0, 2, 6, 8⟩ ((6, 7, 8), false)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (418911) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (368508885213) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (410277) 1000000))),
    (.floor (0, 2, 7) true, ((mkRat (90314686287) 250000000000))),
    (.cost (0, 2, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 2, 9) true, ((mkRat (64797918549) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (237376797059) 250000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 8], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (657679) 1000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (3201354099) 25000000000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (31062932601) 200000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [8, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [8], ((mkRat (279) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [8], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [8], ((mkRat (279) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (228639) 250000))),
    (.cap (0, 2, 3) true .box, ((mkRat (24488799911) 125000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197804272609) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (181005004981) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (167420776289) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (227615539003) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (85542908763) 100000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (126529703829) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (30879835231) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (178407) 200000))),
    (.cap (1, 7, 8) false .box, ((mkRat (148645594389) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (65990901819) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (53904358121) 100000000000))),
    (.cap (2, 3, 9) true .box, ((mkRat (130369139059) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (898313) 1000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (69532153193) 100000000000))),
    (.cap (2, 8, 9) true .box, ((mkRat (217195271277) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (160265327391) 200000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (107057223711) 200000000000))),
    (.cap (4, 7, 8) false .box, ((mkRat (54212291237) 100000000000)))], #[⟨.relation (.fan (2, 4, 7) 9), [57, 30, 40], ⟨areaIndex (2, 4, 9), false, ((mkRat (526313) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [61, 36, 38], ⟨areaIndex (7, 8, 9), false, ((mkRat (349287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [27, 7, 28, 6, 59], ⟨areaIndex (0, 2, 6), true, ((mkRat (115223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [23, 8, 32, 3, 46], ⟨areaIndex (2, 3, 4), true, ((mkRat (91007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 17, 34, 16, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (120931) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 9⟩), [33, 18, 37, 16, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (6731) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 68, 38, 18, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (143963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 7, 8, 9⟩), [32, 38, 33, 36, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (34183) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [32, 1, 19, 8, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (167877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 7, 8, 9⟩), [24, 41, 25, 40, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (41729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 8⟩), [29, 10, 36, 5, 55], ⟨areaIndex (0, 7, 8), true, ((mkRat (182061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [32, 21, 37, 19, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (101441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 7, 9⟩), [29, 38, 31, 36, 64], ⟨areaIndex (2, 3, 8), true, ((mkRat (99047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [30, 41, 31, 74, 63], ⟨areaIndex (7, 8, 9), true, ((mkRat (103073) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 9), [39, 3, 28, 8, 72, 9, 47], ⟨areaIndex (2, 4, 6), true, ((mkRat (134363) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 8 9), [41, 3, 31, 8, 72, 11, 47], ⟨areaIndex (2, 4, 8), true, ((mkRat (191213) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 7 8 9), [76, 71, 41, 18, 74, 69, 62], ⟨areaIndex (1, 3, 9), true, ((mkRat (17791) 100000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [78, 21, 41, 15, 31, 19, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (42401) 200000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 8 9), [70, 21, 41, 18, 38, 19, 53], ⟨areaIndex (3, 4, 9), true, ((mkRat (144483) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [42, 4, 73, 77, 13, 24, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (182879) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [18, 28, 21, 22, 79, 26, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (83821) 500000))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 9), [32, 28, 74, 22, 81, 26, 61], ⟨areaIndex (2, 4, 6), true, ((mkRat (163301) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 4 9), [71, 30, 81, 15, 20, 23, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (38529) 200000))⟩⟩,
    ⟨.relation (.six 3 4 2 6 7 9), [26, 81, 30, 67, 28, 32, 54], ⟨areaIndex (6, 7, 9), true, ((mkRat (84647) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 7), [0, 42, 18, 13, 2, 35, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (15223) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 42, 32, 13, 12, 35, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (59117) 250000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 4 7), [14, 76, 19, 31, 15, 41, 57], ⟨areaIndex (1, 8, 9), true, ((mkRat (4617) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [66, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (102613) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [23, 44, 46], ⟨areaIndex (0, 2, 7), false, ((mkRat (51371) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [26, 65, 82], ⟨areaIndex (0, 2, 7), true, ((mkRat (195551) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [27, 65, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (301223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [32, 8, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (369241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [32, 8, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (146609) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [81, 8, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (128443) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [27, 83, 87], ⟨areaIndex (1, 2, 8), true, ((mkRat (51609) 125000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 89, 76], ⟨areaIndex (1, 7, 8), true, ((mkRat (155749) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [75, 29, 36], ⟨areaIndex (2, 3, 7), true, ((mkRat (285047) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [84, 27, 88], ⟨areaIndex (2, 4, 8), true, ((mkRat (492769) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 86], ⟨areaIndex (2, 7, 9), true, ((mkRat (177647) 500000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 76], ⟨areaIndex (3, 7, 9), true, ((mkRat (289073) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [74, 41, 76], ⟨areaIndex (4, 7, 8), true, ((mkRat (148757) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 1, 4, 9, 8) false)) ⟨areaIndex (1, 2, 8), areaIndex (2, 8, 9), areaIndex (1, 2, 9), (mkRat (1023) 1000)⟩, [97, 59], ⟨areaIndex (1, 2, 9), true, ((mkRat (59389) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 7, 8, true⟩, [51, 101, 21, 104, 98, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (7547) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [52, 102, 21, 85, 43, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (16343) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [52, 102, 21, 85, 19, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (102491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [53, 105, 89, 21, 17, 34, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (129107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 8, 9, false⟩, [54, 67, 84, 22, 31, 38, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (25417) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 8, 0, 2, true⟩, [55, 36, 29, 75, 44, 91], ⟨areaIndex (0, 2, 8), false, ((mkRat (572123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [56, 108, 28, 22, 4, 8, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (26149) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [57, 107, 101, 80, 90, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (270073) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [57, 107, 101, 80, 57], ⟨areaIndex (2, 4, 9), false, ((mkRat (27533) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [57, 107, 101, 80, 29, 103], ⟨areaIndex (7, 8, 9), true, ((mkRat (128281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 9), 6, 4, 8, false⟩, [59, 109, 28, 27, 58, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (94421) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [61, 114, 38, 36, 18, 85], ⟨areaIndex (1, 3, 8), true, ((mkRat (38511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 3, 4, true⟩, [61, 114, 38, 36, 32, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (145677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 2, false⟩, [62, 114, 41, 107, 4, 92, 93], ⟨areaIndex (0, 2, 9), true, ((mkRat (171223) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 2, false⟩, [62, 114, 41, 107, 14, 15, 97], ⟨areaIndex (1, 2, 9), true, ((mkRat (278987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 114, 41, 107, 71, 18, 116], ⟨areaIndex (1, 3, 9), true, ((mkRat (49989) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 7, true⟩, [62, 114, 41, 107, 57, 29], ⟨areaIndex (2, 7, 9), false, ((mkRat (556797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 4, true⟩, [62, 114, 41, 107, 32, 117], ⟨areaIndex (3, 4, 9), true, ((mkRat (29319) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 3, 6, true⟩, [62, 114, 41, 107, 67, 34, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (131517) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [101, 119, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (727281) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [22, 28, 123], ⟨areaIndex (2, 3, 9), true, ((mkRat (317517) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 7, 9) 6), [121, 26, 28], ⟨areaIndex (6, 7, 9), false, ((mkRat (370797) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 109], ⟨areaIndex (2, 8, 9), true, ((mkRat (62617) 200000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 114], ⟨areaIndex (3, 7, 9), true, ((mkRat (314281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [125, 8, 122, 3, 106], ⟨areaIndex (2, 3, 4), true, ((mkRat (38563) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [122, 11, 38, 8, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (31623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 17, 34, 71, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (6243) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 120, 38, 18, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (163999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [122, 1, 20, 8, 112], ⟨areaIndex (1, 3, 4), true, ((mkRat (94361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [130, 96, 41, 8, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (150709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [100, 20, 41, 14, 113], ⟨areaIndex (1, 4, 8), true, ((mkRat (65531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [84, 13, 27, 111, 115], ⟨areaIndex (0, 2, 6), true, ((mkRat (2238) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 7, 9⟩), [26, 123, 28, 34, 126], ⟨areaIndex (2, 3, 6), true, ((mkRat (51481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [32, 21, 128, 19, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (105119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [100, 36, 29, 130, 62], ⟨areaIndex (2, 3, 8), true, ((mkRat (111657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [101, 41, 127, 138, 113], ⟨areaIndex (7, 8, 9), true, ((mkRat (74857) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [26, 120, 101, 17, 28, 18, 50], ⟨areaIndex (6, 7, 9), true, ((mkRat (190989) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [100, 21, 41, 124, 127, 19, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (239801) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 7 9), [18, 28, 21, 137, 120, 26, 61], ⟨areaIndex (1, 2, 6), true, ((mkRat (2842) 15625))⟩⟩,
    ⟨.relation (.six 2 6 3 4 7 9), [32, 28, 138, 137, 134, 26, 61], ⟨areaIndex (2, 4, 6), true, ((mkRat (83489) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [135, 101, 41, 124, 20, 29, 57], ⟨areaIndex (1, 8, 9), true, ((mkRat (68379) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [124, 41, 101, 135, 21, 100, 62], ⟨areaIndex (1, 2, 9), true, ((mkRat (295191) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [4, 42, 24, 13, 94, 27, 115], ⟨areaIndex (0, 2, 7), true, ((mkRat (113439) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 42, 32, 13, 94, 35, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (61193) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [129, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (399651) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [99, 44, 46], ⟨areaIndex (0, 2, 7), false, ((mkRat (815889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 8)), [27, 136, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (20577) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [134, 8, 106], ⟨areaIndex (0, 4, 9), true, ((mkRat (141533) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 145, 140], ⟨areaIndex (1, 7, 8), true, ((mkRat (23717) 62500))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [137, 28, 123], ⟨areaIndex (2, 3, 9), true, ((mkRat (327479) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [139, 29, 36], ⟨areaIndex (2, 3, 7), true, ((mkRat (297657) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [144, 27, 148], ⟨areaIndex (2, 4, 8), true, ((mkRat (2019) 4000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [142, 101, 138], ⟨areaIndex (2, 4, 7), true, ((mkRat (350107) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 141], ⟨areaIndex (2, 7, 9), true, ((mkRat (376989) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 140], ⟨areaIndex (3, 7, 9), true, ((mkRat (167857) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [138, 41, 140], ⟨areaIndex (4, 7, 8), true, ((mkRat (347833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [110, 27, 13, 136, 94, 157, 160], ⟨areaIndex (4, 6, 7), true, ((mkRat (234307) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [51, 158, 21, 146, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (259083) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 7, 8, true⟩, [51, 158, 21, 146, 153, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (38381) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [52, 159, 21, 120, 43, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (408269) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 7, true⟩, [52, 159, 21, 120, 19, 32], ⟨areaIndex (4, 7, 9), true, ((mkRat (107353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [53, 163, 145, 21, 17, 34, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (135781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 8, 9, false⟩, [54, 131, 144, 137, 127, 38, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (134641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, false⟩, [57, 161, 26, 144, 44, 8, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (19069) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [57, 165, 158, 142, 149, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (515091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [57, 165, 158, 142, 57], ⟨areaIndex (2, 4, 9), false, ((mkRat (413971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 7, true⟩, [57, 165, 158, 142, 57], ⟨areaIndex (2, 7, 9), false, ((mkRat (551159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [57, 165, 158, 142, 29, 160], ⟨areaIndex (7, 8, 9), true, ((mkRat (78543) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 3, false⟩, [171, 141, 28, 26, 155, 154], ⟨areaIndex (2, 3, 6), true, ((mkRat (52741) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 9), 6, 0, 2, false⟩, [59, 167, 28, 27, 151, 118], ⟨areaIndex (0, 2, 6), true, ((mkRat (143801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 2, true⟩, [60, 160, 36, 130, 44, 149, 150], ⟨areaIndex (0, 2, 8), false, ((mkRat (544849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 0, 2, false⟩, [62, 172, 41, 165, 4, 147, 151], ⟨areaIndex (0, 2, 9), true, ((mkRat (374077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 172, 41, 165, 133, 18, 132], ⟨areaIndex (1, 3, 9), true, ((mkRat (262083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 7, true⟩, [62, 172, 41, 165, 57, 29], ⟨areaIndex (2, 7, 9), false, ((mkRat (547907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [27, 174, 13], ⟨areaIndex (0, 2, 8), true, ((mkRat (329801) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [35, 168, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (56269) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [173, 143, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (38037) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [158, 146, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (38259) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [173, 28, 166], ⟨areaIndex (2, 3, 9), true, ((mkRat (334263) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 167], ⟨areaIndex (2, 8, 9), true, ((mkRat (320641) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 172], ⟨areaIndex (3, 7, 9), true, ((mkRat (171543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [27, 176, 28, 179, 59], ⟨areaIndex (0, 2, 6), true, ((mkRat (30139) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 6, 7, 9⟩), [155, 28, 183, 26, 178], ⟨areaIndex (2, 3, 6), true, ((mkRat (5363) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [183, 8, 134, 3, 164], ⟨areaIndex (2, 3, 4), true, ((mkRat (405861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [134, 180, 38, 8, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (20009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 17, 34, 133, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (131379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 177, 38, 18, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (41527) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [134, 1, 20, 8, 169], ⟨areaIndex (1, 3, 4), true, ((mkRat (49661) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [189, 152, 41, 8, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (39049) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [156, 20, 41, 14, 170], ⟨areaIndex (1, 4, 8), true, ((mkRat (142161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [156, 36, 29, 189, 62], ⟨areaIndex (2, 3, 8), true, ((mkRat (1782) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [142, 21, 158, 20, 162], ⟨areaIndex (4, 7, 9), true, ((mkRat (1107) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [158, 41, 184, 196, 170], ⟨areaIndex (7, 8, 9), true, ((mkRat (85217) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [26, 177, 158, 17, 28, 18, 50], ⟨areaIndex (6, 7, 9), true, ((mkRat (97981) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [156, 21, 41, 182, 184, 19, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (15549) 62500))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [8, 28, 193, 186, 152, 187, 164], ⟨areaIndex (2, 4, 6), true, ((mkRat (87077) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [194, 158, 41, 182, 20, 29, 57], ⟨areaIndex (1, 8, 9), true, ((mkRat (18563) 125000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [182, 41, 158, 194, 21, 156, 62], ⟨areaIndex (1, 2, 9), true, ((mkRat (316711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [181, 44, 43], ⟨areaIndex (0, 1, 2), false, ((mkRat (730097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [188, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (779071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [155, 44, 46], ⟨areaIndex (0, 2, 7), false, ((mkRat (803279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [193, 8, 164], ⟨areaIndex (0, 4, 9), true, ((mkRat (57833) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [158, 202, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (7867) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [185, 177, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (698169) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 201, 197], ⟨areaIndex (1, 7, 8), true, ((mkRat (205969) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [187, 28, 166], ⟨areaIndex (2, 3, 9), true, ((mkRat (336041) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [195, 29, 36], ⟨areaIndex (2, 3, 7), true, ((mkRat (18753) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [200, 27, 148], ⟨areaIndex (2, 4, 8), true, ((mkRat (255963) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [199, 158, 196], ⟨areaIndex (2, 4, 7), true, ((mkRat (736473) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [57, 199, 196], ⟨areaIndex (2, 7, 9), false, ((mkRat (538829) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 198], ⟨areaIndex (2, 7, 9), true, ((mkRat (190981) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [60, 193, 196], ⟨areaIndex (3, 7, 9), false, ((mkRat (534431) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 197], ⟨areaIndex (3, 7, 9), true, ((mkRat (178217) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [196, 41, 197], ⟨areaIndex (4, 7, 8), true, ((mkRat (187067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [175, 27, 13, 186, 94, 213, 218], ⟨areaIndex (4, 6, 7), true, ((mkRat (498171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [51, 215, 21, 202, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (513193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 2, true⟩, [52, 36, 209, 191, 203, 44, 205], ⟨areaIndex (0, 2, 8), false, ((mkRat (51517) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [52, 36, 209, 191, 14, 54, 57], ⟨areaIndex (2, 4, 8), false, ((mkRat (136243) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [52, 217, 21, 177, 43, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (102051) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [53, 197, 201, 21, 17, 34, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (27891) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 8, 9, false⟩, [54, 190, 200, 187, 184, 38, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (1729) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [56, 224, 28, 187, 4, 8, 206], ⟨areaIndex (0, 4, 6), true, ((mkRat (219659) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 3, false⟩, [57, 219, 26, 200, 44, 8, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (51383) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [57, 196, 215, 199, 204, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (507143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [57, 196, 215, 199, 57], ⟨areaIndex (2, 4, 9), false, ((mkRat (405651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [57, 196, 215, 199, 29, 218], ⟨areaIndex (7, 8, 9), true, ((mkRat (170541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 1, 2, false⟩, [214, 198, 28, 26, 207, 202], ⟨areaIndex (1, 2, 6), true, ((mkRat (47611) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 3, false⟩, [214, 198, 28, 26, 211, 210], ⟨areaIndex (2, 3, 6), true, ((mkRat (54893) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 8, false⟩, [214, 198, 28, 26, 222, 218, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (365439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [216, 230, 38, 36, 208, 177], ⟨areaIndex (1, 3, 8), true, ((mkRat (1671) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 230, 41, 196, 192, 208, 234], ⟨areaIndex (1, 3, 9), true, ((mkRat (134063) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (167420776289) 200000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (25562609359) 125000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (51847911297) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1402899306791) 1000000000000)⟩, [8, 228], ⟨areaIndex (0, 3, 9), true, ((mkRat (606263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [35, 227, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (144383) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [232, 231, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (39323) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [215, 202, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (791673) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [217, 235, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (17939) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [52, 235, 21], ⟨areaIndex (3, 7, 9), false, ((mkRat (530909) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [232, 28, 224], ⟨areaIndex (2, 3, 9), true, ((mkRat (342241) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [200, 26, 219], ⟨areaIndex (2, 4, 7), true, ((mkRat (30613) 40000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 225], ⟨areaIndex (2, 8, 9), true, ((mkRat (2027) 6250))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 230], ⟨areaIndex (3, 7, 9), true, ((mkRat (356541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 6, 7, 9⟩), [211, 28, 242, 26, 214], ⟨areaIndex (2, 3, 6), true, ((mkRat (13857) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [243, 28, 199, 26, 214], ⟨areaIndex (2, 4, 6), true, ((mkRat (175031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [242, 8, 193, 3, 223], ⟨areaIndex (2, 3, 4), true, ((mkRat (415829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [193, 237, 38, 8, 223], ⟨areaIndex (3, 4, 8), true, ((mkRat (10213) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 17, 34, 192, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (134483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 235, 38, 240, 241], ⟨areaIndex (1, 3, 8), true, ((mkRat (172663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [193, 1, 20, 8, 228], ⟨areaIndex (1, 3, 4), true, ((mkRat (50691) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [249, 206, 41, 8, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (31693) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [212, 20, 41, 14, 229], ⟨areaIndex (1, 4, 8), true, ((mkRat (73361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [247, 13, 27, 226, 233], ⟨areaIndex (0, 2, 6), true, ((mkRat (19543) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [212, 36, 29, 249, 62], ⟨areaIndex (2, 3, 8), true, ((mkRat (28963) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [199, 21, 215, 20, 220], ⟨areaIndex (4, 7, 9), true, ((mkRat (57151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [215, 41, 244, 257, 229], ⟨areaIndex (7, 8, 9), true, ((mkRat (89477) 500000))⟩⟩,
    ⟨.relation (.six 1 3 2 6 7 9), [26, 235, 215, 17, 28, 240, 50], ⟨areaIndex (6, 7, 9), true, ((mkRat (40209) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [212, 21, 41, 239, 244, 19, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (127313) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [8, 28, 253, 255, 206, 246, 223], ⟨areaIndex (2, 4, 6), true, ((mkRat (44443) 250000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [254, 215, 41, 239, 20, 29, 57], ⟨areaIndex (1, 8, 9), true, ((mkRat (153973) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [239, 41, 215, 254, 21, 212, 62], ⟨areaIndex (1, 2, 9), true, ((mkRat (65401) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [238, 44, 43], ⟨areaIndex (0, 1, 2), false, ((mkRat (717237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [248, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (769103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [211, 44, 46], ⟨areaIndex (0, 2, 7), false, ((mkRat (100111) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [253, 8, 223], ⟨areaIndex (0, 4, 9), true, ((mkRat (72891) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [215, 263, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (801967) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [245, 235, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (717667) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 262, 258], ⟨areaIndex (1, 7, 8), true, ((mkRat (425927) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 6, 9)), [246, 28, 224], ⟨areaIndex (2, 3, 9), true, ((mkRat (343311) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 8)), [256, 29, 36], ⟨areaIndex (2, 3, 7), true, ((mkRat (75463) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [261, 26, 219], ⟨areaIndex (2, 4, 7), true, ((mkRat (768943) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [57, 260, 257], ⟨areaIndex (2, 7, 9), false, ((mkRat (105877) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 259], ⟨areaIndex (2, 7, 9), true, ((mkRat (77409) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [60, 253, 257], ⟨areaIndex (3, 7, 9), false, ((mkRat (6607) 12500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 258], ⟨areaIndex (3, 7, 9), true, ((mkRat (182477) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [257, 41, 258], ⟨areaIndex (4, 7, 8), true, ((mkRat (24141) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [221, 27, 13, 255, 94, 273, 278], ⟨areaIndex (4, 6, 7), true, ((mkRat (129731) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [221, 27, 13, 255, 267, 260, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (79011) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [51, 275, 21, 263, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (50811) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 2, true⟩, [52, 36, 270, 251, 264, 44, 266], ⟨areaIndex (0, 2, 8), false, ((mkRat (62913) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [52, 36, 270, 251, 14, 54, 57], ⟨areaIndex (2, 4, 8), false, ((mkRat (169369) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [52, 277, 21, 235, 43, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (102043) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [53, 258, 262, 21, 17, 34, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (70583) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 8, 9, false⟩, [54, 250, 261, 246, 244, 38, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (7007) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [56, 285, 28, 246, 4, 8, 267], ⟨areaIndex (0, 4, 6), true, ((mkRat (441037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 4, false⟩, [57, 279, 26, 261, 57], ⟨areaIndex (2, 4, 6), false, ((mkRat (286389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 7, 8, true⟩, [57, 279, 26, 261, 29, 278], ⟨areaIndex (6, 7, 8), true, ((mkRat (9371) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [57, 257, 275, 260, 265, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (125049) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [57, 257, 275, 260, 57], ⟨areaIndex (2, 4, 9), false, ((mkRat (198483) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 0, 3, false⟩, [274, 259, 28, 26, 44, 95, 236], ⟨areaIndex (0, 3, 6), true, ((mkRat (54103) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 1, 2, false⟩, [274, 259, 28, 26, 268, 263], ⟨areaIndex (1, 2, 6), true, ((mkRat (49583) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 3, false⟩, [274, 259, 28, 26, 272, 271], ⟨areaIndex (2, 3, 6), true, ((mkRat (113339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 4, true⟩, [274, 259, 28, 26, 273, 260], ⟨areaIndex (2, 4, 6), true, ((mkRat (22477) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 8, false⟩, [274, 259, 28, 26, 283, 278, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (355251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [276, 258, 38, 36, 269, 235], ⟨areaIndex (1, 3, 8), true, ((mkRat (3469) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 258, 41, 257, 252, 269, 297], ⟨areaIndex (1, 3, 9), true, ((mkRat (55297) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 8, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 8) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (237376797059) 250000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (167420776289) 200000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (25562609359) 125000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (51847911297) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1402899306791) 1000000000000)⟩, [8, 290], ⟨areaIndex (0, 3, 9), true, ((mkRat (122193) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [35, 292, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (147103) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [294, 293, 17], ⟨areaIndex (1, 2, 3), true, ((mkRat (404671) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [275, 263, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (16141) 20000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [277, 298, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (734439) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [52, 298, 21], ⟨areaIndex (3, 7, 9), false, ((mkRat (10451) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [294, 295, 250], ⟨areaIndex (2, 3, 4), true, ((mkRat (213819) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [294, 28, 285], ⟨areaIndex (2, 3, 9), true, ((mkRat (69501) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [295, 26, 279], ⟨areaIndex (2, 4, 7), true, ((mkRat (39587) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [295, 27, 148], ⟨areaIndex (2, 4, 8), true, ((mkRat (129397) 250000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 286], ⟨areaIndex (2, 8, 9), true, ((mkRat (16307) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [36, 35, 289], ⟨areaIndex (3, 6, 7), true, ((mkRat (27971) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 6, 7, 9⟩), [272, 28, 306, 26, 274], ⟨areaIndex (2, 3, 6), true, ((mkRat (28519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [307, 28, 260, 26, 274], ⟨areaIndex (2, 4, 6), true, ((mkRat (9191) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [253, 300, 38, 8, 284], ⟨areaIndex (3, 4, 8), true, ((mkRat (1033) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [32, 17, 310, 252, 52], ⟨areaIndex (3, 4, 6), true, ((mkRat (135933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 298, 38, 303, 304], ⟨areaIndex (1, 3, 8), true, ((mkRat (179917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [253, 1, 20, 8, 290], ⟨areaIndex (1, 3, 4), true, ((mkRat (103001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [313, 267, 41, 8, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (159561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [308, 20, 41, 14, 291], ⟨areaIndex (1, 4, 8), true, ((mkRat (151259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [312, 13, 27, 287, 296], ⟨areaIndex (0, 2, 6), true, ((mkRat (163579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [26, 280, 28, 279, 288], ⟨areaIndex (6, 7, 9), true, ((mkRat (109913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [260, 21, 275, 20, 281], ⟨areaIndex (4, 7, 9), true, ((mkRat (23489) 200000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [308, 21, 41, 302, 309, 19, 53], ⟨areaIndex (2, 4, 9), true, ((mkRat (258201) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 4 7 8 9), [278, 28, 41, 26, 321, 27, 288], ⟨areaIndex (7, 8, 9), true, ((mkRat (24221) 125000))⟩⟩,
    ⟨.relation (.six 2 7 1 4 8 9), [318, 275, 41, 302, 20, 29, 57], ⟨areaIndex (1, 8, 9), true, ((mkRat (3167) 20000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [302, 41, 275, 318, 21, 308, 62], ⟨areaIndex (1, 2, 9), true, ((mkRat (335229) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 289, 32, 13, 94, 35, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (245517) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [301, 44, 43], ⟨areaIndex (0, 1, 2), false, ((mkRat (176449) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [305, 44, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (378647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 7)), [272, 44, 46], ⟨areaIndex (0, 2, 7), false, ((mkRat (199771) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [317, 8, 284], ⟨areaIndex (0, 4, 9), true, ((mkRat (73181) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [21, 324, 323], ⟨areaIndex (1, 7, 8), true, ((mkRat (222559) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [312, 26, 279], ⟨areaIndex (2, 4, 7), true, ((mkRat (24867) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [57, 322, 321], ⟨areaIndex (2, 7, 9), false, ((mkRat (522667) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 320], ⟨areaIndex (2, 7, 9), true, ((mkRat (202913) 500000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [333, 26, 28], ⟨areaIndex (6, 7, 9), false, ((mkRat (336667) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [36, 38, 323], ⟨areaIndex (3, 7, 9), true, ((mkRat (47471) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [321, 41, 323], ⟨areaIndex (4, 7, 8), true, ((mkRat (404213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [282, 27, 13, 319, 94, 332, 337], ⟨areaIndex (4, 6, 7), true, ((mkRat (21533) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [282, 27, 13, 319, 330, 322, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (16043) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [51, 334, 21, 325, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (489329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 0, 2, true⟩, [52, 36, 331, 315, 327, 44, 329], ⟨areaIndex (0, 2, 8), false, ((mkRat (24419) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 8, 2, 4, false⟩, [52, 36, 331, 315, 14, 54, 57], ⟨areaIndex (2, 4, 8), false, ((mkRat (672347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [52, 336, 21, 298, 43, 46], ⟨areaIndex (0, 3, 9), false, ((mkRat (408127) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 7), 9, 3, 6, true⟩, [53, 323, 324, 21, 17, 310, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (35681) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 8, 9, false⟩, [54, 314, 312, 311, 309, 38, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (141023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [56, 344, 28, 311, 4, 8, 330], ⟨areaIndex (0, 4, 6), true, ((mkRat (442027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 4, false⟩, [57, 338, 26, 312, 57], ⟨areaIndex (2, 4, 6), false, ((mkRat (66747) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 0, 4, false⟩, [57, 321, 334, 322, 328, 48], ⟨areaIndex (0, 4, 9), false, ((mkRat (479123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 2, 4, false⟩, [57, 321, 334, 322, 57], ⟨areaIndex (2, 4, 9), false, ((mkRat (187521) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [57, 321, 334, 322, 29, 337], ⟨areaIndex (7, 8, 9), true, ((mkRat (194767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 0, 3, false⟩, [333, 320, 28, 26, 44, 95, 299], ⟨areaIndex (0, 3, 6), true, ((mkRat (14119) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 4, true⟩, [333, 320, 28, 26, 332, 322], ⟨areaIndex (2, 4, 6), true, ((mkRat (46883) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 4, 8, false⟩, [333, 320, 28, 26, 342, 337, 41], ⟨areaIndex (4, 6, 8), false, ((mkRat (34461) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 1, 7, false⟩, [60, 337, 36, 313, 52, 19], ⟨areaIndex (1, 7, 8), false, ((mkRat (23749) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [62, 350, 41, 321, 316, 303, 315], ⟨areaIndex (1, 3, 9), true, ((mkRat (56883) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [35, 351, 13], ⟨areaIndex (0, 3, 8), true, ((mkRat (37369) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [334, 325, 21], ⟨areaIndex (1, 2, 7), true, ((mkRat (166811) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [52, 355, 21], ⟨areaIndex (3, 7, 9), false, ((mkRat (25731) 50000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [352, 26, 338], ⟨areaIndex (2, 4, 7), true, ((mkRat (818857) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [352, 27, 326], ⟨areaIndex (2, 4, 8), true, ((mkRat (526049) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 345], ⟨areaIndex (2, 8, 9), true, ((mkRat (327023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [36, 38, 350], ⟨areaIndex (3, 7, 9), true, ((mkRat (380767) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [321, 41, 350], ⟨areaIndex (4, 7, 8), true, ((mkRat (101303) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [359, 28, 322, 26, 333], ⟨areaIndex (2, 4, 6), true, ((mkRat (47911) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [317, 356, 38, 8, 343], ⟨areaIndex (3, 4, 8), true, ((mkRat (166621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 9⟩), [322, 1, 20, 4, 348], ⟨areaIndex (1, 2, 4), true, ((mkRat (64877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [317, 1, 20, 8, 348], ⟨areaIndex (1, 3, 4), true, ((mkRat (8611) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [365, 330, 41, 8, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (40061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 8, 9⟩), [360, 20, 41, 366, 349], ⟨areaIndex (1, 4, 8), true, ((mkRat (8131) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [364, 13, 27, 346, 353], ⟨areaIndex (0, 2, 6), true, ((mkRat (2672) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [26, 339, 28, 338, 335], ⟨areaIndex (2, 4, 6), true, ((mkRat (96511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [26, 339, 28, 338, 347], ⟨areaIndex (6, 7, 9), true, ((mkRat (243397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 8, 9⟩), [27, 339, 28, 326, 347], ⟨areaIndex (6, 8, 9), true, ((mkRat (141403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 6, 8⟩), [29, 338, 26, 363, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (97681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 7⟩), [322, 21, 334, 20, 340], ⟨areaIndex (4, 7, 9), true, ((mkRat (63101) 500000))⟩⟩,
    ⟨.relation (.six 1 7 2 4 8 9), [360, 21, 41, 357, 361, 19, 354], ⟨areaIndex (2, 4, 9), true, ((mkRat (66067) 250000))⟩⟩,
    ⟨.relation (.six 2 6 4 7 8 9), [363, 28, 41, 26, 375, 27, 347], ⟨areaIndex (7, 8, 9), true, ((mkRat (108751) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 2 7 9), [357, 41, 334, 369, 21, 360, 62], ⟨areaIndex (1, 2, 9), true, ((mkRat (177529) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 374, 32, 13, 94, 35, 46], ⟨areaIndex (4, 6, 8), true, ((mkRat (249683) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 377, 94, 38, 95, 41, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (53563) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [368, 8, 343], ⟨areaIndex (0, 4, 9), true, ((mkRat (293497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [362, 355, 21], ⟨areaIndex (1, 3, 7), true, ((mkRat (379091) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [371, 26, 338], ⟨areaIndex (2, 4, 7), true, ((mkRat (824347) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [371, 27, 379], ⟨areaIndex (2, 4, 8), true, ((mkRat (107141) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [57, 376, 375], ⟨areaIndex (2, 7, 9), false, ((mkRat (507843) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [26, 28, 372], ⟨areaIndex (2, 7, 9), true, ((mkRat (429397) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [27, 28, 373], ⟨areaIndex (2, 8, 9), true, ((mkRat (327403) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 8)), [60, 365, 36], ⟨areaIndex (4, 7, 8), false, ((mkRat (270853) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [375, 41, 377], ⟨areaIndex (4, 7, 8), true, ((mkRat (13647) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 7, true⟩, [341, 27, 13, 370, 94, 383, 389], ⟨areaIndex (4, 6, 7), true, ((mkRat (567987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 9, true⟩, [341, 27, 13, 370, 381, 376, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (163793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 8, 9, false⟩, [341, 27, 13, 370, 380, 387], ⟨areaIndex (6, 8, 9), true, ((mkRat (143943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 9, 1, 2, true⟩, [51, 386, 21, 378, 51], ⟨areaIndex (1, 2, 9), false, ((mkRat (232879) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 2, 4, false⟩, [57, 390, 26, 371, 57], ⟨areaIndex (2, 4, 6), false, ((mkRat (118663) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 9, 7, 8, true⟩, [57, 375, 386, 376, 29, 389], ⟨areaIndex (7, 8, 9), true, ((mkRat (221811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 1, 9, false⟩, [385, 372, 28, 26, 393, 21], ⟨areaIndex (1, 6, 9), false, ((mkRat (278141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 9), 6, 2, 4, true⟩, [385, 372, 28, 26, 383, 376], ⟨areaIndex (2, 4, 6), true, ((mkRat (39871) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 9), 8, 1, 3, false⟩, [358, 395, 38, 36, 382, 355], ⟨areaIndex (1, 3, 8), true, ((mkRat (188413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 1, 3, false⟩, [388, 395, 41, 375, 367, 382, 398], ⟨areaIndex (1, 3, 9), true, ((mkRat (297229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 8, 7), 9, 2, 4, true⟩, [388, 395, 41, 375, 383, 384], ⟨areaIndex (2, 4, 9), true, ((mkRat (266327) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [52, 399, 21], ⟨areaIndex (3, 7, 9), false, ((mkRat (250903) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [397, 26, 390], ⟨areaIndex (2, 4, 7), true, ((mkRat (430171) 500000))⟩⟩,
    ⟨.relation (.fan (2, 8, 9) 6), [27, 28, 392], ⟨areaIndex (2, 8, 9), true, ((mkRat (329943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 7, 9) 8), [401, 36, 38], ⟨areaIndex (7, 8, 9), false, ((mkRat (157903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 7, 9⟩), [402, 28, 400, 26, 394], ⟨areaIndex (2, 7, 9), true, ((mkRat (441503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 4, 7, 9⟩), [26, 391, 28, 390, 394], ⟨areaIndex (6, 7, 9), true, ((mkRat (286759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 4, 6, 7⟩), [391, 21, 20, 406, 396], ⟨areaIndex (4, 7, 9), true, ((mkRat (150647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 4, 7, 8⟩), [405, 41, 403, 407, 404], ⟨areaIndex (2, 4, 9), true, ((mkRat (143703) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [57, 408, 407], ⟨areaIndex (2, 7, 9), false, ((mkRat (23013) 50000))⟩⟩,
    ⟨.relation (.affine (2, 6, 7, 9)), [409, 28, 406], ⟨areaIndex (2, 6, 7), false, ((mkRat (80501) 1000000))⟩⟩]⟩, .interval 26 410⟩

def mmpm_node_rppmmmmmmpEndInput : Box := [((mkRat (418911) 1000000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))]

def mmpm_node_rppmmmmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm))))))))))

def mmpm_node_rppmmmmmmpEndSignData1 : List SignStep := (mmpm_node_rppmmmmmmpEnd.signs.drop 0).take 8
def mmpm_node_rppmmmmmmpEndFacts1 : List SFact := mmpm_node_rppmmmmmmpEndSignData1.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmpEndFacts0
theorem mmpm_node_rppmmmmmmpEndSigns1_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts0 mmpm_node_rppmmmmmmpEndSignData1 = some mmpm_node_rppmmmmmmpEndFacts1 := by
  decide +kernel

def mmpm_node_rppmmmmmmpEndSignData2 : List SignStep := (mmpm_node_rppmmmmmmpEnd.signs.drop 8).take 8
def mmpm_node_rppmmmmmmpEndFacts2 : List SFact := mmpm_node_rppmmmmmmpEndSignData2.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmpEndFacts1
theorem mmpm_node_rppmmmmmmpEndSigns2_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts1 mmpm_node_rppmmmmmmpEndSignData2 = some mmpm_node_rppmmmmmmpEndFacts2 := by
  decide +kernel

def mmpm_node_rppmmmmmmpEndSignData3 : List SignStep := (mmpm_node_rppmmmmmmpEnd.signs.drop 16).take 8
def mmpm_node_rppmmmmmmpEndFacts3 : List SFact := mmpm_node_rppmmmmmmpEndSignData3.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmpEndFacts2
theorem mmpm_node_rppmmmmmmpEndSigns3_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts2 mmpm_node_rppmmmmmmpEndSignData3 = some mmpm_node_rppmmmmmmpEndFacts3 := by
  decide +kernel

def mmpm_node_rppmmmmmmpEndSignData4 : List SignStep := (mmpm_node_rppmmmmmmpEnd.signs.drop 24).take 6
def mmpm_node_rppmmmmmmpEndFacts4 : List SFact := mmpm_node_rppmmmmmmpEndSignData4.reverse.flatMap SignStep.facts ++ mmpm_node_rppmmmmmmpEndFacts3
theorem mmpm_node_rppmmmmmmpEndSigns4_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts3 mmpm_node_rppmmmmmmpEndSignData4 = some mmpm_node_rppmmmmmmpEndFacts4 := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSigns_checked :
    replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts0 mmpm_node_rppmmmmmmpEnd.signs = some mmpm_node_rppmmmmmmpEndFacts4 := by
  let chunks := mmpm_node_rppmmmmmmpEndSignData1 ++ (mmpm_node_rppmmmmmmpEndSignData2 ++ (mmpm_node_rppmmmmmmpEndSignData3 ++ (mmpm_node_rppmmmmmmpEndSignData4)))
  have hSteps : chunks = mmpm_node_rppmmmmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts0 steps = some mmpm_node_rppmmmmmmpEndFacts4)
    hSteps (replaySigns_compose mmpm_node_rppmmmmmmpEndSigns1_checked (replaySigns_compose mmpm_node_rppmmmmmmpEndSigns2_checked (replaySigns_compose mmpm_node_rppmmmmmmpEndSigns3_checked (mmpm_node_rppmmmmmmpEndSigns4_checked))))

theorem mmpm_node_rppmmmmmmpEndSeeds0_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds1_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds2_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds3_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds4_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds5_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds6_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds7_checked :
    (listSlice mmpm_node_rppmmmmmmpEnd.area.seeds (56,7)).all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndSeeds_checked : mmpm_node_rppmmmmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmpEndSeeds0_checked, mmpm_node_rppmmmmmmpEndSeeds1_checked, mmpm_node_rppmmmmmmpEndSeeds2_checked, mmpm_node_rppmmmmmmpEndSeeds3_checked, mmpm_node_rppmmmmmmpEndSeeds4_checked, mmpm_node_rppmmmmmmpEndSeeds5_checked, mmpm_node_rppmmmmmmpEndSeeds6_checked, mmpm_node_rppmmmmmmpEndSeeds7_checked]

def mmpm_node_rppmmmmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (418911) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (368508885213) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (410277) 1000000))⟩,
    ⟨27, true, ((mkRat (90314686287) 250000000000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (64797918549) 250000000000))⟩,
    ⟨34, true, ((mkRat (237376797059) 250000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (657679) 1000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (3201354099) 25000000000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (31062932601) 200000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (279) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (228639) 250000))⟩,
    ⟨23, false, ((mkRat (24488799911) 125000000000))⟩,
    ⟨34, false, ((mkRat (197804272609) 200000000000))⟩,
    ⟨37, false, ((mkRat (181005004981) 200000000000))⟩,
    ⟨39, false, ((mkRat (167420776289) 200000000000))⟩,
    ⟨47, false, ((mkRat (227615539003) 250000000000))⟩,
    ⟨48, false, ((mkRat (85542908763) 100000000000))⟩,
    ⟨123, false, ((mkRat (126529703829) 200000000000))⟩,
    ⟨127, false, ((mkRat (30879835231) 31250000000))⟩,
    ⟨137, false, ((mkRat (178407) 200000))⟩,
    ⟨178, false, ((mkRat (148645594389) 250000000000))⟩,
    ⟨234, false, ((mkRat (65990901819) 100000000000))⟩,
    ⟨237, false, ((mkRat (53904358121) 100000000000))⟩,
    ⟨239, false, ((mkRat (130369139059) 250000000000))⟩,
    ⟨247, false, ((mkRat (898313) 1000000))⟩,
    ⟨248, false, ((mkRat (69532153193) 100000000000))⟩,
    ⟨289, false, ((mkRat (217195271277) 500000000000))⟩,
    ⟨347, false, ((mkRat (160265327391) 200000000000))⟩,
    ⟨379, false, ((mkRat (107057223711) 200000000000))⟩,
    ⟨478, false, ((mkRat (54212291237) 100000000000))⟩,
    ⟨249, false, ((mkRat (526313) 1000000))⟩,
    ⟨789, false, ((mkRat (349287) 1000000))⟩,
    ⟨26, true, ((mkRat (115223) 1000000))⟩,
    ⟨234, true, ((mkRat (91007) 250000))⟩,
    ⟨346, true, ((mkRat (120931) 1000000))⟩,
    ⟨139, true, ((mkRat (6731) 50000))⟩,
    ⟨138, true, ((mkRat (143963) 1000000))⟩,
    ⟨348, true, ((mkRat (34183) 250000))⟩,
    ⟨134, true, ((mkRat (167877) 1000000))⟩,
    ⟨249, true, ((mkRat (41729) 250000))⟩,
    ⟨78, true, ((mkRat (182061) 1000000))⟩,
    ⟨479, true, ((mkRat (101441) 1000000))⟩,
    ⟨238, true, ((mkRat (99047) 1000000))⟩,
    ⟨789, true, ((mkRat (103073) 1000000))⟩,
    ⟨246, true, ((mkRat (134363) 1000000))⟩,
    ⟨248, true, ((mkRat (191213) 500000))⟩,
    ⟨139, true, ((mkRat (17791) 100000))⟩,
    ⟨249, true, ((mkRat (42401) 200000))⟩,
    ⟨349, true, ((mkRat (144483) 1000000))⟩,
    ⟨67, true, ((mkRat (182879) 1000000))⟩,
    ⟨126, true, ((mkRat (83821) 500000))⟩,
    ⟨246, true, ((mkRat (163301) 1000000))⟩,
    ⟨139, true, ((mkRat (38529) 200000))⟩,
    ⟨679, true, ((mkRat (84647) 500000))⟩,
    ⟨168, true, ((mkRat (15223) 100000))⟩,
    ⟨468, true, ((mkRat (59117) 250000))⟩,
    ⟨189, true, ((mkRat (4617) 40000))⟩,
    ⟨24, false, ((mkRat (102613) 125000))⟩,
    ⟨27, false, ((mkRat (51371) 62500))⟩,
    ⟨27, true, ((mkRat (195551) 500000))⟩,
    ⟨28, true, ((mkRat (301223) 1000000))⟩,
    ⟨47, true, ((mkRat (369241) 500000))⟩,
    ⟨37, true, ((mkRat (146609) 200000))⟩,
    ⟨49, true, ((mkRat (128443) 500000))⟩,
    ⟨128, true, ((mkRat (51609) 125000))⟩,
    ⟨178, true, ((mkRat (155749) 500000))⟩,
    ⟨237, true, ((mkRat (285047) 1000000))⟩,
    ⟨248, true, ((mkRat (492769) 1000000))⟩,
    ⟨279, true, ((mkRat (177647) 500000))⟩,
    ⟨379, true, ((mkRat (289073) 1000000))⟩,
    ⟨478, true, ((mkRat (148757) 500000))⟩,
    ⟨129, true, ((mkRat (59389) 250000))⟩,
    ⟨789, true, ((mkRat (7547) 62500))⟩,
    ⟨39, false, ((mkRat (16343) 20000))⟩,
    ⟨479, true, ((mkRat (102491) 1000000))⟩,
    ⟨369, true, ((mkRat (129107) 1000000))⟩,
    ⟨689, true, ((mkRat (25417) 200000))⟩,
    ⟨28, false, ((mkRat (572123) 1000000))⟩,
    ⟨46, true, ((mkRat (26149) 62500))⟩,
    ⟨49, false, ((mkRat (270073) 500000))⟩,
    ⟨249, false, ((mkRat (27533) 62500))⟩,
    ⟨789, true, ((mkRat (128281) 1000000))⟩,
    ⟨468, false, ((mkRat (94421) 250000))⟩,
    ⟨138, true, ((mkRat (38511) 250000))⟩,
    ⟨348, true, ((mkRat (145677) 1000000))⟩,
    ⟨29, true, ((mkRat (171223) 500000))⟩,
    ⟨129, true, ((mkRat (278987) 1000000))⟩,
    ⟨139, true, ((mkRat (49989) 200000))⟩,
    ⟨279, false, ((mkRat (556797) 1000000))⟩,
    ⟨349, true, ((mkRat (29319) 200000))⟩,
    ⟨369, true, ((mkRat (131517) 1000000))⟩,
    ⟨127, true, ((mkRat (727281) 1000000))⟩,
    ⟨239, true, ((mkRat (317517) 1000000))⟩,
    ⟨679, false, ((mkRat (370797) 1000000))⟩,
    ⟨289, true, ((mkRat (62617) 200000))⟩,
    ⟨379, true, ((mkRat (314281) 1000000))⟩,
    ⟨234, true, ((mkRat (38563) 100000))⟩,
    ⟨348, true, ((mkRat (31623) 200000))⟩,
    ⟨346, true, ((mkRat (6243) 50000))⟩,
    ⟨138, true, ((mkRat (163999) 1000000))⟩,
    ⟨134, true, ((mkRat (94361) 500000))⟩,
    ⟨349, true, ((mkRat (150709) 1000000))⟩,
    ⟨148, true, ((mkRat (65531) 500000))⟩,
    ⟨26, true, ((mkRat (2238) 15625))⟩,
    ⟨236, true, ((mkRat (51481) 500000))⟩,
    ⟨479, true, ((mkRat (105119) 1000000))⟩,
    ⟨238, true, ((mkRat (111657) 1000000))⟩,
    ⟨789, true, ((mkRat (74857) 500000))⟩,
    ⟨679, true, ((mkRat (190989) 1000000))⟩,
    ⟨249, true, ((mkRat (239801) 1000000))⟩,
    ⟨126, true, ((mkRat (2842) 15625))⟩,
    ⟨246, true, ((mkRat (83489) 500000))⟩,
    ⟨189, true, ((mkRat (68379) 500000))⟩,
    ⟨129, true, ((mkRat (295191) 1000000))⟩,
    ⟨27, true, ((mkRat (113439) 250000))⟩,
    ⟨468, true, ((mkRat (61193) 250000))⟩,
    ⟨24, false, ((mkRat (399651) 500000))⟩,
    ⟨27, false, ((mkRat (815889) 1000000))⟩,
    ⟨28, true, ((mkRat (20577) 62500))⟩,
    ⟨49, true, ((mkRat (141533) 500000))⟩,
    ⟨178, true, ((mkRat (23717) 62500))⟩,
    ⟨239, true, ((mkRat (327479) 1000000))⟩,
    ⟨237, true, ((mkRat (297657) 1000000))⟩,
    ⟨248, true, ((mkRat (2019) 4000))⟩,
    ⟨247, true, ((mkRat (350107) 500000))⟩,
    ⟨279, true, ((mkRat (376989) 1000000))⟩,
    ⟨379, true, ((mkRat (167857) 500000))⟩,
    ⟨478, true, ((mkRat (347833) 1000000))⟩,
    ⟨467, true, ((mkRat (234307) 500000))⟩,
    ⟨129, false, ((mkRat (259083) 500000))⟩,
    ⟨789, true, ((mkRat (38381) 250000))⟩,
    ⟨39, false, ((mkRat (408269) 500000))⟩,
    ⟨479, true, ((mkRat (107353) 1000000))⟩,
    ⟨369, true, ((mkRat (135781) 1000000))⟩,
    ⟨689, true, ((mkRat (134641) 1000000))⟩,
    ⟨36, true, ((mkRat (19069) 200000))⟩,
    ⟨49, false, ((mkRat (515091) 1000000))⟩,
    ⟨249, false, ((mkRat (413971) 1000000))⟩,
    ⟨279, false, ((mkRat (551159) 1000000))⟩,
    ⟨789, true, ((mkRat (78543) 500000))⟩,
    ⟨236, true, ((mkRat (52741) 500000))⟩,
    ⟨26, true, ((mkRat (143801) 1000000))⟩,
    ⟨28, false, ((mkRat (544849) 1000000))⟩,
    ⟨29, true, ((mkRat (374077) 1000000))⟩,
    ⟨139, true, ((mkRat (262083) 1000000))⟩,
    ⟨279, false, ((mkRat (547907) 1000000))⟩,
    ⟨28, true, ((mkRat (329801) 1000000))⟩,
    ⟨38, true, ((mkRat (56269) 200000))⟩,
    ⟨123, true, ((mkRat (38037) 100000))⟩,
    ⟨127, true, ((mkRat (38259) 50000))⟩,
    ⟨239, true, ((mkRat (334263) 1000000))⟩,
    ⟨289, true, ((mkRat (320641) 1000000))⟩,
    ⟨379, true, ((mkRat (171543) 500000))⟩,
    ⟨26, true, ((mkRat (30139) 200000))⟩,
    ⟨236, true, ((mkRat (5363) 50000))⟩,
    ⟨234, true, ((mkRat (405861) 1000000))⟩,
    ⟨348, true, ((mkRat (20009) 125000))⟩,
    ⟨346, true, ((mkRat (131379) 1000000))⟩,
    ⟨138, true, ((mkRat (41527) 250000))⟩,
    ⟨134, true, ((mkRat (49661) 250000))⟩,
    ⟨349, true, ((mkRat (39049) 250000))⟩,
    ⟨148, true, ((mkRat (142161) 1000000))⟩,
    ⟨238, true, ((mkRat (1782) 15625))⟩,
    ⟨479, true, ((mkRat (1107) 10000))⟩,
    ⟨789, true, ((mkRat (85217) 500000))⟩,
    ⟨679, true, ((mkRat (97981) 500000))⟩,
    ⟨249, true, ((mkRat (15549) 62500))⟩,
    ⟨246, true, ((mkRat (87077) 500000))⟩,
    ⟨189, true, ((mkRat (18563) 125000))⟩,
    ⟨129, true, ((mkRat (316711) 1000000))⟩,
    ⟨12, false, ((mkRat (730097) 1000000))⟩,
    ⟨24, false, ((mkRat (779071) 1000000))⟩,
    ⟨27, false, ((mkRat (803279) 1000000))⟩,
    ⟨49, true, ((mkRat (57833) 200000))⟩,
    ⟨127, true, ((mkRat (7867) 10000))⟩,
    ⟨137, true, ((mkRat (698169) 1000000))⟩,
    ⟨178, true, ((mkRat (205969) 500000))⟩,
    ⟨239, true, ((mkRat (336041) 1000000))⟩,
    ⟨237, true, ((mkRat (18753) 62500))⟩,
    ⟨248, true, ((mkRat (255963) 500000))⟩,
    ⟨247, true, ((mkRat (736473) 1000000))⟩,
    ⟨279, false, ((mkRat (538829) 1000000))⟩,
    ⟨279, true, ((mkRat (190981) 500000))⟩,
    ⟨379, false, ((mkRat (534431) 1000000))⟩,
    ⟨379, true, ((mkRat (178217) 500000))⟩,
    ⟨478, true, ((mkRat (187067) 500000))⟩,
    ⟨467, true, ((mkRat (498171) 1000000))⟩,
    ⟨129, false, ((mkRat (513193) 1000000))⟩,
    ⟨28, false, ((mkRat (51517) 100000))⟩,
    ⟨248, false, ((mkRat (136243) 200000))⟩,
    ⟨39, false, ((mkRat (102051) 125000))⟩,
    ⟨369, true, ((mkRat (27891) 200000))⟩,
    ⟨689, true, ((mkRat (1729) 12500))⟩,
    ⟨46, true, ((mkRat (219659) 500000))⟩,
    ⟨36, true, ((mkRat (51383) 500000))⟩,
    ⟨49, false, ((mkRat (507143) 1000000))⟩,
    ⟨249, false, ((mkRat (405651) 1000000))⟩,
    ⟨789, true, ((mkRat (170541) 1000000))⟩,
    ⟨126, true, ((mkRat (47611) 250000))⟩,
    ⟨236, true, ((mkRat (54893) 500000))⟩,
    ⟨468, false, ((mkRat (365439) 1000000))⟩,
    ⟨138, true, ((mkRat (1671) 10000))⟩,
    ⟨139, true, ((mkRat (134063) 500000))⟩,
    ⟨39, true, ((mkRat (606263) 1000000))⟩,
    ⟨38, true, ((mkRat (144383) 500000))⟩,
    ⟨123, true, ((mkRat (39323) 100000))⟩,
    ⟨127, true, ((mkRat (791673) 1000000))⟩,
    ⟨137, true, ((mkRat (17939) 25000))⟩,
    ⟨379, false, ((mkRat (530909) 1000000))⟩,
    ⟨239, true, ((mkRat (342241) 1000000))⟩,
    ⟨247, true, ((mkRat (30613) 40000))⟩,
    ⟨289, true, ((mkRat (2027) 6250))⟩,
    ⟨379, true, ((mkRat (356541) 1000000))⟩,
    ⟨236, true, ((mkRat (13857) 125000))⟩,
    ⟨246, true, ((mkRat (175031) 1000000))⟩,
    ⟨234, true, ((mkRat (415829) 1000000))⟩,
    ⟨348, true, ((mkRat (10213) 62500))⟩,
    ⟨346, true, ((mkRat (134483) 1000000))⟩,
    ⟨138, true, ((mkRat (172663) 1000000))⟩,
    ⟨134, true, ((mkRat (50691) 250000))⟩,
    ⟨349, true, ((mkRat (31693) 200000))⟩,
    ⟨148, true, ((mkRat (73361) 500000))⟩,
    ⟨26, true, ((mkRat (19543) 125000))⟩,
    ⟨238, true, ((mkRat (28963) 250000))⟩,
    ⟨479, true, ((mkRat (57151) 500000))⟩,
    ⟨789, true, ((mkRat (89477) 500000))⟩,
    ⟨679, true, ((mkRat (40209) 200000))⟩,
    ⟨249, true, ((mkRat (127313) 500000))⟩,
    ⟨246, true, ((mkRat (44443) 250000))⟩,
    ⟨189, true, ((mkRat (153973) 1000000))⟩,
    ⟨129, true, ((mkRat (65401) 200000))⟩,
    ⟨12, false, ((mkRat (717237) 1000000))⟩,
    ⟨24, false, ((mkRat (769103) 1000000))⟩,
    ⟨27, false, ((mkRat (100111) 125000))⟩,
    ⟨49, true, ((mkRat (72891) 250000))⟩,
    ⟨127, true, ((mkRat (801967) 1000000))⟩,
    ⟨137, true, ((mkRat (717667) 1000000))⟩,
    ⟨178, true, ((mkRat (425927) 1000000))⟩,
    ⟨239, true, ((mkRat (343311) 1000000))⟩,
    ⟨237, true, ((mkRat (75463) 250000))⟩,
    ⟨247, true, ((mkRat (768943) 1000000))⟩,
    ⟨279, false, ((mkRat (105877) 200000))⟩,
    ⟨279, true, ((mkRat (77409) 200000))⟩,
    ⟨379, false, ((mkRat (6607) 12500))⟩,
    ⟨379, true, ((mkRat (182477) 500000))⟩,
    ⟨478, true, ((mkRat (24141) 62500))⟩,
    ⟨467, true, ((mkRat (129731) 250000))⟩,
    ⟨469, true, ((mkRat (79011) 500000))⟩,
    ⟨129, false, ((mkRat (50811) 100000))⟩,
    ⟨28, false, ((mkRat (62913) 125000))⟩,
    ⟨248, false, ((mkRat (169369) 250000))⟩,
    ⟨39, false, ((mkRat (102043) 125000))⟩,
    ⟨369, true, ((mkRat (70583) 500000))⟩,
    ⟨689, true, ((mkRat (7007) 50000))⟩,
    ⟨46, true, ((mkRat (441037) 1000000))⟩,
    ⟨246, false, ((mkRat (286389) 1000000))⟩,
    ⟨678, true, ((mkRat (9371) 100000))⟩,
    ⟨49, false, ((mkRat (125049) 250000))⟩,
    ⟨249, false, ((mkRat (198483) 500000))⟩,
    ⟨36, true, ((mkRat (54103) 500000))⟩,
    ⟨126, true, ((mkRat (49583) 250000))⟩,
    ⟨236, true, ((mkRat (113339) 1000000))⟩,
    ⟨246, true, ((mkRat (22477) 125000))⟩,
    ⟨468, false, ((mkRat (355251) 1000000))⟩,
    ⟨138, true, ((mkRat (3469) 20000))⟩,
    ⟨139, true, ((mkRat (55297) 200000))⟩,
    ⟨39, true, ((mkRat (122193) 200000))⟩,
    ⟨38, true, ((mkRat (147103) 500000))⟩,
    ⟨123, true, ((mkRat (404671) 1000000))⟩,
    ⟨127, true, ((mkRat (16141) 20000))⟩,
    ⟨137, true, ((mkRat (734439) 1000000))⟩,
    ⟨379, false, ((mkRat (10451) 20000))⟩,
    ⟨234, true, ((mkRat (213819) 500000))⟩,
    ⟨239, true, ((mkRat (69501) 200000))⟩,
    ⟨247, true, ((mkRat (39587) 50000))⟩,
    ⟨248, true, ((mkRat (129397) 250000))⟩,
    ⟨289, true, ((mkRat (16307) 50000))⟩,
    ⟨367, true, ((mkRat (27971) 100000))⟩,
    ⟨236, true, ((mkRat (28519) 250000))⟩,
    ⟨246, true, ((mkRat (9191) 50000))⟩,
    ⟨348, true, ((mkRat (1033) 6250))⟩,
    ⟨346, true, ((mkRat (135933) 1000000))⟩,
    ⟨138, true, ((mkRat (179917) 1000000))⟩,
    ⟨134, true, ((mkRat (103001) 500000))⟩,
    ⟨349, true, ((mkRat (159561) 1000000))⟩,
    ⟨148, true, ((mkRat (151259) 1000000))⟩,
    ⟨26, true, ((mkRat (163579) 1000000))⟩,
    ⟨679, true, ((mkRat (109913) 500000))⟩,
    ⟨479, true, ((mkRat (23489) 200000))⟩,
    ⟨249, true, ((mkRat (258201) 1000000))⟩,
    ⟨789, true, ((mkRat (24221) 125000))⟩,
    ⟨189, true, ((mkRat (3167) 20000))⟩,
    ⟨129, true, ((mkRat (335229) 1000000))⟩,
    ⟨468, true, ((mkRat (245517) 1000000))⟩,
    ⟨12, false, ((mkRat (176449) 250000))⟩,
    ⟨24, false, ((mkRat (378647) 500000))⟩,
    ⟨27, false, ((mkRat (199771) 250000))⟩,
    ⟨49, true, ((mkRat (73181) 250000))⟩,
    ⟨178, true, ((mkRat (222559) 500000))⟩,
    ⟨247, true, ((mkRat (24867) 31250))⟩,
    ⟨279, false, ((mkRat (522667) 1000000))⟩,
    ⟨279, true, ((mkRat (202913) 500000))⟩,
    ⟨679, false, ((mkRat (336667) 1000000))⟩,
    ⟨379, true, ((mkRat (47471) 125000))⟩,
    ⟨478, true, ((mkRat (404213) 1000000))⟩,
    ⟨467, true, ((mkRat (21533) 40000))⟩,
    ⟨469, true, ((mkRat (16043) 100000))⟩,
    ⟨129, false, ((mkRat (489329) 1000000))⟩,
    ⟨28, false, ((mkRat (24419) 50000))⟩,
    ⟨248, false, ((mkRat (672347) 1000000))⟩,
    ⟨39, false, ((mkRat (408127) 500000))⟩,
    ⟨369, true, ((mkRat (35681) 250000))⟩,
    ⟨689, true, ((mkRat (141023) 1000000))⟩,
    ⟨46, true, ((mkRat (442027) 1000000))⟩,
    ⟨246, false, ((mkRat (66747) 250000))⟩,
    ⟨49, false, ((mkRat (479123) 1000000))⟩,
    ⟨249, false, ((mkRat (187521) 500000))⟩,
    ⟨789, true, ((mkRat (194767) 1000000))⟩,
    ⟨36, true, ((mkRat (14119) 125000))⟩,
    ⟨246, true, ((mkRat (46883) 250000))⟩,
    ⟨468, false, ((mkRat (34461) 100000))⟩,
    ⟨178, false, ((mkRat (23749) 40000))⟩,
    ⟨139, true, ((mkRat (56883) 200000))⟩,
    ⟨38, true, ((mkRat (37369) 125000))⟩,
    ⟨127, true, ((mkRat (166811) 200000))⟩,
    ⟨379, false, ((mkRat (25731) 50000))⟩,
    ⟨247, true, ((mkRat (818857) 1000000))⟩,
    ⟨248, true, ((mkRat (526049) 1000000))⟩,
    ⟨289, true, ((mkRat (327023) 1000000))⟩,
    ⟨379, true, ((mkRat (380767) 1000000))⟩,
    ⟨478, true, ((mkRat (101303) 250000))⟩,
    ⟨246, true, ((mkRat (47911) 250000))⟩,
    ⟨348, true, ((mkRat (166621) 1000000))⟩,
    ⟨124, true, ((mkRat (64877) 500000))⟩,
    ⟨134, true, ((mkRat (8611) 40000))⟩,
    ⟨349, true, ((mkRat (40061) 250000))⟩,
    ⟨148, true, ((mkRat (8131) 50000))⟩,
    ⟨26, true, ((mkRat (2672) 15625))⟩,
    ⟨246, true, ((mkRat (96511) 500000))⟩,
    ⟨679, true, ((mkRat (243397) 1000000))⟩,
    ⟨689, true, ((mkRat (141403) 1000000))⟩,
    ⟨678, true, ((mkRat (97681) 1000000))⟩,
    ⟨479, true, ((mkRat (63101) 500000))⟩,
    ⟨249, true, ((mkRat (66067) 250000))⟩,
    ⟨789, true, ((mkRat (108751) 500000))⟩,
    ⟨129, true, ((mkRat (177529) 500000))⟩,
    ⟨468, true, ((mkRat (249683) 1000000))⟩,
    ⟨89, true, ((mkRat (53563) 125000))⟩,
    ⟨49, true, ((mkRat (293497) 1000000))⟩,
    ⟨137, true, ((mkRat (379091) 500000))⟩,
    ⟨247, true, ((mkRat (824347) 1000000))⟩,
    ⟨248, true, ((mkRat (107141) 200000))⟩,
    ⟨279, false, ((mkRat (507843) 1000000))⟩,
    ⟨279, true, ((mkRat (429397) 1000000))⟩,
    ⟨289, true, ((mkRat (327403) 1000000))⟩,
    ⟨478, false, ((mkRat (270853) 500000))⟩,
    ⟨478, true, ((mkRat (13647) 31250))⟩,
    ⟨467, true, ((mkRat (567987) 1000000))⟩,
    ⟨469, true, ((mkRat (163793) 1000000))⟩,
    ⟨689, true, ((mkRat (143943) 1000000))⟩,
    ⟨129, false, ((mkRat (232879) 500000))⟩,
    ⟨246, false, ((mkRat (118663) 500000))⟩,
    ⟨789, true, ((mkRat (221811) 1000000))⟩,
    ⟨169, false, ((mkRat (278141) 1000000))⟩,
    ⟨246, true, ((mkRat (39871) 200000))⟩,
    ⟨138, true, ((mkRat (188413) 1000000))⟩,
    ⟨139, true, ((mkRat (297229) 1000000))⟩,
    ⟨249, true, ((mkRat (266327) 1000000))⟩,
    ⟨379, false, ((mkRat (250903) 500000))⟩,
    ⟨247, true, ((mkRat (430171) 500000))⟩,
    ⟨289, true, ((mkRat (329943) 1000000))⟩,
    ⟨789, false, ((mkRat (157903) 500000))⟩,
    ⟨279, true, ((mkRat (441503) 1000000))⟩,
    ⟨679, true, ((mkRat (286759) 1000000))⟩,
    ⟨479, true, ((mkRat (150647) 1000000))⟩,
    ⟨249, true, ((mkRat (143703) 500000))⟩,
    ⟨279, false, ((mkRat (23013) 50000))⟩,
    ⟨267, false, ((mkRat (80501) 1000000))⟩]
theorem mmpm_node_rppmmmmmmpEndRecords_eq : mmpm_node_rppmmmmmmpEndRecords = mmpm_node_rppmmmmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmpm_node_rppmmmmmmpEndArea0_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea1_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea2_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea3_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea4_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea5_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea6_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea7_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea8_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea9_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea10_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea11_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea12_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea13_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea14_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea15_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea16_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea17_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea18_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea19_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea20_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea21_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea22_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea23_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea24_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea25_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea26_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea27_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea28_checked :
    mmpm_node_rppmmmmmmpEnd.area.checkSlice .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 mmpm_node_rppmmmmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem mmpm_node_rppmmmmmmpEndArea_checked :
    mmpm_node_rppmmmmmmpEnd.area.check .mmpm mmpm_node_rppmmmmmmpEndInput mmpm_node_rppmmmmmmpEndFacts4 = true := by
  apply AreaStage.check_of_slices mmpm_node_rppmmmmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12)] mmpm_node_rppmmmmmmpEndRecords_eq (by decide +kernel) mmpm_node_rppmmmmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmpm_node_rppmmmmmmpEndArea0_checked, mmpm_node_rppmmmmmmpEndArea1_checked, mmpm_node_rppmmmmmmpEndArea2_checked, mmpm_node_rppmmmmmmpEndArea3_checked, mmpm_node_rppmmmmmmpEndArea4_checked, mmpm_node_rppmmmmmmpEndArea5_checked, mmpm_node_rppmmmmmmpEndArea6_checked, mmpm_node_rppmmmmmmpEndArea7_checked, mmpm_node_rppmmmmmmpEndArea8_checked, mmpm_node_rppmmmmmmpEndArea9_checked, mmpm_node_rppmmmmmmpEndArea10_checked, mmpm_node_rppmmmmmmpEndArea11_checked, mmpm_node_rppmmmmmmpEndArea12_checked, mmpm_node_rppmmmmmmpEndArea13_checked, mmpm_node_rppmmmmmmpEndArea14_checked, mmpm_node_rppmmmmmmpEndArea15_checked, mmpm_node_rppmmmmmmpEndArea16_checked, mmpm_node_rppmmmmmmpEndArea17_checked, mmpm_node_rppmmmmmmpEndArea18_checked, mmpm_node_rppmmmmmmpEndArea19_checked, mmpm_node_rppmmmmmmpEndArea20_checked, mmpm_node_rppmmmmmmpEndArea21_checked, mmpm_node_rppmmmmmmpEndArea22_checked, mmpm_node_rppmmmmmmpEndArea23_checked, mmpm_node_rppmmmmmmpEndArea24_checked, mmpm_node_rppmmmmmmpEndArea25_checked, mmpm_node_rppmmmmmmpEndArea26_checked, mmpm_node_rppmmmmmmpEndArea27_checked, mmpm_node_rppmmmmmmpEndArea28_checked]

theorem mmpm_node_rppmmmmmmpEnd_checked : mmpm_node_rppmmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))) = true := by
  apply AreaLeaf.check_of_parts mmpm_node_rppmmmmmmpEndSigns_checked mmpm_node_rppmmmmmmpEndArea_checked
  rw [← mmpm_node_rppmmmmmmpEndRecords_eq]
  decide +kernel

def mmpm_node_rppmmmmmmp : Branch :=
  .area mmpm_node_rppmmmmmmpEnd

theorem mmpm_node_rppmmmmmmp_checked : mmpm_node_rppmmmmmmp.check .mmpm [((mkRat (418911) 1000000), (mkRat (228639) 250000)), ((mkRat (410277) 1000000), (mkRat (107671) 125000)), ((mkRat (21593) 200000), (mkRat (227441) 1000000)), ((mkRat (101687) 1000000), (mkRat (55501) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (170071) 500000), (mkRat (19413) 25000)), ((mkRat (129723) 1000000), (mkRat (264323) 500000)), ((mkRat (879683) 1000000), 1), ((mkRat (220131) 250000), 1), ((mkRat (126117) 200000), (mkRat (895749) 1000000)), ((mkRat (39651) 100000), (mkRat (680027) 1000000)), ((mkRat (399927) 1000000), (mkRat (687233) 1000000)), ((mkRat (157937) 250000), (mkRat (440141) 500000))] (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))) = true := by
  change mmpm_node_rppmmmmmmpEnd.check .mmpm mmpm_node_rppmmmmmmpEndInput (Bracket.fact (2, 6, 9) true :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 8) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) true :: (initial .mmpm)))))))))) = true
  rw [mmpm_node_rppmmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
