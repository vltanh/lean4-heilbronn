module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (1, 4, 8) 9), [38, 28, 17], ⟨areaIndex (1, 4, 9), false, ((mkRat (13503) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 7, 9, 30], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [14, 2, 16, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (213109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 1, 12, 6, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 8, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 16, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (385893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 16, 6, 35], ⟨areaIndex (0, 4, 8), true, ((mkRat (440343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [26, 2, 16, 9, 34], ⟨areaIndex (1, 4, 7), true, ((mkRat (217) 800))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [46, 48, 26, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (175413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [46, 10, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [51, 16, 28, 47, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (10773) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 6⟩), [46, 11, 23, 9, 30], ⟨areaIndex (4, 6, 7), true, ((mkRat (17757) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [24, 9, 26, 8, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (74557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [24, 49, 26, 13, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (112029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [26, 17, 28, 55, 38], ⟨areaIndex (7, 8, 9), true, ((mkRat (12823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [51, 17, 28, 15, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (34421) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [26, 45, 24, 43, 50, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (389) 1600))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [47, 11, 21, 3, 12, 9, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (9387) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [53, 1, 11, 47, 9, 12, 36], ⟨areaIndex (0, 4, 6), true, ((mkRat (301659) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [26, 45, 54, 21, 48, 23, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (62789) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 6 7), [60, 24, 11, 50, 9, 61, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (14833) 100000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 62, 47, 11, 2, 23, 29], ⟨areaIndex (1, 6, 7), true, ((mkRat (53237) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 25, 47, 58, 2, 61, 29], ⟨areaIndex (1, 6, 8), true, ((mkRat (222219) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 57, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (210999) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 56, 46, 65, 8, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (82247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [51, 6, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (377569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [61, 45, 58], ⟨areaIndex (0, 3, 8), true, ((mkRat (35017) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 67, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (538983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 12, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (16827) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 12, 63], ⟨areaIndex (1, 3, 7), true, ((mkRat (146237) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [61, 12, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (440797) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 52, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (29373) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [51, 66, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (47289) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 56], ⟨areaIndex (4, 7, 8), true, ((mkRat (36073) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 21, 60, 45, 69, 75], ⟨areaIndex (3, 6, 8), true, ((mkRat (62919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 60, 45, 54, 24, 76], ⟨areaIndex (6, 7, 8), true, ((mkRat (75063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 7, true⟩, [30, 23, 11, 45, 3, 72], ⟨areaIndex (1, 6, 7), true, ((mkRat (26709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 23, 11, 45, 44, 73, 55], ⟨areaIndex (1, 6, 8), true, ((mkRat (6421) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 23, 11, 45, 70, 75, 76], ⟨areaIndex (4, 6, 8), true, ((mkRat (348023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 65, 67, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (66933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [34, 28, 65, 67, 69, 75], ⟨areaIndex (3, 8, 9), true, ((mkRat (87719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 65, 67, 54, 76], ⟨areaIndex (7, 8, 9), true, ((mkRat (58927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [35, 21, 59, 12, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (36509) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [35, 21, 59, 12, 2, 29], ⟨areaIndex (0, 4, 6), false, ((mkRat (174361) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [38, 28, 17, 52, 2, 34], ⟨areaIndex (0, 4, 9), false, ((mkRat (13323) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 83, 51, 6, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (29643) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 83, 51, 71, 74], ⟨areaIndex (1, 4, 9), true, ((mkRat (28873) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 8, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 8) true .box), ((mkRat (59332811023) 62500000000))⟩, ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (80752424081) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 8), areaIndex (0, 3, 8), (mkRat (1156) 625)⟩, [6, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (14051) 25000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [6, 30], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [6, 87], ⟨areaIndex (0, 3, 9), true, ((mkRat (329823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 88, 65], ⟨areaIndex (0, 4, 8), true, ((mkRat (541143) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [23, 12, 79], ⟨areaIndex (1, 3, 7), true, ((mkRat (73209) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [77, 12, 80], ⟨areaIndex (1, 3, 8), true, ((mkRat (237839) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 89, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (75373) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [51, 83, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (48657) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 84], ⟨areaIndex (4, 7, 8), true, ((mkRat (151927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [90, 2, 93, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (69279) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [6, 11, 45, 91, 30], ⟨areaIndex (0, 4, 6), true, ((mkRat (408353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [97, 68, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (247599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [97, 2, 96, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (26741) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [101, 93, 98, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (216831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [101, 88, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (150937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [104, 93, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (262777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [104, 96, 28, 102, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (66017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [24, 91, 98, 68, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (38579) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [98, 65, 28, 107, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (16621) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [104, 65, 28, 92, 87], ⟨areaIndex (3, 8, 9), true, ((mkRat (109297) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [98, 45, 24, 100, 103, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (148387) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [102, 11, 21, 3, 12, 91, 30], ⟨areaIndex (1, 4, 6), true, ((mkRat (49677) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [98, 45, 107, 21, 93, 23, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (74243) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [68, 28, 24, 105, 90, 27, 82], ⟨areaIndex (0, 7, 8), true, ((mkRat (417663) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [94, 28, 24, 106, 95, 27, 82], ⟨areaIndex (1, 7, 8), true, ((mkRat (19551) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 78, 95, 11, 99, 23, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (138643) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 81, 102, 110, 2, 112, 29], ⟨areaIndex (1, 6, 8), true, ((mkRat (143237) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 109, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (222417) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 108, 101, 117, 68, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (222213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [104, 6, 32], ⟨areaIndex (0, 4, 9), true, ((mkRat (265103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [104, 6, 87], ⟨areaIndex (0, 3, 9), true, ((mkRat (671709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [112, 45, 110], ⟨areaIndex (0, 3, 8), true, ((mkRat (636829) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 119, 117], ⟨areaIndex (0, 4, 8), true, ((mkRat (14513) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 12, 111], ⟨areaIndex (1, 3, 4), true, ((mkRat (86877) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 12, 115], ⟨areaIndex (1, 3, 7), true, ((mkRat (324643) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [112, 12, 116], ⟨areaIndex (1, 3, 8), true, ((mkRat (13199) 25000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 106, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (159017) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [104, 118, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (9323) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 108], ⟨areaIndex (4, 7, 8), true, ((mkRat (39871) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 21, 100, 45, 121, 127], ⟨areaIndex (3, 6, 8), true, ((mkRat (150027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 100, 45, 113, 24, 128], ⟨areaIndex (6, 7, 8), true, ((mkRat (6689) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 23, 11, 45, 99, 125, 114], ⟨areaIndex (1, 6, 8), true, ((mkRat (333803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 23, 11, 45, 122, 127, 128], ⟨areaIndex (4, 6, 8), true, ((mkRat (97599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 117, 119, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (64481) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 117, 119, 113, 128], ⟨areaIndex (7, 8, 9), true, ((mkRat (145993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 118, 104, 6, 122], ⟨areaIndex (0, 4, 9), true, ((mkRat (271977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 118, 104, 123, 126], ⟨areaIndex (1, 4, 9), true, ((mkRat (136839) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [129, 45, 110], ⟨areaIndex (0, 3, 8), true, ((mkRat (63837) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 135, 117], ⟨areaIndex (0, 4, 8), true, ((mkRat (293697) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [129, 12, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (57683) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 136, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (322839) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 134], ⟨areaIndex (4, 7, 8), true, ((mkRat (331993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [137, 2, 138, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (151729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [6, 110, 45, 138, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (207307) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [127, 68, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (278181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [127, 2, 140, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (116063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [144, 138, 141, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (491309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [144, 138, 141, 6, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (36983) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [144, 135, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (168357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [148, 138, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (289423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [148, 140, 28, 145, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (150967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [24, 147, 141, 68, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (422039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [141, 117, 28, 151, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (150387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [148, 117, 28, 120, 87], ⟨areaIndex (3, 8, 9), true, ((mkRat (46871) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [141, 45, 24, 143, 146, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (321413) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [132, 1, 154, 145, 138, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (108363) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [141, 45, 151, 21, 138, 23, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (161917) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [68, 28, 24, 149, 137, 27, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (117669) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [124, 28, 24, 150, 139, 27, 133], ⟨areaIndex (1, 7, 8), true, ((mkRat (379479) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 130, 139, 11, 142, 23, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (39631) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 153, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (224641) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 152, 144, 160, 68, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (123403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [146, 6, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (686421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 149, 160], ⟨areaIndex (0, 4, 8), true, ((mkRat (75883) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 12, 159], ⟨areaIndex (1, 3, 7), true, ((mkRat (86131) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [156, 12, 131], ⟨areaIndex (1, 3, 8), true, ((mkRat (7359) 12500))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 150, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (336967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [148, 161, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (508163) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 152], ⟨areaIndex (4, 7, 8), true, ((mkRat (336387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 8, false⟩, [29, 21, 155, 45, 162, 167], ⟨areaIndex (3, 6, 8), true, ((mkRat (2544) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 155, 45, 157, 24, 168], ⟨areaIndex (6, 7, 8), true, ((mkRat (21947) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 23, 11, 45, 142, 165, 158], ⟨areaIndex (1, 6, 8), true, ((mkRat (190337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 23, 11, 45, 163, 167, 168], ⟨areaIndex (4, 6, 8), true, ((mkRat (103427) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 160, 149, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (256013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 160, 149, 157, 168], ⟨areaIndex (7, 8, 9), true, ((mkRat (19837) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 161, 148, 6, 163], ⟨areaIndex (0, 4, 9), true, ((mkRat (294549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 161, 148, 145, 166], ⟨areaIndex (1, 4, 9), true, ((mkRat (19331) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 175, 160], ⟨areaIndex (0, 4, 8), true, ((mkRat (61219) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [169, 12, 171], ⟨areaIndex (1, 3, 8), true, ((mkRat (63649) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 176, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (42581) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 174], ⟨areaIndex (4, 7, 8), true, ((mkRat (43087) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [162, 2, 177, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (318251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [6, 154, 45, 177, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (444199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 157, 68, 177, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (696013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [167, 68, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (294891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [167, 2, 179, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (491877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [184, 177, 180, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (52129) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [184, 175, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (179873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [187, 177, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (153399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [187, 179, 28, 185, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (165657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [180, 160, 28, 157, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (80589) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [180, 45, 24, 182, 186, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (169373) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [172, 1, 191, 185, 177, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (46831) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [11, 178, 170, 1, 157, 12, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (85971) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [180, 45, 157, 21, 177, 23, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (171441) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [68, 28, 24, 188, 183, 27, 173], ⟨areaIndex (0, 7, 8), true, ((mkRat (1567) 3125))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [164, 28, 24, 189, 178, 27, 173], ⟨areaIndex (1, 7, 8), true, ((mkRat (208271) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 170, 178, 11, 181, 23, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (42357) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 161, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (113199) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 190, 184, 198, 68, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (130853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [186, 6, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (358201) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 188, 198], ⟨areaIndex (0, 4, 8), true, ((mkRat (156549) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 12, 197], ⟨areaIndex (1, 3, 7), true, ((mkRat (88857) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [194, 12, 171], ⟨areaIndex (1, 3, 8), true, ((mkRat (129023) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 189, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (351657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [187, 199, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (534579) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 190], ⟨areaIndex (4, 7, 8), true, ((mkRat (173589) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 192, 45, 195, 24, 206], ⟨areaIndex (6, 7, 8), true, ((mkRat (90277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 23, 11, 45, 181, 203, 196], ⟨areaIndex (1, 6, 8), true, ((mkRat (205377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 23, 11, 45, 201, 205, 206], ⟨areaIndex (4, 6, 8), true, ((mkRat (428687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 198, 188, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (31813) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 198, 188, 195, 206], ⟨areaIndex (7, 8, 9), true, ((mkRat (20817) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 199, 187, 6, 201], ⟨areaIndex (0, 4, 9), true, ((mkRat (310697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 199, 187, 185, 204], ⟨areaIndex (1, 4, 9), true, ((mkRat (84361) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 212, 198], ⟨areaIndex (0, 4, 8), true, ((mkRat (126019) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [194, 12, 208], ⟨areaIndex (1, 3, 8), true, ((mkRat (135039) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 213, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (177361) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 211], ⟨areaIndex (4, 7, 8), true, ((mkRat (44067) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [200, 2, 214, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (32849) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [6, 193, 45, 214, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (47023) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 195, 68, 214, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (366461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [205, 68, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (305397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [221, 12, 21, 202, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (11657) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [205, 2, 216, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (51287) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [221, 214, 217, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (13529) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [221, 212, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (94063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [225, 214, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (39979) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [225, 216, 28, 223, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (177129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [217, 198, 28, 195, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (168149) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [217, 45, 24, 219, 224, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (351291) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [209, 1, 229, 223, 214, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (493739) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [217, 45, 195, 21, 214, 222, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (35561) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [68, 28, 24, 226, 220, 27, 210], ⟨areaIndex (0, 7, 8), true, ((mkRat (522663) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [202, 28, 24, 227, 215, 27, 210], ⟨areaIndex (1, 7, 8), true, ((mkRat (110333) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 207, 215, 11, 218, 222, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (176463) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 199, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (228501) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 228, 221, 235, 68, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (271601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [224, 6, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (46017) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [222, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (15113) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 226, 235], ⟨areaIndex (0, 4, 8), true, ((mkRat (641333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [231, 12, 208], ⟨areaIndex (1, 3, 8), true, ((mkRat (681559) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 227, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (363129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [225, 236, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (552727) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 228], ⟨areaIndex (4, 7, 8), true, ((mkRat (354149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [29, 21, 230, 45, 238, 221], ⟨areaIndex (3, 6, 7), true, ((mkRat (94589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 230, 45, 232, 24, 243], ⟨areaIndex (6, 7, 8), true, ((mkRat (183897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 244, 11, 45, 218, 240, 233], ⟨areaIndex (1, 6, 8), true, ((mkRat (430811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 244, 11, 45, 239, 242, 243], ⟨areaIndex (4, 6, 8), true, ((mkRat (54987) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 235, 226, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (252697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 235, 226, 232, 243], ⟨areaIndex (7, 8, 9), true, ((mkRat (172249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 236, 225, 6, 239], ⟨areaIndex (0, 4, 9), true, ((mkRat (64621) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 236, 225, 223, 241], ⟨areaIndex (1, 4, 9), true, ((mkRat (89789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [244, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (189579) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 250, 235], ⟨areaIndex (0, 4, 8), true, ((mkRat (322303) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [244, 12, 234], ⟨areaIndex (1, 3, 7), true, ((mkRat (91013) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [231, 12, 246], ⟨areaIndex (1, 3, 8), true, ((mkRat (43851) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 251, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (182789) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 249], ⟨areaIndex (4, 7, 8), true, ((mkRat (358249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [237, 2, 253, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (336371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 232, 252, 253, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (190069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [242, 252, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (15677) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [260, 12, 21, 254, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (47811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [242, 2, 256, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (528787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [260, 253, 257, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (556677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 257, 6, 253], ⟨areaIndex (3, 4, 7), false, ((mkRat (448339) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 260, 253, 6], ⟨areaIndex (4, 7, 8), false, ((mkRat (224997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [260, 250, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (194727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [266, 253, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (66129) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [266, 256, 28, 262, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (93159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [257, 235, 28, 232, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (34699) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [257, 45, 24, 230, 263, 11, 264], ⟨areaIndex (0, 6, 8), true, ((mkRat (74193) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [247, 1, 270, 262, 253, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (259933) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [11, 255, 245, 1, 232, 12, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (371993) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [257, 45, 232, 21, 253, 261, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (183919) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [252, 28, 24, 267, 259, 27, 248], ⟨areaIndex (0, 7, 8), true, ((mkRat (67629) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [254, 28, 24, 268, 255, 27, 248], ⟨areaIndex (1, 7, 8), true, ((mkRat (14399) 31250))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 245, 255, 11, 258, 261, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (182109) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [6, 245, 263, 11, 253, 261, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (30293) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 236, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (229897) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 269, 260, 278, 252, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (139661) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [261, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (380191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 267, 278], ⟨areaIndex (0, 4, 8), true, ((mkRat (326771) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [261, 12, 276], ⟨areaIndex (1, 3, 7), true, ((mkRat (370731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [273, 12, 246], ⟨areaIndex (1, 3, 8), true, ((mkRat (70773) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 268, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (186159) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [266, 279, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (567049) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 269], ⟨areaIndex (4, 7, 8), true, ((mkRat (71899) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [29, 21, 271, 45, 280, 260], ⟨areaIndex (3, 6, 7), true, ((mkRat (96387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 271, 45, 274, 24, 286], ⟨areaIndex (6, 7, 8), true, ((mkRat (186657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 287, 11, 45, 258, 283, 275], ⟨areaIndex (1, 6, 8), true, ((mkRat (13939) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 287, 11, 45, 281, 285, 286], ⟨areaIndex (4, 6, 8), true, ((mkRat (7016) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [30, 287, 11, 45, 278, 279, 269], ⟨areaIndex (6, 8, 9), true, ((mkRat (50551) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [31, 273, 272, 45, 2, 262, 284], ⟨areaIndex (1, 4, 6), true, ((mkRat (5002) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 278, 267, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (125749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 278, 267, 274, 286], ⟨areaIndex (7, 8, 9), true, ((mkRat (176813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 7, false⟩, [35, 21, 292, 12, 282, 260], ⟨areaIndex (3, 6, 7), true, ((mkRat (19313) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 279, 266, 6, 281], ⟨areaIndex (0, 4, 9), true, ((mkRat (166669) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 279, 266, 262, 284], ⟨areaIndex (1, 4, 9), true, ((mkRat (188349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 4, 6, false⟩, [265, 294, 28, 27, 277, 290], ⟨areaIndex (4, 6, 9), true, ((mkRat (31081) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [295, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (190567) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 296, 278], ⟨areaIndex (0, 4, 8), true, ((mkRat (131247) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [295, 12, 276], ⟨areaIndex (1, 3, 7), true, ((mkRat (185837) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [273, 12, 289], ⟨areaIndex (1, 3, 8), true, ((mkRat (722967) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 297, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (374349) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [28, 298, 291], ⟨areaIndex (4, 6, 8), true, ((mkRat (450609) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 294], ⟨areaIndex (4, 7, 8), true, ((mkRat (362813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [259, 2, 300, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (343447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 274, 299, 300, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (784031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [285, 299, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (320441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 7⟩), [308, 12, 21, 301, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (12209) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [285, 2, 303, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (108321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [308, 300, 305, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (284763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 305, 6, 300], ⟨areaIndex (3, 4, 7), false, ((mkRat (433807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 308, 300, 6], ⟨areaIndex (4, 7, 8), false, ((mkRat (441363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [308, 296, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (200391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [314, 300, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (5311) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [314, 303, 28, 310, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (194089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [305, 278, 28, 274, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (177827) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [305, 45, 24, 271, 311, 11, 312], ⟨areaIndex (0, 6, 8), true, ((mkRat (393763) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [304, 1, 318, 310, 300, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (546751) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [33, 37, 308, 306, 299, 303, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (595629) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [305, 45, 274, 21, 300, 309, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (189101) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [299, 28, 24, 315, 307, 27, 293], ⟨areaIndex (0, 7, 8), true, ((mkRat (11131) 20000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [301, 28, 24, 316, 302, 27, 293], ⟨areaIndex (1, 7, 8), true, ((mkRat (59569) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [301, 28, 24, 316, 302, 27, 320], ⟨areaIndex (3, 4, 9), true, ((mkRat (201219) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 288, 302, 11, 306, 309, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (5839) 31250))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [6, 288, 311, 11, 300, 309, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (309531) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 279, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (230987) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 317, 308, 327, 299, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (7143) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [309, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (382241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 315, 327], ⟨areaIndex (0, 4, 8), true, ((mkRat (663891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [309, 12, 325], ⟨areaIndex (1, 3, 7), true, ((mkRat (4719) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [321, 12, 289], ⟨areaIndex (1, 3, 8), true, ((mkRat (728149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 316, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (380089) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [324, 328, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (579939) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 317], ⟨areaIndex (4, 7, 8), true, ((mkRat (363827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [29, 21, 319, 45, 329, 308], ⟨areaIndex (3, 6, 7), true, ((mkRat (19583) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 319, 45, 322, 24, 335], ⟨areaIndex (6, 7, 8), true, ((mkRat (188953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 336, 11, 45, 306, 332, 323], ⟨areaIndex (1, 6, 8), true, ((mkRat (45859) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [30, 336, 11, 45, 330, 334, 335], ⟨areaIndex (4, 6, 8), true, ((mkRat (456803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [30, 336, 11, 45, 327, 328, 317], ⟨areaIndex (6, 8, 9), true, ((mkRat (103231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [31, 321, 318, 45, 2, 310, 333], ⟨areaIndex (1, 4, 6), true, ((mkRat (168503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 327, 315, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (250561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 327, 315, 322, 335], ⟨areaIndex (7, 8, 9), true, ((mkRat (22573) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 8, false⟩, [35, 21, 341, 12, 306, 31, 330], ⟨areaIndex (0, 6, 8), false, ((mkRat (539229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 7, false⟩, [35, 21, 341, 12, 331, 308], ⟨areaIndex (3, 6, 7), true, ((mkRat (98497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 328, 324, 6, 330], ⟨areaIndex (0, 4, 9), true, ((mkRat (343129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 328, 324, 310, 333], ⟨areaIndex (1, 4, 9), true, ((mkRat (49089) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 4, 6, false⟩, [313, 343, 28, 27, 326, 339], ⟨areaIndex (4, 6, 9), true, ((mkRat (80737) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [345, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (191533) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 346, 327], ⟨areaIndex (0, 4, 8), true, ((mkRat (166779) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [345, 12, 325], ⟨areaIndex (1, 3, 7), true, ((mkRat (75669) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [321, 12, 338], ⟨areaIndex (1, 3, 8), true, ((mkRat (740691) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 347, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (95589) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [28, 348, 340], ⟨areaIndex (4, 6, 8), true, ((mkRat (57617) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 343], ⟨areaIndex (4, 7, 8), true, ((mkRat (45823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [307, 2, 350, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (350189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 322, 349, 350, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (201183) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [334, 349, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (81699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [334, 2, 353, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (553283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [358, 350, 355, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (581143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 355, 6, 350], ⟨areaIndex (3, 4, 7), false, ((mkRat (210689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 358, 350, 6], ⟨areaIndex (4, 7, 8), false, ((mkRat (86641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [358, 346, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (205859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [363, 350, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (13957) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [363, 353, 28, 359, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (20149) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [321, 11, 45, 337, 344], ⟨areaIndex (3, 6, 7), true, ((mkRat (49871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [355, 327, 28, 322, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (181431) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [37, 33, 351, 350, 24, 2, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (586847) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [355, 45, 24, 319, 360, 11, 361], ⟨areaIndex (0, 6, 8), true, ((mkRat (415589) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [354, 1, 369, 359, 350, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (114571) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [355, 45, 322, 21, 350, 366, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (2423) 12500))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [349, 28, 24, 364, 357, 27, 342], ⟨areaIndex (0, 7, 8), true, ((mkRat (570381) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [351, 28, 24, 365, 352, 27, 342], ⟨areaIndex (1, 7, 8), true, ((mkRat (98027) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [351, 28, 24, 365, 352, 27, 368], ⟨areaIndex (3, 4, 9), true, ((mkRat (209269) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 6 7 8), [325, 28, 337, 365, 338, 27, 368], ⟨areaIndex (4, 6, 9), true, ((mkRat (4179) 25000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 337, 352, 11, 356, 366, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (95517) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [6, 337, 360, 11, 350, 366, 31], ⟨areaIndex (4, 6, 7), true, ((mkRat (157767) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 328, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (23189) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 367, 358, 378, 349, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (291227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [366, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (384311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 364, 378], ⟨areaIndex (0, 4, 8), true, ((mkRat (134763) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [366, 12, 376], ⟨areaIndex (1, 3, 7), true, ((mkRat (11993) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [371, 12, 338], ⟨areaIndex (1, 3, 8), true, ((mkRat (74543) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 365, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (38749) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [374, 379, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (74187) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 374, 28], ⟨areaIndex (3, 8, 9), false, ((mkRat (343751) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [28, 375, 340], ⟨areaIndex (4, 6, 8), true, ((mkRat (233311) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 367], ⟨areaIndex (4, 7, 8), true, ((mkRat (367431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 370, 45, 372, 24, 388], ⟨areaIndex (6, 7, 8), true, ((mkRat (3819) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [30, 366, 11, 45, 356, 383, 373], ⟨areaIndex (1, 6, 8), true, ((mkRat (117409) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [30, 366, 11, 45, 378, 379, 367], ⟨areaIndex (6, 8, 9), true, ((mkRat (8403) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [31, 371, 369, 45, 2, 359, 384], ⟨areaIndex (1, 4, 6), true, ((mkRat (176963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 378, 364, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (124893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [34, 28, 378, 364, 380, 358, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (201121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 378, 364, 372, 388], ⟨areaIndex (7, 8, 9), true, ((mkRat (91921) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 8, false⟩, [35, 21, 392, 12, 356, 31, 381], ⟨areaIndex (0, 6, 8), false, ((mkRat (536877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 7, false⟩, [35, 21, 392, 12, 382, 358], ⟨areaIndex (3, 6, 7), true, ((mkRat (25069) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [41, 28, 379, 374, 1, 2, 356], ⟨areaIndex (0, 1, 9), true, ((mkRat (222001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 379, 374, 6, 381], ⟨areaIndex (0, 4, 9), true, ((mkRat (354617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 379, 374, 359, 384], ⟨areaIndex (1, 4, 9), true, ((mkRat (205171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [362, 395, 28, 27, 21, 397, 371], ⟨areaIndex (3, 6, 9), true, ((mkRat (11621) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 4, 6, false⟩, [362, 395, 28, 27, 377, 387], ⟨areaIndex (4, 6, 9), true, ((mkRat (20989) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [397, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (76969) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 399, 378], ⟨areaIndex (0, 4, 8), true, ((mkRat (679507) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [397, 12, 376], ⟨areaIndex (1, 3, 7), true, ((mkRat (38431) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 400, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (391171) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [28, 402, 391], ⟨areaIndex (4, 6, 8), true, ((mkRat (470987) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 395], ⟨areaIndex (4, 7, 8), true, ((mkRat (184921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [357, 2, 404, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (35727) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 372, 403, 404, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (206081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [385, 403, 24, 6, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (333379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [18, 24, 20, 385, 361], ⟨areaIndex (2, 3, 8), true, ((mkRat (192563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [385, 2, 406, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (283031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [411, 404, 408, 6, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (892873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 408, 6, 404], ⟨areaIndex (3, 4, 7), false, ((mkRat (409153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [411, 399, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (5303) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [416, 404, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (359459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [416, 406, 28, 413, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (20993) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [371, 11, 45, 389, 396], ⟨areaIndex (3, 6, 7), true, ((mkRat (6357) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [408, 378, 28, 372, 34], ⟨areaIndex (7, 8, 9), true, ((mkRat (92293) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [408, 45, 24, 370, 385, 11, 396], ⟨areaIndex (3, 4, 7), true, ((mkRat (334007) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [408, 45, 24, 370, 385, 11, 415], ⟨areaIndex (0, 6, 8), true, ((mkRat (438273) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [407, 1, 422, 413, 404, 12, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (600749) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [408, 1, 372, 413, 404, 405, 33], ⟨areaIndex (1, 3, 8), true, ((mkRat (756533) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [33, 37, 421, 409, 403, 406, 6], ⟨areaIndex (1, 7, 8), false, ((mkRat (577533) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 6 8), [423, 17, 407, 398, 422, 418, 34], ⟨areaIndex (1, 6, 9), true, ((mkRat (41961) 125000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [408, 45, 372, 21, 404, 419, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (49613) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [403, 28, 24, 417, 410, 27, 393], ⟨areaIndex (0, 7, 8), true, ((mkRat (584029) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [405, 28, 24, 418, 424, 27, 393], ⟨areaIndex (1, 7, 8), true, ((mkRat (251459) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [405, 28, 24, 418, 424, 27, 425], ⟨areaIndex (3, 4, 9), true, ((mkRat (108757) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 6 7 8), [376, 28, 389, 418, 390, 27, 425], ⟨areaIndex (4, 6, 9), true, ((mkRat (43949) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 389, 424, 11, 409, 419, 31], ⟨areaIndex (1, 6, 7), true, ((mkRat (38987) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [413, 420, 406, 394, 424, 27, 41], ⟨areaIndex (1, 7, 9), true, ((mkRat (39243) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 379, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (232667) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [6, 420, 421, 434, 403, 28, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (37057) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [415, 29, 414], ⟨areaIndex (0, 3, 7), false, ((mkRat (506263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [427, 45, 422], ⟨areaIndex (0, 3, 8), true, ((mkRat (414147) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [386, 32, 434], ⟨areaIndex (0, 3, 8), false, ((mkRat (472013) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 417, 434], ⟨areaIndex (0, 4, 8), true, ((mkRat (342563) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [419, 12, 432], ⟨areaIndex (1, 3, 7), true, ((mkRat (389647) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [427, 12, 390], ⟨areaIndex (1, 3, 8), true, ((mkRat (11892) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [401, 12, 426], ⟨areaIndex (1, 3, 9), true, ((mkRat (272449) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [28, 418, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (39593) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [430, 435, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (60697) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [27, 28, 420], ⟨areaIndex (4, 7, 8), true, ((mkRat (185293) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [29, 21, 423, 45, 428, 24, 445], ⟨areaIndex (6, 7, 8), true, ((mkRat (96421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [436, 419, 11, 45, 409, 441, 429], ⟨areaIndex (1, 6, 8), true, ((mkRat (486563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [436, 419, 11, 45, 398, 442, 433], ⟨areaIndex (1, 6, 9), true, ((mkRat (172903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [436, 419, 11, 45, 434, 435, 420], ⟨areaIndex (6, 8, 9), true, ((mkRat (53699) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 3, true⟩, [34, 28, 434, 417, 1, 35, 37], ⟨areaIndex (1, 3, 9), false, ((mkRat (125861) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [34, 28, 434, 417, 6, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (124559) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [34, 28, 434, 417, 428, 445], ⟨areaIndex (7, 8, 9), true, ((mkRat (93443) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [37, 427, 447, 12, 440, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (25591) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [37, 427, 447, 12, 37], ⟨areaIndex (3, 6, 8), false, ((mkRat (32541) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [450, 401, 448, 12, 409, 438, 434], ⟨areaIndex (0, 6, 8), false, ((mkRat (52983) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 28, 435, 430, 6, 439], ⟨areaIndex (0, 4, 9), true, ((mkRat (14681) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 28, 435, 430, 413, 443], ⟨areaIndex (1, 4, 9), true, ((mkRat (107399) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [453, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (386933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 456, 434], ⟨areaIndex (0, 4, 8), true, ((mkRat (173173) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [453, 12, 432], ⟨areaIndex (1, 3, 7), true, ((mkRat (390299) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [28, 457, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (200399) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [28, 431, 449], ⟨areaIndex (4, 6, 8), true, ((mkRat (60449) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [27, 28, 452], ⟨areaIndex (4, 7, 8), true, ((mkRat (186443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [437, 2, 459, 1, 29], ⟨areaIndex (0, 1, 8), true, ((mkRat (364949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 7⟩), [5, 11, 85, 414, 86], ⟨areaIndex (0, 2, 7), true, ((mkRat (240073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 428, 465, 459, 33], ⟨areaIndex (0, 2, 8), true, ((mkRat (25637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [6, 428, 458, 459, 33], ⟨areaIndex (0, 3, 8), true, ((mkRat (844319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [460, 464, 429, 1, 37], ⟨areaIndex (0, 1, 7), true, ((mkRat (415319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [444, 460, 24, 413, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (344739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 6, 8⟩), [412, 21, 19, 444, 454], ⟨areaIndex (2, 3, 4), true, ((mkRat (142813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [444, 2, 461, 6, 34], ⟨areaIndex (1, 3, 4), true, ((mkRat (579853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [39, 29, 470, 459, 444], ⟨areaIndex (0, 2, 4), false, ((mkRat (85023) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [469, 459, 463, 6, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (608653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [469, 459, 463, 6, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (916321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [41, 33, 463, 6, 459], ⟨areaIndex (3, 4, 7), false, ((mkRat (397203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [469, 456, 27, 6, 33], ⟨areaIndex (3, 4, 9), true, ((mkRat (11033) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [476, 459, 28, 6, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (186473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [427, 11, 45, 446, 455], ⟨areaIndex (3, 6, 7), true, ((mkRat (104559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 459, 463, 467, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (73383) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [463, 45, 24, 423, 473, 11, 475], ⟨areaIndex (0, 6, 8), true, ((mkRat (463007) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [86, 37, 480, 471, 459, 12, 462], ⟨areaIndex (0, 1, 3), false, ((mkRat (522921) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [463, 45, 479, 21, 459, 478, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (204053) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [458, 28, 24, 477, 467, 27, 451], ⟨areaIndex (0, 7, 8), true, ((mkRat (299437) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 28, 6, 17, 2, 435, 35], ⟨areaIndex (0, 8, 9), true, ((mkRat (46681) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [478, 45, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (48641) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [482, 45, 480], ⟨areaIndex (0, 3, 8), true, ((mkRat (858629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [28, 477, 484], ⟨areaIndex (0, 4, 8), true, ((mkRat (699351) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 466 (0, 2, 8) true, [((mkRat (-25637) 62500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 472 (0, 2, 4) true, [((mkRat (85023) 100000), []), (-1, [1])]⟩,
    ⟨.endpoint 485 (0, 3, 7) true, [((mkRat (-48641) 125000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 486 (0, 3, 8) true, [((mkRat (-858629) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 481 (0, 1, 3) false, [((mkRat (522921) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 483 (0, 7, 8) true, [((mkRat (-299437) 500000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 474 (0, 4, 7) false, [((mkRat (-916321) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 468 (0, 1, 7) false, [((mkRat (-415319) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 487 (0, 4, 8) false, [((mkRat (-699351) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 464 (0, 1, 8) false, [((mkRat (-364949) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (25637) 62500))⟩,
    ⟨2, 1, false, ((mkRat (85023) 100000))⟩,
    ⟨3, 9, true, ((mkRat (11753) 25000))⟩,
    ⟨4, 11, true, ((mkRat (181867) 200000))⟩,
    ⟨5, 0, false, ((mkRat (522921) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (33103) 40000))⟩,
    ⟨7, 3, false, ((mkRat (35599) 200000))⟩,
    ⟨7, 8, true, ((mkRat (961531) 1000000))⟩,
    ⟨8, 0, true, ((mkRat (415319) 1000000))⟩,
    ⟨9, 3, false, ((mkRat (129717) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (786799) 1000000))⟩,
    ⟨10, 0, true, ((mkRat (223263) 500000))⟩],
    [((mkRat (223263) 500000), (mkRat (522921) 1000000)), ((mkRat (25637) 62500), (mkRat (85023) 100000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (129717) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961531) 1000000), 1), ((mkRat (11753) 25000), (mkRat (613113) 1000000)), ((mkRat (786799) 1000000), (mkRat (817307) 1000000)), ((mkRat (181867) 200000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]⟩⟩

def ppmp_node_rppppmEnd : CoordinateLeaf := ⟨ppmp_node_rppppmStage0, 11⟩

def ppmp_node_rppppmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rppppmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppppmStage0SignData1 : List SignStep := (ppmp_node_rppppmStage0.signs.drop 0).take 8
def ppmp_node_rppppmStage0Facts1 : List SFact := ppmp_node_rppppmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppppmStage0Facts0
theorem ppmp_node_rppppmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts0 ppmp_node_rppppmStage0SignData1 = some ppmp_node_rppppmStage0Facts1 := by
  decide +kernel

def ppmp_node_rppppmStage0SignData2 : List SignStep := (ppmp_node_rppppmStage0.signs.drop 8).take 8
def ppmp_node_rppppmStage0Facts2 : List SFact := ppmp_node_rppppmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppppmStage0Facts1
theorem ppmp_node_rppppmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts1 ppmp_node_rppppmStage0SignData2 = some ppmp_node_rppppmStage0Facts2 := by
  decide +kernel

def ppmp_node_rppppmStage0SignData3 : List SignStep := (ppmp_node_rppppmStage0.signs.drop 16).take 6
def ppmp_node_rppppmStage0Facts3 : List SFact := ppmp_node_rppppmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppppmStage0Facts2
theorem ppmp_node_rppppmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts2 ppmp_node_rppppmStage0SignData3 = some ppmp_node_rppppmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rppppmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts0 ppmp_node_rppppmStage0.signs = some ppmp_node_rppppmStage0Facts3 := by
  let chunks := ppmp_node_rppppmStage0SignData1 ++ (ppmp_node_rppppmStage0SignData2 ++ (ppmp_node_rppppmStage0SignData3))
  have hSteps : chunks = ppmp_node_rppppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts0 steps = some ppmp_node_rppppmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rppppmStage0Signs1_checked (replaySigns_compose ppmp_node_rppppmStage0Signs2_checked (ppmp_node_rppppmStage0Signs3_checked)))

theorem ppmp_node_rppppmStage0Seeds0_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds1_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds2_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds3_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds4_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds5_checked :
    (listSlice ppmp_node_rppppmStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Seeds_checked : ppmp_node_rppppmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppppmStage0Seeds0_checked, ppmp_node_rppppmStage0Seeds1_checked, ppmp_node_rppppmStage0Seeds2_checked, ppmp_node_rppppmStage0Seeds3_checked, ppmp_node_rppppmStage0Seeds4_checked, ppmp_node_rppppmStage0Seeds5_checked]

def ppmp_node_rppppmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨149, false, ((mkRat (13503) 50000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨18, true, ((mkRat (213109) 1000000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (385893) 1000000))⟩,
    ⟨48, true, ((mkRat (440343) 1000000))⟩,
    ⟨147, true, ((mkRat (217) 800))⟩,
    ⟨348, true, ((mkRat (175413) 500000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨149, true, ((mkRat (10773) 100000))⟩,
    ⟨467, true, ((mkRat (17757) 125000))⟩,
    ⟨78, true, ((mkRat (74557) 250000))⟩,
    ⟨178, true, ((mkRat (112029) 500000))⟩,
    ⟨789, true, ((mkRat (12823) 125000))⟩,
    ⟨389, true, ((mkRat (34421) 250000))⟩,
    ⟨68, true, ((mkRat (389) 1600))⟩,
    ⟨146, true, ((mkRat (9387) 40000))⟩,
    ⟨46, true, ((mkRat (301659) 1000000))⟩,
    ⟨368, true, ((mkRat (62789) 500000))⟩,
    ⟨467, true, ((mkRat (14833) 100000))⟩,
    ⟨167, true, ((mkRat (53237) 500000))⟩,
    ⟨168, true, ((mkRat (222219) 1000000))⟩,
    ⟨89, true, ((mkRat (210999) 1000000))⟩,
    ⟨389, true, ((mkRat (82247) 500000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨37, true, ((mkRat (377569) 1000000))⟩,
    ⟨38, true, ((mkRat (35017) 62500))⟩,
    ⟨48, true, ((mkRat (538983) 1000000))⟩,
    ⟨134, true, ((mkRat (16827) 40000))⟩,
    ⟨137, true, ((mkRat (146237) 500000))⟩,
    ⟨138, true, ((mkRat (440797) 1000000))⟩,
    ⟨148, true, ((mkRat (29373) 100000))⟩,
    ⟨348, true, ((mkRat (47289) 125000))⟩,
    ⟨478, true, ((mkRat (36073) 125000))⟩,
    ⟨368, true, ((mkRat (62919) 500000))⟩,
    ⟨678, true, ((mkRat (75063) 500000))⟩,
    ⟨167, true, ((mkRat (26709) 250000))⟩,
    ⟨168, true, ((mkRat (6421) 25000))⟩,
    ⟨468, true, ((mkRat (348023) 1000000))⟩,
    ⟨349, false, ((mkRat (66933) 250000))⟩,
    ⟨389, true, ((mkRat (87719) 500000))⟩,
    ⟨789, true, ((mkRat (58927) 500000))⟩,
    ⟨26, true, ((mkRat (36509) 250000))⟩,
    ⟨46, false, ((mkRat (174361) 250000))⟩,
    ⟨49, false, ((mkRat (13323) 31250))⟩,
    ⟨49, true, ((mkRat (29643) 125000))⟩,
    ⟨149, true, ((mkRat (28873) 250000))⟩,
    ⟨38, true, ((mkRat (14051) 25000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨39, true, ((mkRat (329823) 500000))⟩,
    ⟨48, true, ((mkRat (541143) 1000000))⟩,
    ⟨137, true, ((mkRat (73209) 250000))⟩,
    ⟨138, true, ((mkRat (237839) 500000))⟩,
    ⟨148, true, ((mkRat (75373) 250000))⟩,
    ⟨348, true, ((mkRat (48657) 125000))⟩,
    ⟨478, true, ((mkRat (151927) 500000))⟩,
    ⟨18, true, ((mkRat (69279) 250000))⟩,
    ⟨46, true, ((mkRat (408353) 1000000))⟩,
    ⟨347, true, ((mkRat (247599) 1000000))⟩,
    ⟨134, true, ((mkRat (26741) 62500))⟩,
    ⟨348, true, ((mkRat (216831) 500000))⟩,
    ⟨349, true, ((mkRat (150937) 1000000))⟩,
    ⟨49, true, ((mkRat (262777) 1000000))⟩,
    ⟨149, true, ((mkRat (66017) 500000))⟩,
    ⟨78, true, ((mkRat (38579) 100000))⟩,
    ⟨789, true, ((mkRat (16621) 125000))⟩,
    ⟨389, true, ((mkRat (109297) 500000))⟩,
    ⟨68, true, ((mkRat (148387) 500000))⟩,
    ⟨146, true, ((mkRat (49677) 200000))⟩,
    ⟨368, true, ((mkRat (74243) 500000))⟩,
    ⟨78, true, ((mkRat (417663) 1000000))⟩,
    ⟨178, true, ((mkRat (19551) 62500))⟩,
    ⟨167, true, ((mkRat (138643) 1000000))⟩,
    ⟨168, true, ((mkRat (143237) 500000))⟩,
    ⟨89, true, ((mkRat (222417) 1000000))⟩,
    ⟨389, true, ((mkRat (222213) 1000000))⟩,
    ⟨49, true, ((mkRat (265103) 1000000))⟩,
    ⟨39, true, ((mkRat (671709) 1000000))⟩,
    ⟨38, true, ((mkRat (636829) 1000000))⟩,
    ⟨48, true, ((mkRat (14513) 25000))⟩,
    ⟨134, true, ((mkRat (86877) 200000))⟩,
    ⟨137, true, ((mkRat (324643) 1000000))⟩,
    ⟨138, true, ((mkRat (13199) 25000))⟩,
    ⟨148, true, ((mkRat (159017) 500000))⟩,
    ⟨348, true, ((mkRat (9323) 20000))⟩,
    ⟨478, true, ((mkRat (39871) 125000))⟩,
    ⟨368, true, ((mkRat (150027) 1000000))⟩,
    ⟨678, true, ((mkRat (6689) 40000))⟩,
    ⟨168, true, ((mkRat (333803) 1000000))⟩,
    ⟨468, true, ((mkRat (97599) 250000))⟩,
    ⟨349, false, ((mkRat (64481) 250000))⟩,
    ⟨789, true, ((mkRat (145993) 1000000))⟩,
    ⟨49, true, ((mkRat (271977) 1000000))⟩,
    ⟨149, true, ((mkRat (136839) 1000000))⟩,
    ⟨38, true, ((mkRat (63837) 100000))⟩,
    ⟨48, true, ((mkRat (293697) 500000))⟩,
    ⟨138, true, ((mkRat (57683) 100000))⟩,
    ⟨148, true, ((mkRat (322839) 1000000))⟩,
    ⟨478, true, ((mkRat (331993) 1000000))⟩,
    ⟨18, true, ((mkRat (151729) 500000))⟩,
    ⟨46, true, ((mkRat (207307) 500000))⟩,
    ⟨347, true, ((mkRat (278181) 1000000))⟩,
    ⟨134, true, ((mkRat (116063) 250000))⟩,
    ⟨348, true, ((mkRat (491309) 1000000))⟩,
    ⟨47, true, ((mkRat (36983) 50000))⟩,
    ⟨349, true, ((mkRat (168357) 1000000))⟩,
    ⟨49, true, ((mkRat (289423) 1000000))⟩,
    ⟨149, true, ((mkRat (150967) 1000000))⟩,
    ⟨78, true, ((mkRat (422039) 1000000))⟩,
    ⟨789, true, ((mkRat (150387) 1000000))⟩,
    ⟨389, true, ((mkRat (46871) 200000))⟩,
    ⟨68, true, ((mkRat (321413) 1000000))⟩,
    ⟨46, true, ((mkRat (108363) 250000))⟩,
    ⟨368, true, ((mkRat (161917) 1000000))⟩,
    ⟨78, true, ((mkRat (117669) 250000))⟩,
    ⟨178, true, ((mkRat (379479) 1000000))⟩,
    ⟨167, true, ((mkRat (39631) 250000))⟩,
    ⟨89, true, ((mkRat (224641) 1000000))⟩,
    ⟨389, true, ((mkRat (123403) 500000))⟩,
    ⟨38, true, ((mkRat (686421) 1000000))⟩,
    ⟨48, true, ((mkRat (75883) 125000))⟩,
    ⟨137, true, ((mkRat (86131) 250000))⟩,
    ⟨138, true, ((mkRat (7359) 12500))⟩,
    ⟨148, true, ((mkRat (336967) 1000000))⟩,
    ⟨348, true, ((mkRat (508163) 1000000))⟩,
    ⟨478, true, ((mkRat (336387) 1000000))⟩,
    ⟨368, true, ((mkRat (2544) 15625))⟩,
    ⟨678, true, ((mkRat (21947) 125000))⟩,
    ⟨168, true, ((mkRat (190337) 500000))⟩,
    ⟨468, true, ((mkRat (103427) 250000))⟩,
    ⟨349, false, ((mkRat (256013) 1000000))⟩,
    ⟨789, true, ((mkRat (19837) 125000))⟩,
    ⟨49, true, ((mkRat (294549) 1000000))⟩,
    ⟨149, true, ((mkRat (19331) 125000))⟩,
    ⟨48, true, ((mkRat (61219) 100000))⟩,
    ⟨138, true, ((mkRat (63649) 100000))⟩,
    ⟨148, true, ((mkRat (42581) 125000))⟩,
    ⟨478, true, ((mkRat (43087) 125000))⟩,
    ⟨18, true, ((mkRat (318251) 1000000))⟩,
    ⟨46, true, ((mkRat (444199) 1000000))⟩,
    ⟨38, true, ((mkRat (696013) 1000000))⟩,
    ⟨347, true, ((mkRat (294891) 1000000))⟩,
    ⟨134, true, ((mkRat (491877) 1000000))⟩,
    ⟨348, true, ((mkRat (52129) 100000))⟩,
    ⟨349, true, ((mkRat (179873) 1000000))⟩,
    ⟨49, true, ((mkRat (153399) 500000))⟩,
    ⟨149, true, ((mkRat (165657) 1000000))⟩,
    ⟨789, true, ((mkRat (80589) 500000))⟩,
    ⟨68, true, ((mkRat (169373) 500000))⟩,
    ⟨46, true, ((mkRat (46831) 100000))⟩,
    ⟨68, true, ((mkRat (85971) 250000))⟩,
    ⟨368, true, ((mkRat (171441) 1000000))⟩,
    ⟨78, true, ((mkRat (1567) 3125))⟩,
    ⟨178, true, ((mkRat (208271) 500000))⟩,
    ⟨167, true, ((mkRat (42357) 250000))⟩,
    ⟨89, true, ((mkRat (113199) 500000))⟩,
    ⟨389, true, ((mkRat (130853) 500000))⟩,
    ⟨38, true, ((mkRat (358201) 500000))⟩,
    ⟨48, true, ((mkRat (156549) 250000))⟩,
    ⟨137, true, ((mkRat (88857) 250000))⟩,
    ⟨138, true, ((mkRat (129023) 200000))⟩,
    ⟨148, true, ((mkRat (351657) 1000000))⟩,
    ⟨348, true, ((mkRat (534579) 1000000))⟩,
    ⟨478, true, ((mkRat (173589) 500000))⟩,
    ⟨678, true, ((mkRat (90277) 500000))⟩,
    ⟨168, true, ((mkRat (205377) 500000))⟩,
    ⟨468, true, ((mkRat (428687) 1000000))⟩,
    ⟨349, false, ((mkRat (31813) 125000))⟩,
    ⟨789, true, ((mkRat (20817) 125000))⟩,
    ⟨49, true, ((mkRat (310697) 1000000))⟩,
    ⟨149, true, ((mkRat (84361) 500000))⟩,
    ⟨48, true, ((mkRat (126019) 200000))⟩,
    ⟨138, true, ((mkRat (135039) 200000))⟩,
    ⟨148, true, ((mkRat (177361) 500000))⟩,
    ⟨478, true, ((mkRat (44067) 125000))⟩,
    ⟨18, true, ((mkRat (32849) 100000))⟩,
    ⟨46, true, ((mkRat (47023) 100000))⟩,
    ⟨38, true, ((mkRat (366461) 500000))⟩,
    ⟨347, true, ((mkRat (305397) 1000000))⟩,
    ⟨367, true, ((mkRat (11657) 125000))⟩,
    ⟨134, true, ((mkRat (51287) 100000))⟩,
    ⟨348, true, ((mkRat (13529) 25000))⟩,
    ⟨349, true, ((mkRat (94063) 500000))⟩,
    ⟨49, true, ((mkRat (39979) 125000))⟩,
    ⟨149, true, ((mkRat (177129) 1000000))⟩,
    ⟨789, true, ((mkRat (168149) 1000000))⟩,
    ⟨68, true, ((mkRat (351291) 1000000))⟩,
    ⟨46, true, ((mkRat (493739) 1000000))⟩,
    ⟨368, true, ((mkRat (35561) 200000))⟩,
    ⟨78, true, ((mkRat (522663) 1000000))⟩,
    ⟨178, true, ((mkRat (110333) 250000))⟩,
    ⟨167, true, ((mkRat (176463) 1000000))⟩,
    ⟨89, true, ((mkRat (228501) 1000000))⟩,
    ⟨389, true, ((mkRat (271601) 1000000))⟩,
    ⟨38, true, ((mkRat (46017) 62500))⟩,
    ⟨37, true, ((mkRat (15113) 40000))⟩,
    ⟨48, true, ((mkRat (641333) 1000000))⟩,
    ⟨138, true, ((mkRat (681559) 1000000))⟩,
    ⟨148, true, ((mkRat (363129) 1000000))⟩,
    ⟨348, true, ((mkRat (552727) 1000000))⟩,
    ⟨478, true, ((mkRat (354149) 1000000))⟩,
    ⟨367, true, ((mkRat (94589) 1000000))⟩,
    ⟨678, true, ((mkRat (183897) 1000000))⟩,
    ⟨168, true, ((mkRat (430811) 1000000))⟩,
    ⟨468, true, ((mkRat (54987) 125000))⟩,
    ⟨349, false, ((mkRat (252697) 1000000))⟩,
    ⟨789, true, ((mkRat (172249) 1000000))⟩,
    ⟨49, true, ((mkRat (64621) 200000))⟩,
    ⟨149, true, ((mkRat (89789) 500000))⟩,
    ⟨37, true, ((mkRat (189579) 500000))⟩,
    ⟨48, true, ((mkRat (322303) 500000))⟩,
    ⟨137, true, ((mkRat (91013) 250000))⟩,
    ⟨138, true, ((mkRat (43851) 62500))⟩,
    ⟨148, true, ((mkRat (182789) 500000))⟩,
    ⟨478, true, ((mkRat (358249) 1000000))⟩,
    ⟨18, true, ((mkRat (336371) 1000000))⟩,
    ⟨38, true, ((mkRat (190069) 250000))⟩,
    ⟨347, true, ((mkRat (15677) 50000))⟩,
    ⟨367, true, ((mkRat (47811) 500000))⟩,
    ⟨134, true, ((mkRat (528787) 1000000))⟩,
    ⟨348, true, ((mkRat (556677) 1000000))⟩,
    ⟨347, false, ((mkRat (448339) 1000000))⟩,
    ⟨478, false, ((mkRat (224997) 500000))⟩,
    ⟨349, true, ((mkRat (194727) 1000000))⟩,
    ⟨49, true, ((mkRat (66129) 200000))⟩,
    ⟨149, true, ((mkRat (93159) 500000))⟩,
    ⟨789, true, ((mkRat (34699) 200000))⟩,
    ⟨68, true, ((mkRat (74193) 200000))⟩,
    ⟨46, true, ((mkRat (259933) 500000))⟩,
    ⟨68, true, ((mkRat (371993) 1000000))⟩,
    ⟨368, true, ((mkRat (183919) 1000000))⟩,
    ⟨78, true, ((mkRat (67629) 125000))⟩,
    ⟨178, true, ((mkRat (14399) 31250))⟩,
    ⟨167, true, ((mkRat (182109) 1000000))⟩,
    ⟨467, true, ((mkRat (30293) 100000))⟩,
    ⟨89, true, ((mkRat (229897) 1000000))⟩,
    ⟨389, true, ((mkRat (139661) 500000))⟩,
    ⟨37, true, ((mkRat (380191) 1000000))⟩,
    ⟨48, true, ((mkRat (326771) 500000))⟩,
    ⟨137, true, ((mkRat (370731) 1000000))⟩,
    ⟨138, true, ((mkRat (70773) 100000))⟩,
    ⟨148, true, ((mkRat (186159) 500000))⟩,
    ⟨348, true, ((mkRat (567049) 1000000))⟩,
    ⟨478, true, ((mkRat (71899) 200000))⟩,
    ⟨367, true, ((mkRat (96387) 1000000))⟩,
    ⟨678, true, ((mkRat (186657) 1000000))⟩,
    ⟨168, true, ((mkRat (13939) 31250))⟩,
    ⟨468, true, ((mkRat (7016) 15625))⟩,
    ⟨689, true, ((mkRat (50551) 250000))⟩,
    ⟨146, true, ((mkRat (5002) 15625))⟩,
    ⟨349, false, ((mkRat (125749) 500000))⟩,
    ⟨789, true, ((mkRat (176813) 1000000))⟩,
    ⟨367, true, ((mkRat (19313) 200000))⟩,
    ⟨49, true, ((mkRat (166669) 500000))⟩,
    ⟨149, true, ((mkRat (188349) 1000000))⟩,
    ⟨469, true, ((mkRat (31081) 200000))⟩,
    ⟨37, true, ((mkRat (190567) 500000))⟩,
    ⟨48, true, ((mkRat (131247) 200000))⟩,
    ⟨137, true, ((mkRat (185837) 500000))⟩,
    ⟨138, true, ((mkRat (722967) 1000000))⟩,
    ⟨148, true, ((mkRat (374349) 1000000))⟩,
    ⟨468, true, ((mkRat (450609) 1000000))⟩,
    ⟨478, true, ((mkRat (362813) 1000000))⟩,
    ⟨18, true, ((mkRat (343447) 1000000))⟩,
    ⟨38, true, ((mkRat (784031) 1000000))⟩,
    ⟨347, true, ((mkRat (320441) 1000000))⟩,
    ⟨367, true, ((mkRat (12209) 125000))⟩,
    ⟨134, true, ((mkRat (108321) 200000))⟩,
    ⟨348, true, ((mkRat (284763) 500000))⟩,
    ⟨347, false, ((mkRat (433807) 1000000))⟩,
    ⟨478, false, ((mkRat (441363) 1000000))⟩,
    ⟨349, true, ((mkRat (200391) 1000000))⟩,
    ⟨49, true, ((mkRat (5311) 15625))⟩,
    ⟨149, true, ((mkRat (194089) 1000000))⟩,
    ⟨789, true, ((mkRat (177827) 1000000))⟩,
    ⟨68, true, ((mkRat (393763) 1000000))⟩,
    ⟨46, true, ((mkRat (546751) 1000000))⟩,
    ⟨178, false, ((mkRat (595629) 1000000))⟩,
    ⟨368, true, ((mkRat (189101) 1000000))⟩,
    ⟨78, true, ((mkRat (11131) 20000))⟩,
    ⟨178, true, ((mkRat (59569) 125000))⟩,
    ⟨349, true, ((mkRat (201219) 1000000))⟩,
    ⟨167, true, ((mkRat (5839) 31250))⟩,
    ⟨467, true, ((mkRat (309531) 1000000))⟩,
    ⟨89, true, ((mkRat (230987) 1000000))⟩,
    ⟨389, true, ((mkRat (7143) 25000))⟩,
    ⟨37, true, ((mkRat (382241) 1000000))⟩,
    ⟨48, true, ((mkRat (663891) 1000000))⟩,
    ⟨137, true, ((mkRat (4719) 12500))⟩,
    ⟨138, true, ((mkRat (728149) 1000000))⟩,
    ⟨148, true, ((mkRat (380089) 1000000))⟩,
    ⟨348, true, ((mkRat (579939) 1000000))⟩,
    ⟨478, true, ((mkRat (363827) 1000000))⟩,
    ⟨367, true, ((mkRat (19583) 200000))⟩,
    ⟨678, true, ((mkRat (188953) 1000000))⟩,
    ⟨168, true, ((mkRat (45859) 100000))⟩,
    ⟨468, true, ((mkRat (456803) 1000000))⟩,
    ⟨689, true, ((mkRat (103231) 500000))⟩,
    ⟨146, true, ((mkRat (168503) 500000))⟩,
    ⟨349, false, ((mkRat (250561) 1000000))⟩,
    ⟨789, true, ((mkRat (22573) 125000))⟩,
    ⟨68, false, ((mkRat (539229) 1000000))⟩,
    ⟨367, true, ((mkRat (98497) 1000000))⟩,
    ⟨49, true, ((mkRat (343129) 1000000))⟩,
    ⟨149, true, ((mkRat (49089) 250000))⟩,
    ⟨469, true, ((mkRat (80737) 500000))⟩,
    ⟨37, true, ((mkRat (191533) 500000))⟩,
    ⟨48, true, ((mkRat (166779) 250000))⟩,
    ⟨137, true, ((mkRat (75669) 200000))⟩,
    ⟨138, true, ((mkRat (740691) 1000000))⟩,
    ⟨148, true, ((mkRat (95589) 250000))⟩,
    ⟨468, true, ((mkRat (57617) 125000))⟩,
    ⟨478, true, ((mkRat (45823) 125000))⟩,
    ⟨18, true, ((mkRat (350189) 1000000))⟩,
    ⟨38, true, ((mkRat (201183) 250000))⟩,
    ⟨347, true, ((mkRat (81699) 250000))⟩,
    ⟨134, true, ((mkRat (553283) 1000000))⟩,
    ⟨348, true, ((mkRat (581143) 1000000))⟩,
    ⟨347, false, ((mkRat (210689) 500000))⟩,
    ⟨478, false, ((mkRat (86641) 200000))⟩,
    ⟨349, true, ((mkRat (205859) 1000000))⟩,
    ⟨49, true, ((mkRat (13957) 40000))⟩,
    ⟨149, true, ((mkRat (20149) 100000))⟩,
    ⟨367, true, ((mkRat (49871) 500000))⟩,
    ⟨789, true, ((mkRat (181431) 1000000))⟩,
    ⟨178, false, ((mkRat (586847) 1000000))⟩,
    ⟨68, true, ((mkRat (415589) 1000000))⟩,
    ⟨46, true, ((mkRat (114571) 200000))⟩,
    ⟨368, true, ((mkRat (2423) 12500))⟩,
    ⟨78, true, ((mkRat (570381) 1000000))⟩,
    ⟨178, true, ((mkRat (98027) 200000))⟩,
    ⟨349, true, ((mkRat (209269) 1000000))⟩,
    ⟨469, true, ((mkRat (4179) 25000))⟩,
    ⟨167, true, ((mkRat (95517) 500000))⟩,
    ⟨467, true, ((mkRat (157767) 500000))⟩,
    ⟨89, true, ((mkRat (23189) 100000))⟩,
    ⟨389, true, ((mkRat (291227) 1000000))⟩,
    ⟨37, true, ((mkRat (384311) 1000000))⟩,
    ⟨48, true, ((mkRat (134763) 200000))⟩,
    ⟨137, true, ((mkRat (11993) 31250))⟩,
    ⟨138, true, ((mkRat (74543) 100000))⟩,
    ⟨148, true, ((mkRat (38749) 100000))⟩,
    ⟨348, true, ((mkRat (74187) 125000))⟩,
    ⟨389, false, ((mkRat (343751) 1000000))⟩,
    ⟨468, true, ((mkRat (233311) 500000))⟩,
    ⟨478, true, ((mkRat (367431) 1000000))⟩,
    ⟨678, true, ((mkRat (3819) 20000))⟩,
    ⟨168, true, ((mkRat (117409) 250000))⟩,
    ⟨689, true, ((mkRat (8403) 40000))⟩,
    ⟨146, true, ((mkRat (176963) 500000))⟩,
    ⟨349, false, ((mkRat (124893) 500000))⟩,
    ⟨379, true, ((mkRat (201121) 1000000))⟩,
    ⟨789, true, ((mkRat (91921) 500000))⟩,
    ⟨68, false, ((mkRat (536877) 1000000))⟩,
    ⟨367, true, ((mkRat (25069) 250000))⟩,
    ⟨19, true, ((mkRat (222001) 1000000))⟩,
    ⟨49, true, ((mkRat (354617) 1000000))⟩,
    ⟨149, true, ((mkRat (205171) 1000000))⟩,
    ⟨369, true, ((mkRat (11621) 100000))⟩,
    ⟨469, true, ((mkRat (20989) 125000))⟩,
    ⟨37, true, ((mkRat (76969) 200000))⟩,
    ⟨48, true, ((mkRat (679507) 1000000))⟩,
    ⟨137, true, ((mkRat (38431) 100000))⟩,
    ⟨148, true, ((mkRat (391171) 1000000))⟩,
    ⟨468, true, ((mkRat (470987) 1000000))⟩,
    ⟨478, true, ((mkRat (184921) 500000))⟩,
    ⟨18, true, ((mkRat (35727) 100000))⟩,
    ⟨38, true, ((mkRat (206081) 250000))⟩,
    ⟨347, true, ((mkRat (333379) 1000000))⟩,
    ⟨238, true, ((mkRat (192563) 1000000))⟩,
    ⟨134, true, ((mkRat (283031) 500000))⟩,
    ⟨47, true, ((mkRat (892873) 1000000))⟩,
    ⟨347, false, ((mkRat (409153) 1000000))⟩,
    ⟨349, true, ((mkRat (5303) 25000))⟩,
    ⟨49, true, ((mkRat (359459) 1000000))⟩,
    ⟨149, true, ((mkRat (20993) 100000))⟩,
    ⟨367, true, ((mkRat (6357) 62500))⟩,
    ⟨789, true, ((mkRat (92293) 500000))⟩,
    ⟨347, true, ((mkRat (334007) 1000000))⟩,
    ⟨68, true, ((mkRat (438273) 1000000))⟩,
    ⟨46, true, ((mkRat (600749) 1000000))⟩,
    ⟨138, true, ((mkRat (756533) 1000000))⟩,
    ⟨178, false, ((mkRat (577533) 1000000))⟩,
    ⟨169, true, ((mkRat (41961) 125000))⟩,
    ⟨368, true, ((mkRat (49613) 250000))⟩,
    ⟨78, true, ((mkRat (584029) 1000000))⟩,
    ⟨178, true, ((mkRat (251459) 500000))⟩,
    ⟨349, true, ((mkRat (108757) 500000))⟩,
    ⟨469, true, ((mkRat (43949) 250000))⟩,
    ⟨167, true, ((mkRat (38987) 200000))⟩,
    ⟨179, true, ((mkRat (39243) 100000))⟩,
    ⟨89, true, ((mkRat (232667) 1000000))⟩,
    ⟨389, true, ((mkRat (37057) 125000))⟩,
    ⟨37, false, ((mkRat (506263) 1000000))⟩,
    ⟨38, true, ((mkRat (414147) 500000))⟩,
    ⟨38, false, ((mkRat (472013) 500000))⟩,
    ⟨48, true, ((mkRat (342563) 500000))⟩,
    ⟨137, true, ((mkRat (389647) 1000000))⟩,
    ⟨138, true, ((mkRat (11892) 15625))⟩,
    ⟨139, true, ((mkRat (272449) 500000))⟩,
    ⟨148, true, ((mkRat (39593) 100000))⟩,
    ⟨348, true, ((mkRat (60697) 100000))⟩,
    ⟨478, true, ((mkRat (185293) 500000))⟩,
    ⟨678, true, ((mkRat (96421) 500000))⟩,
    ⟨168, true, ((mkRat (486563) 1000000))⟩,
    ⟨169, true, ((mkRat (172903) 500000))⟩,
    ⟨689, true, ((mkRat (53699) 250000))⟩,
    ⟨139, false, ((mkRat (125861) 200000))⟩,
    ⟨349, false, ((mkRat (124559) 500000))⟩,
    ⟨789, true, ((mkRat (93443) 500000))⟩,
    ⟨367, true, ((mkRat (25591) 250000))⟩,
    ⟨368, false, ((mkRat (32541) 125000))⟩,
    ⟨68, false, ((mkRat (52983) 100000))⟩,
    ⟨49, true, ((mkRat (14681) 40000))⟩,
    ⟨149, true, ((mkRat (107399) 500000))⟩,
    ⟨37, true, ((mkRat (386933) 1000000))⟩,
    ⟨48, true, ((mkRat (173173) 250000))⟩,
    ⟨137, true, ((mkRat (390299) 1000000))⟩,
    ⟨148, true, ((mkRat (200399) 500000))⟩,
    ⟨468, true, ((mkRat (60449) 125000))⟩,
    ⟨478, true, ((mkRat (186443) 500000))⟩,
    ⟨18, true, ((mkRat (364949) 1000000))⟩,
    ⟨27, true, ((mkRat (240073) 1000000))⟩,
    ⟨28, true, ((mkRat (25637) 62500))⟩,
    ⟨38, true, ((mkRat (844319) 1000000))⟩,
    ⟨17, true, ((mkRat (415319) 1000000))⟩,
    ⟨347, true, ((mkRat (344739) 1000000))⟩,
    ⟨234, true, ((mkRat (142813) 500000))⟩,
    ⟨134, true, ((mkRat (579853) 1000000))⟩,
    ⟨24, false, ((mkRat (85023) 100000))⟩,
    ⟨348, true, ((mkRat (608653) 1000000))⟩,
    ⟨47, true, ((mkRat (916321) 1000000))⟩,
    ⟨347, false, ((mkRat (397203) 1000000))⟩,
    ⟨349, true, ((mkRat (11033) 50000))⟩,
    ⟨49, true, ((mkRat (186473) 500000))⟩,
    ⟨367, true, ((mkRat (104559) 1000000))⟩,
    ⟨78, true, ((mkRat (73383) 125000))⟩,
    ⟨68, true, ((mkRat (463007) 1000000))⟩,
    ⟨13, false, ((mkRat (522921) 1000000))⟩,
    ⟨368, true, ((mkRat (204053) 1000000))⟩,
    ⟨78, true, ((mkRat (299437) 500000))⟩,
    ⟨89, true, ((mkRat (46681) 200000))⟩,
    ⟨37, true, ((mkRat (48641) 125000))⟩,
    ⟨38, true, ((mkRat (858629) 1000000))⟩,
    ⟨48, true, ((mkRat (699351) 1000000))⟩]
theorem ppmp_node_rppppmStage0Records_eq : ppmp_node_rppppmStage0Records = ppmp_node_rppppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppppmStage0Area0_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area1_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area2_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area3_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area4_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area5_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area6_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area7_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area8_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area9_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area10_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area11_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area12_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area13_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area14_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area15_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area16_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area17_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area18_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area19_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area20_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area21_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area22_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area23_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area24_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area25_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area26_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area27_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area28_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area29_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area30_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area31_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area32_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area33_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area34_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area35_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area36_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area37_checked :
    ppmp_node_rppppmStage0.area.checkSlice .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records (444,2) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Area_checked :
    ppmp_node_rppppmStage0.area.check .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 2)] ppmp_node_rppppmStage0Records_eq (by decide +kernel) ppmp_node_rppppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppppmStage0Area0_checked, ppmp_node_rppppmStage0Area1_checked, ppmp_node_rppppmStage0Area2_checked, ppmp_node_rppppmStage0Area3_checked, ppmp_node_rppppmStage0Area4_checked, ppmp_node_rppppmStage0Area5_checked, ppmp_node_rppppmStage0Area6_checked, ppmp_node_rppppmStage0Area7_checked, ppmp_node_rppppmStage0Area8_checked, ppmp_node_rppppmStage0Area9_checked, ppmp_node_rppppmStage0Area10_checked, ppmp_node_rppppmStage0Area11_checked, ppmp_node_rppppmStage0Area12_checked, ppmp_node_rppppmStage0Area13_checked, ppmp_node_rppppmStage0Area14_checked, ppmp_node_rppppmStage0Area15_checked, ppmp_node_rppppmStage0Area16_checked, ppmp_node_rppppmStage0Area17_checked, ppmp_node_rppppmStage0Area18_checked, ppmp_node_rppppmStage0Area19_checked, ppmp_node_rppppmStage0Area20_checked, ppmp_node_rppppmStage0Area21_checked, ppmp_node_rppppmStage0Area22_checked, ppmp_node_rppppmStage0Area23_checked, ppmp_node_rppppmStage0Area24_checked, ppmp_node_rppppmStage0Area25_checked, ppmp_node_rppppmStage0Area26_checked, ppmp_node_rppppmStage0Area27_checked, ppmp_node_rppppmStage0Area28_checked, ppmp_node_rppppmStage0Area29_checked, ppmp_node_rppppmStage0Area30_checked, ppmp_node_rppppmStage0Area31_checked, ppmp_node_rppppmStage0Area32_checked, ppmp_node_rppppmStage0Area33_checked, ppmp_node_rppppmStage0Area34_checked, ppmp_node_rppppmStage0Area35_checked, ppmp_node_rppppmStage0Area36_checked, ppmp_node_rppppmStage0Area37_checked]

theorem ppmp_node_rppppmStage0Factors0_checked :
    (listSlice ppmp_node_rppppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Factors1_checked :
    (listSlice ppmp_node_rppppmStage0.coordinate.factors (8,4)).all (CoordinateFactor.check .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppppmStage0Factors_checked : ppmp_node_rppppmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppppmStage0Factors0_checked, ppmp_node_rppppmStage0Factors1_checked]

def ppmp_node_rppppmStage0CutData1 : List Cut := (ppmp_node_rppppmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rppppmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (25637) 62500), (mkRat (85023) 100000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (11753) 25000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppppmStage0Cut1_checked : fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0CutData1 = some ppmp_node_rppppmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rppppmStage0CutData2 : List Cut := (ppmp_node_rppppmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rppppmStage0CutBox2 : Box := [((mkRat (410373) 1000000), (mkRat (522921) 1000000)), ((mkRat (25637) 62500), (mkRat (85023) 100000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (35599) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961531) 1000000), 1), ((mkRat (11753) 25000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (181867) 200000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppppmStage0Cut2_checked : fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0CutBox1 ppmp_node_rppppmStage0CutData2 = some ppmp_node_rppppmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rppppmStage0CutData3 : List Cut := (ppmp_node_rppppmStage0.coordinate.updates.drop 10).take 4
def ppmp_node_rppppmStage0CutBox3 : Box := [((mkRat (223263) 500000), (mkRat (522921) 1000000)), ((mkRat (25637) 62500), (mkRat (85023) 100000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (129717) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961531) 1000000), 1), ((mkRat (11753) 25000), (mkRat (613113) 1000000)), ((mkRat (786799) 1000000), (mkRat (817307) 1000000)), ((mkRat (181867) 200000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppppmStage0Cut3_checked : fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0CutBox2 ppmp_node_rppppmStage0CutData3 = some ppmp_node_rppppmStage0CutBox3 := by
  decide +kernel

theorem ppmp_node_rppppmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0.coordinate.updates = some ppmp_node_rppppmStage0.coordinate.final := by
  let chunks := ppmp_node_rppppmStage0CutData1 ++ (ppmp_node_rppppmStage0CutData2 ++ (ppmp_node_rppppmStage0CutData3))
  have hUpdates : chunks = ppmp_node_rppppmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppppmStage0CutBox3 = ppmp_node_rppppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0Input updates = some ppmp_node_rppppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppppmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rppppmStage0Cut2_checked (ppmp_node_rppppmStage0Cut3_checked))))

theorem ppmp_node_rppppmStage0Coordinate_checked :
    ppmp_node_rppppmStage0.coordinate.check .ppmp ppmp_node_rppppmStage0Input ppmp_node_rppppmStage0Facts3 ppmp_node_rppppmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppppmStage0Factors_checked ppmp_node_rppppmStage0Cuts_checked

theorem ppmp_node_rppppmStage0_checked : ppmp_node_rppppmStage0.check .ppmp ppmp_node_rppppmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppppmStage0Signs_checked ppmp_node_rppppmStage0Area_checked (ppmp_node_rppppmStage0Records_eq ▸ ppmp_node_rppppmStage0Coordinate_checked)

theorem ppmp_node_rppppmEnd_checked : ppmp_node_rppppmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rppppmStage0_checked
  decide +kernel

def ppmp_node_rppppm : Branch :=
  .coordinateEnd ppmp_node_rppppmEnd

theorem ppmp_node_rppppm_checked : ppmp_node_rppppm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rppppmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rppppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
