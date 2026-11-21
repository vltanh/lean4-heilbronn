module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpppmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpppmmStage0 : Stage :=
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
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [18, 3, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (4201) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 23, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (86543) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 8⟩), [11, 46, 17, 0, 41], ⟨areaIndex (0, 1, 6), true, ((mkRat (173533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 0, 11, 5, 47], ⟨areaIndex (1, 3, 4), true, ((mkRat (36469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [21, 0, 11, 5, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 6, 25, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [22, 11, 21, 13, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (13731) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [26, 8, 29, 6, 43], ⟨areaIndex (0, 7, 9), true, ((mkRat (37083) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [13, 10, 18, 7, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (69657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [25, 15, 28, 13, 44], ⟨areaIndex (1, 7, 8), true, ((mkRat (313109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 3, 4, 6, 7⟩), [25, 27, 52, 28, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (19893) 200000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [25, 48, 55, 50, 13, 9, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (13819) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [49, 9, 21, 2, 11, 8, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (230969) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 6 9), [11, 53, 24, 2, 14, 9, 35], ⟨areaIndex (1, 6, 9), true, ((mkRat (34221) 250000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [51, 18, 29, 13, 26, 15, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (25853) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [46, 60, 18, 5, 10, 49, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (64023) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 8 9), [18, 6, 10, 12, 61, 25, 33], ⟨areaIndex (3, 7, 9), true, ((mkRat (47961) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [12, 30, 25, 16, 13, 29, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (143273) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 56, 13, 9, 46, 23, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (143907) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [49, 31, 15, 62, 13, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (20777) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [49, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (84411) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 61, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (110523) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 5, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (257439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [23, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (377569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [52, 50, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (605259) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (416969) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 11, 64], ⟨areaIndex (1, 3, 7), true, ((mkRat (329907) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [24, 11, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (80721) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [65, 18, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (44027) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [63, 54, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (375587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 61, 69, 72, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (38611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 61, 70, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (153089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 58, 11, 13, 75], ⟨areaIndex (3, 6, 8), true, ((mkRat (150941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 58, 11, 74, 25, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (155829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 77, 18, 73, 66, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (82503) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 31, 30, 29, 71, 72, 13], ⟨areaIndex (1, 3, 9), true, ((mkRat (4113) 10000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [78, 50, 57], ⟨areaIndex (0, 3, 8), true, ((mkRat (61889) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [63, 77, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (194681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [72, 67, 74, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (172873) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [84, 69, 25, 5, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (247641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [84, 11, 21, 13, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (30577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [86, 68, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (78057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 82, 28, 69, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (36539) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [13, 10, 18, 83, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (30939) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [71, 9, 21, 85, 11, 82, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (251179) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 13, 79, 0, 89, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (319231) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [67, 88, 18, 5, 10, 71, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (75801) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 79, 13, 9, 67, 23, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (89329) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [71, 31, 15, 76, 13, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (91083) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [71, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (791831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 93, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (122301) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 5, 80], ⟨areaIndex (0, 4, 9), true, ((mkRat (17387) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [87, 50, 92], ⟨areaIndex (0, 3, 8), true, ((mkRat (132737) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (437179) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 11, 94], ⟨areaIndex (1, 3, 7), true, ((mkRat (182329) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [95, 18, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (184083) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [88, 90, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (403809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [33, 18, 10, 93, 5, 100, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (165337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 93, 69, 101, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (158539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 93, 99, 13], ⟨areaIndex (3, 8, 9), true, ((mkRat (159973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 23, 9, 50, 97, 13, 102], ⟨areaIndex (1, 6, 8), true, ((mkRat (446259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 23, 9, 50, 93, 81, 95], ⟨areaIndex (1, 6, 9), true, ((mkRat (1521) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 91, 11, 13, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (38731) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 91, 11, 102, 25, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (494) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 106, 18, 81, 96, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (81421) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 31, 30, 29, 21, 23, 109], ⟨areaIndex (3, 6, 9), true, ((mkRat (104171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [109, 50, 92], ⟨areaIndex (0, 3, 8), true, ((mkRat (166431) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [109, 11, 107], ⟨areaIndex (1, 3, 8), true, ((mkRat (694183) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [112, 11, 108], ⟨areaIndex (1, 3, 9), true, ((mkRat (440531) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [88, 106, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (409087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [101, 97, 102, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (196143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [88, 69, 105, 5, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (25681) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [116, 11, 21, 114, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (77847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [118, 98, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (164021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [114, 10, 18, 113, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (32047) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [100, 9, 21, 117, 11, 82, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (65711) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 114, 110, 0, 89, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (321079) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [97, 120, 18, 5, 10, 100, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (161743) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [69, 30, 25, 98, 113, 29, 104], ⟨areaIndex (0, 7, 8), true, ((mkRat (371659) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 110, 114, 9, 97, 23, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (23033) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [100, 31, 15, 105, 114, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (46423) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [100, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (771621) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 124, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (254743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [120, 5, 111], ⟨areaIndex (0, 4, 9), true, ((mkRat (296919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [119, 50, 123], ⟨areaIndex (0, 3, 8), true, ((mkRat (334171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 122], ⟨areaIndex (1, 3, 4), true, ((mkRat (112211) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 11, 126], ⟨areaIndex (1, 3, 7), true, ((mkRat (46283) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [119, 11, 107], ⟨areaIndex (1, 3, 8), true, ((mkRat (694953) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [127, 18, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (92923) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [120, 121, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (52157) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [33, 18, 10, 124, 5, 132, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (329299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 124, 69, 133, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (159199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 124, 131, 134], ⟨areaIndex (3, 8, 9), true, ((mkRat (80317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 23, 9, 50, 129, 134, 135], ⟨areaIndex (1, 6, 8), true, ((mkRat (56533) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 23, 9, 50, 124, 115, 127], ⟨areaIndex (1, 6, 9), true, ((mkRat (127153) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 122, 11, 134, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (39239) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 122, 11, 135, 25, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (158577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 139, 18, 115, 128, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (810221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 31, 30, 29, 21, 23, 142], ⟨areaIndex (3, 6, 9), true, ((mkRat (52269) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [142, 50, 123], ⟨areaIndex (0, 3, 8), true, ((mkRat (167401) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [142, 11, 140], ⟨areaIndex (1, 3, 8), true, ((mkRat (35111) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [145, 11, 141], ⟨areaIndex (1, 3, 9), true, ((mkRat (112961) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [120, 139, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (83531) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [133, 129, 135, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (81243) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [120, 69, 138, 5, 144], ⟨areaIndex (3, 4, 7), true, ((mkRat (26253) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [149, 11, 21, 147, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (158037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [151, 130, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (21339) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [147, 10, 18, 146, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (161639) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [132, 9, 21, 150, 11, 82, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (267317) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 147, 143, 0, 125, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (162047) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [129, 153, 18, 5, 10, 132, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (335591) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [69, 30, 25, 130, 146, 29, 137], ⟨areaIndex (0, 7, 8), true, ((mkRat (75919) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 143, 147, 9, 129, 23, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (187253) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [132, 31, 15, 138, 147, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (188623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [132, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (189989) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 157, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (521591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [151, 5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (338733) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [153, 5, 144], ⟨areaIndex (0, 4, 9), true, ((mkRat (307599) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [152, 50, 156], ⟨areaIndex (0, 3, 8), true, ((mkRat (6737) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 164, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (493599) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 155], ⟨areaIndex (1, 3, 4), true, ((mkRat (453317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 11, 159], ⟨areaIndex (1, 3, 7), true, ((mkRat (373253) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [154, 148, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (706483) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [160, 18, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (374623) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [153, 154, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (425351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [33, 18, 10, 157, 5, 167, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (82193) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 157, 69, 168, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (159551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 157, 165, 169], ⟨areaIndex (3, 8, 9), true, ((mkRat (2541) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 23, 9, 50, 162, 169, 170], ⟨areaIndex (1, 6, 8), true, ((mkRat (4583) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 23, 9, 50, 157, 148, 160], ⟨areaIndex (1, 6, 9), true, ((mkRat (52061) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 23, 9, 50, 10, 174, 31], ⟨areaIndex (6, 8, 9), true, ((mkRat (105167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 155, 11, 169, 171], ⟨areaIndex (3, 6, 8), true, ((mkRat (6389) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 155, 11, 170, 25, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (158991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 178, 175, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (288591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 174, 18, 148, 161, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (807541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 174, 18, 148, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (584267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [182, 145, 176, 11, 162, 36, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (130059) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 31, 30, 29, 21, 23, 178], ⟨areaIndex (3, 6, 9), true, ((mkRat (52519) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [178, 50, 156], ⟨areaIndex (0, 3, 8), true, ((mkRat (168847) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [178, 11, 175], ⟨areaIndex (1, 3, 8), true, ((mkRat (28441) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [184, 11, 176], ⟨areaIndex (1, 3, 9), true, ((mkRat (458343) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 176, 177], ⟨areaIndex (1, 6, 8), true, ((mkRat (57309) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [153, 174, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (13323) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [168, 162, 170, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (10371) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [153, 69, 173, 5, 181], ⟨areaIndex (3, 4, 7), true, ((mkRat (266943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [189, 11, 21, 186, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (32101) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [191, 164, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (174991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [186, 10, 18, 185, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (81679) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [11, 166, 188, 5, 180, 32, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (496467) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [28, 50, 25, 195, 189, 9, 183], ⟨areaIndex (3, 4, 7), true, ((mkRat (133851) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [167, 9, 21, 190, 11, 163, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (135053) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 186, 179, 0, 158, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (327487) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [162, 193, 18, 5, 10, 167, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (342889) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [69, 30, 25, 164, 185, 29, 172], ⟨areaIndex (0, 7, 8), true, ((mkRat (384861) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 179, 186, 9, 162, 23, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (4737) 25000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [167, 31, 15, 173, 186, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (38117) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [167, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (755483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 199, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (528889) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [196, 5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (341319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [193, 5, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (157279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [192, 50, 198], ⟨areaIndex (0, 3, 8), true, ((mkRat (679561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 206, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (250279) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 197], ⟨areaIndex (1, 3, 4), true, ((mkRat (228053) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [23, 11, 201], ⟨areaIndex (1, 3, 7), true, ((mkRat (9387) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [194, 187, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (714701) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [202, 18, 31], ⟨areaIndex (1, 7, 8), true, ((mkRat (75317) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [193, 194, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (431349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [33, 18, 10, 199, 5, 209, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (82111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 199, 69, 210, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (79907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 199, 207, 211], ⟨areaIndex (3, 8, 9), true, ((mkRat (164283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 23, 9, 50, 204, 211, 212], ⟨areaIndex (1, 6, 8), true, ((mkRat (28893) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 23, 9, 50, 199, 187, 202], ⟨areaIndex (1, 6, 9), true, ((mkRat (263993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 23, 9, 50, 10, 216, 31], ⟨areaIndex (6, 8, 9), true, ((mkRat (105457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 197, 11, 211, 213], ⟨areaIndex (3, 6, 8), true, ((mkRat (161731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 197, 11, 212, 25, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (39817) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 220, 217, 11, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (14629) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 220, 217, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (284603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 216, 18, 187, 203, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (201573) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 216, 18, 187, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (36413) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [225, 184, 218, 11, 204, 36, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (129109) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [225, 184, 218, 11, 210, 215], ⟨areaIndex (3, 6, 7), true, ((mkRat (18641) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [222, 219, 18, 218, 212, 221], ⟨areaIndex (7, 8, 9), true, ((mkRat (4659) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 228, 30, 29, 21, 227, 220], ⟨areaIndex (3, 6, 9), true, ((mkRat (26359) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [227, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (188887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 227, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (345967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [220, 50, 198], ⟨areaIndex (0, 3, 8), true, ((mkRat (680787) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [227, 11, 201], ⟨areaIndex (1, 3, 7), true, ((mkRat (75137) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [220, 11, 217], ⟨areaIndex (1, 3, 8), true, ((mkRat (717019) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [229, 11, 218], ⟨areaIndex (1, 3, 9), true, ((mkRat (462429) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 218, 219], ⟨areaIndex (1, 6, 8), true, ((mkRat (9249) 20000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [202, 18, 228], ⟨areaIndex (1, 7, 8), true, ((mkRat (75353) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [193, 216, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (216137) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 30, 228], ⟨areaIndex (4, 7, 8), true, ((mkRat (13959) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [233, 204, 237, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (420661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [193, 230, 215, 5, 224], ⟨areaIndex (3, 4, 7), true, ((mkRat (269713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [238, 11, 21, 234, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (162189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [215, 11, 229, 233, 225], ⟨areaIndex (3, 6, 7), true, ((mkRat (93499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [241, 206, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (177797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [234, 10, 18, 232, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (1647) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [237, 219, 18, 221, 222], ⟨areaIndex (7, 8, 9), true, ((mkRat (23303) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [11, 208, 236, 5, 223, 32, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (502763) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [239, 50, 25, 247, 238, 9, 226], ⟨areaIndex (3, 4, 7), true, ((mkRat (135971) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [209, 9, 21, 240, 11, 205, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (54503) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 234, 221, 0, 200, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (41221) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [204, 244, 18, 5, 10, 209, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (69513) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [208, 11, 204, 21, 32, 223, 231], ⟨areaIndex (1, 4, 8), true, ((mkRat (48361) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [230, 30, 25, 206, 232, 29, 214], ⟨areaIndex (0, 7, 8), true, ((mkRat (388803) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 221, 234, 9, 204, 243, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (9559) 50000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [209, 246, 252, 215, 234, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (96479) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [209, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (376347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 251, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (106713) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [248, 5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (343439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [244, 5, 224], ⟨areaIndex (0, 4, 9), true, ((mkRat (318613) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [243, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (94517) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [242, 50, 250], ⟨areaIndex (0, 3, 8), true, ((mkRat (341763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 259, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (504613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 249], ⟨areaIndex (1, 3, 4), true, ((mkRat (91703) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [243, 11, 254], ⟨areaIndex (1, 3, 7), true, ((mkRat (377679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [245, 235, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (720129) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [255, 18, 246], ⟨areaIndex (1, 7, 8), true, ((mkRat (37917) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [244, 245, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (435497) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 30, 246], ⟨areaIndex (4, 7, 8), true, ((mkRat (69803) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 4, false⟩, [33, 18, 10, 251, 5, 263, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (2051) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 251, 260, 264, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (40033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 251, 261, 265], ⟨areaIndex (3, 8, 9), true, ((mkRat (165389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 243, 9, 50, 257, 265, 266], ⟨areaIndex (1, 6, 8), true, ((mkRat (11647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 243, 9, 50, 251, 235, 255], ⟨areaIndex (1, 6, 9), true, ((mkRat (267213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 243, 9, 50, 10, 271, 246], ⟨areaIndex (6, 8, 9), true, ((mkRat (52863) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 249, 11, 265, 267], ⟨areaIndex (3, 6, 8), true, ((mkRat (163083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 249, 11, 266, 25, 268], ⟨areaIndex (6, 7, 8), true, ((mkRat (159663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 275, 272, 11, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (9122) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 275, 272, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (281011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 271, 18, 235, 256, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (50343) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 271, 18, 235, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (290751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [280, 229, 273, 11, 257, 36, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (513753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [280, 229, 273, 11, 264, 270], ⟨areaIndex (3, 6, 7), true, ((mkRat (94089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [277, 274, 18, 273, 266, 276], ⟨areaIndex (7, 8, 9), true, ((mkRat (941) 10000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 283, 30, 29, 21, 282, 275], ⟨areaIndex (3, 6, 9), true, ((mkRat (1323) 12500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [282, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (189329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 282, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (345083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [275, 50, 250], ⟨areaIndex (0, 3, 8), true, ((mkRat (34221) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [282, 11, 254], ⟨areaIndex (1, 3, 7), true, ((mkRat (378269) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [275, 11, 272], ⟨areaIndex (1, 3, 8), true, ((mkRat (721963) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [284, 11, 273], ⟨areaIndex (1, 3, 9), true, ((mkRat (466053) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [18, 273, 274], ⟨areaIndex (1, 6, 8), true, ((mkRat (465939) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [255, 18, 283], ⟨areaIndex (1, 7, 8), true, ((mkRat (190029) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [244, 271, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (218093) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 30, 283], ⟨areaIndex (4, 7, 8), true, ((mkRat (2801) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [288, 257, 292, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (426003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [293, 11, 21, 289, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (163439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [270, 11, 284, 288, 280], ⟨areaIndex (3, 6, 7), true, ((mkRat (94459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [248, 259, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (44913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [289, 10, 18, 287, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (165711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [292, 274, 18, 276, 277], ⟨areaIndex (7, 8, 9), true, ((mkRat (94261) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [11, 262, 291, 5, 278, 32, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (254041) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [294, 50, 25, 301, 293, 9, 281], ⟨areaIndex (3, 4, 7), true, ((mkRat (17211) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [263, 9, 21, 295, 11, 258, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (27461) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 289, 276, 0, 253, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (33171) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [257, 298, 18, 5, 10, 263, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (35073) 100000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [262, 11, 257, 21, 32, 278, 286], ⟨areaIndex (1, 4, 8), true, ((mkRat (127) 1250))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [285, 30, 25, 259, 287, 29, 269], ⟨areaIndex (0, 7, 8), true, ((mkRat (24473) 62500))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 276, 289, 9, 257, 297, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (38567) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [263, 300, 306, 270, 289, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (98009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [263, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (150057) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 305, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (53673) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [302, 5, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (86289) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [298, 5, 279], ⟨areaIndex (0, 4, 9), true, ((mkRat (40159) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [297, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (94757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [296, 50, 304], ⟨areaIndex (0, 3, 8), true, ((mkRat (343359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 313, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (63409) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 303], ⟨areaIndex (1, 3, 4), true, ((mkRat (46061) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [297, 11, 308], ⟨areaIndex (1, 3, 7), true, ((mkRat (190147) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [299, 290, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (181191) 250000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [309, 18, 300], ⟨areaIndex (1, 7, 8), true, ((mkRat (383279) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [298, 299, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (438363) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 30, 300], ⟨areaIndex (4, 7, 8), true, ((mkRat (280261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 305, 314, 318, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (160553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 305, 315, 319], ⟨areaIndex (3, 8, 9), true, ((mkRat (20789) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 297, 9, 50, 311, 319, 320], ⟨areaIndex (1, 6, 8), true, ((mkRat (29387) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 297, 9, 50, 305, 290, 309], ⟨areaIndex (1, 6, 9), true, ((mkRat (270669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 297, 9, 50, 10, 324, 300], ⟨areaIndex (6, 8, 9), true, ((mkRat (21253) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 303, 11, 319, 321], ⟨areaIndex (3, 6, 8), true, ((mkRat (164141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 303, 11, 320, 25, 322], ⟨areaIndex (6, 7, 8), true, ((mkRat (16039) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [41, 328, 325, 11, 32, 5, 316], ⟨areaIndex (0, 4, 6), true, ((mkRat (64287) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 328, 325, 11, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (2331) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 328, 325, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (276699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 324, 18, 290, 310, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (160959) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 324, 18, 290, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (580579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [334, 284, 326, 11, 311, 36, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (127863) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [334, 284, 326, 11, 318, 323], ⟨areaIndex (3, 6, 7), true, ((mkRat (47523) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 4, false⟩, [331, 327, 18, 326, 317, 21, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (163143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [331, 327, 18, 326, 320, 329], ⟨areaIndex (7, 8, 9), true, ((mkRat (95487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 338, 30, 29, 21, 336, 328], ⟨areaIndex (3, 6, 9), true, ((mkRat (106203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [336, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (75923) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 336, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (172063) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [328, 50, 304], ⟨areaIndex (0, 3, 8), true, ((mkRat (34371) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [336, 11, 308], ⟨areaIndex (1, 3, 7), true, ((mkRat (380881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [328, 11, 325], ⟨areaIndex (1, 3, 8), true, ((mkRat (727333) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [339, 11, 326], ⟨areaIndex (1, 3, 9), true, ((mkRat (29367) 62500))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [309, 18, 338], ⟨areaIndex (1, 7, 8), true, ((mkRat (76901) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [298, 324, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (109741) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 30, 338], ⟨areaIndex (4, 7, 8), true, ((mkRat (281487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [343, 311, 346, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (431271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [347, 11, 21, 344, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (164589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [323, 11, 339, 343, 334], ⟨areaIndex (3, 6, 7), true, ((mkRat (95391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [302, 313, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (18153) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [344, 10, 18, 342, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (166697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [346, 327, 18, 329, 331], ⟨areaIndex (7, 8, 9), true, ((mkRat (95711) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [348, 50, 25, 330, 347, 9, 335], ⟨areaIndex (3, 4, 7), true, ((mkRat (278769) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [317, 9, 21, 349, 11, 312, 35], ⟨areaIndex (1, 4, 6), true, ((mkRat (276497) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 344, 329, 0, 307, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (333783) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [311, 352, 18, 5, 10, 317, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (5523) 15625))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [316, 11, 311, 21, 32, 332, 341], ⟨areaIndex (1, 4, 8), true, ((mkRat (53099) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [340, 30, 25, 313, 342, 29, 337], ⟨areaIndex (0, 7, 8), true, ((mkRat (395703) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 329, 344, 9, 311, 351, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (97259) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [317, 354, 359, 323, 344, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (9967) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [317, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (74819) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 358, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (33717) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [352, 5, 333], ⟨areaIndex (0, 4, 9), true, ((mkRat (323843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [351, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (9499) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [350, 50, 357], ⟨areaIndex (0, 3, 8), true, ((mkRat (689941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [30, 365, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (509843) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 356], ⟨areaIndex (1, 3, 4), true, ((mkRat (462497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [351, 11, 361], ⟨areaIndex (1, 3, 7), true, ((mkRat (382909) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [353, 345, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (729569) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 345, 18], ⟨areaIndex (3, 8, 9), false, ((mkRat (277019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [362, 18, 354], ⟨areaIndex (1, 7, 8), true, ((mkRat (388051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [352, 353, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (441227) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 30, 354], ⟨areaIndex (4, 7, 8), true, ((mkRat (281711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 358, 366, 370, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (160971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 358, 367, 371], ⟨areaIndex (3, 8, 9), true, ((mkRat (167257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 351, 9, 50, 364, 371, 373], ⟨areaIndex (1, 6, 8), true, ((mkRat (3799) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 351, 9, 50, 358, 345, 362], ⟨areaIndex (1, 6, 9), true, ((mkRat (68561) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [35, 351, 9, 50, 368, 374, 375], ⟨areaIndex (4, 6, 8), true, ((mkRat (350479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 351, 9, 50, 10, 377, 354], ⟨areaIndex (6, 8, 9), true, ((mkRat (13369) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 356, 11, 371, 374], ⟨areaIndex (3, 6, 8), true, ((mkRat (20653) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 356, 11, 373, 25, 375], ⟨areaIndex (6, 7, 8), true, ((mkRat (161269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 0, 4, true⟩, [41, 382, 378, 11, 32, 5, 368], ⟨areaIndex (0, 4, 6), true, ((mkRat (521081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 382, 378, 11, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (581667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 382, 378, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (17001) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 377, 18, 345, 363, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (402077) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 377, 18, 345, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (289817) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 8, false⟩, [388, 339, 379, 11, 364, 36, 10], ⟨areaIndex (0, 6, 8), false, ((mkRat (101861) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [388, 339, 379, 11, 370, 376], ⟨areaIndex (3, 6, 7), true, ((mkRat (19197) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 3, 4, false⟩, [385, 381, 18, 379, 369, 21, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (324037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [385, 381, 18, 379, 373, 383], ⟨areaIndex (7, 8, 9), true, ((mkRat (6071) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 392, 30, 29, 21, 390, 382], ⟨areaIndex (3, 6, 9), true, ((mkRat (13321) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [390, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (190277) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [35, 390, 9], ⟨areaIndex (0, 3, 6), false, ((mkRat (343187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [382, 50, 357], ⟨areaIndex (0, 3, 8), true, ((mkRat (43161) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [390, 11, 361], ⟨areaIndex (1, 3, 7), true, ((mkRat (383503) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [382, 11, 378], ⟨areaIndex (1, 3, 8), true, ((mkRat (733099) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [393, 11, 379], ⟨areaIndex (1, 3, 9), true, ((mkRat (118453) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [362, 18, 392], ⟨areaIndex (1, 7, 8), true, ((mkRat (97369) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [352, 377, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (441787) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [29, 30, 392], ⟨areaIndex (4, 7, 8), true, ((mkRat (4424) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [401, 11, 21, 398, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (165801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [376, 11, 393, 397, 388], ⟨areaIndex (3, 6, 7), true, ((mkRat (19267) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [44, 38, 355, 368, 5], ⟨areaIndex (4, 7, 8), false, ((mkRat (20533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [355, 365, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (183387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 378, 380, 11, 386], ⟨areaIndex (1, 4, 6), true, ((mkRat (282181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [398, 10, 18, 396, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (41937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 6, 7, 9⟩), [400, 381, 18, 383, 385], ⟨areaIndex (7, 8, 9), true, ((mkRat (48699) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [402, 50, 25, 384, 401, 9, 389], ⟨areaIndex (3, 4, 7), true, ((mkRat (282319) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 398, 383, 0, 360, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (336301) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [364, 406, 18, 5, 10, 369, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (71213) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 8), [368, 11, 364, 21, 32, 386, 395], ⟨areaIndex (1, 4, 8), true, ((mkRat (22183) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [394, 30, 25, 365, 396, 29, 391], ⟨areaIndex (0, 7, 8), true, ((mkRat (400363) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 383, 398, 9, 364, 404, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (98137) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [369, 409, 413, 376, 398, 29, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (202901) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [369, 10, 5, 18, 32, 372, 363], ⟨areaIndex (4, 8, 9), true, ((mkRat (23549) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [369, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (746303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 412, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (108413) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [406, 5, 387], ⟨areaIndex (0, 4, 9), true, ((mkRat (326341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [404, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (47613) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [403, 50, 411], ⟨areaIndex (0, 3, 8), true, ((mkRat (693671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [417, 420, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (513537) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 407], ⟨areaIndex (1, 3, 4), true, ((mkRat (468181) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [404, 11, 415], ⟨areaIndex (1, 3, 7), true, ((mkRat (385609) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [408, 399, 18], ⟨areaIndex (1, 3, 8), true, ((mkRat (4591) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [41, 399, 18], ⟨areaIndex (3, 8, 9), false, ((mkRat (273079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [416, 18, 409], ⟨areaIndex (1, 7, 8), true, ((mkRat (393299) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [406, 408, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (445331) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [29, 417, 409], ⟨areaIndex (4, 7, 8), true, ((mkRat (142297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 7, false⟩, [33, 18, 10, 412, 421, 425, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (807) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 9, 3, 8, false⟩, [33, 18, 10, 412, 422, 426], ⟨areaIndex (3, 8, 9), true, ((mkRat (33657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 8, true⟩, [35, 404, 9, 50, 419, 426, 428], ⟨areaIndex (1, 6, 8), true, ((mkRat (239933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 1, 9, true⟩, [35, 404, 9, 50, 412, 399, 416], ⟨areaIndex (1, 6, 9), true, ((mkRat (27797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [35, 404, 9, 50, 423, 429, 430], ⟨areaIndex (4, 6, 8), true, ((mkRat (354127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [35, 404, 9, 50, 10, 432, 409], ⟨areaIndex (6, 8, 9), true, ((mkRat (107739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [39, 21, 407, 11, 426, 429], ⟨areaIndex (3, 6, 8), true, ((mkRat (166507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 7, 8, false⟩, [39, 21, 407, 11, 428, 25, 430], ⟨areaIndex (6, 7, 8), true, ((mkRat (10151) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 437, 433, 11, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (18137) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 8, true⟩, [41, 437, 433, 11, 41], ⟨areaIndex (3, 6, 8), false, ((mkRat (10681) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 3, true⟩, [41, 432, 18, 399, 418, 36], ⟨areaIndex (0, 3, 9), false, ((mkRat (803529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 3, true⟩, [41, 432, 18, 399, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (289303) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 3, 7, false⟩, [442, 393, 434, 11, 425, 431], ⟨areaIndex (3, 6, 7), true, ((mkRat (96963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 7, 8, false⟩, [439, 436, 18, 434, 428, 438], ⟨areaIndex (7, 8, 9), true, ((mkRat (49517) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [405, 444, 417, 29, 21, 443, 437], ⟨areaIndex (3, 6, 9), true, ((mkRat (26761) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [437, 50, 411], ⟨areaIndex (0, 3, 8), true, ((mkRat (694377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [443, 11, 415], ⟨areaIndex (1, 3, 7), true, ((mkRat (386237) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [437, 11, 433], ⟨areaIndex (1, 3, 8), true, ((mkRat (739373) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [416, 18, 444], ⟨areaIndex (1, 7, 8), true, ((mkRat (78987) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [406, 432, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (111467) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 7, 8⟩), [447, 419, 449, 0, 41], ⟨areaIndex (0, 1, 7), true, ((mkRat (442243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 424, 4, 34], ⟨areaIndex (1, 2, 3), true, ((mkRat (79817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [20, 448, 25, 452, 40], ⟨areaIndex (2, 3, 8), true, ((mkRat (41069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 6, 8⟩), [450, 11, 21, 448, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (83631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [431, 11, 445, 447, 442], ⟨areaIndex (3, 6, 7), true, ((mkRat (97397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [410, 420, 29, 5, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (37059) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [21, 433, 435, 11, 440], ⟨areaIndex (1, 4, 6), true, ((mkRat (9077) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [448, 10, 18, 446, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (33787) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [9, 448, 438, 0, 414, 11, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (42403) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 8 9), [419, 456, 18, 5, 10, 424, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (359221) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 438, 448, 9, 419, 455, 36], ⟨areaIndex (1, 6, 7), true, ((mkRat (99127) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [424, 10, 5, 18, 32, 427, 418], ⟨areaIndex (4, 8, 9), true, ((mkRat (48149) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [424, 34, 32], ⟨areaIndex (0, 1, 3), false, ((mkRat (740619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [18, 460, 10], ⟨areaIndex (0, 1, 8), true, ((mkRat (545221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [456, 5, 441], ⟨areaIndex (0, 4, 9), true, ((mkRat (164437) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [455, 50, 9], ⟨areaIndex (0, 3, 7), true, ((mkRat (190983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [454, 50, 459], ⟨areaIndex (0, 3, 8), true, ((mkRat (139611) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [462, 465, 10], ⟨areaIndex (0, 4, 8), true, ((mkRat (129543) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [21, 11, 457], ⟨areaIndex (1, 3, 4), true, ((mkRat (29779) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [455, 11, 461], ⟨areaIndex (1, 3, 7), true, ((mkRat (388651) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 8)), [454, 11, 433], ⟨areaIndex (1, 3, 8), true, ((mkRat (23129) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [456, 458, 462], ⟨areaIndex (3, 4, 8), true, ((mkRat (14079) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 466 (0, 3, 7) true, [((mkRat (-190983) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 467 (0, 3, 8) true, [((mkRat (-139611) 200000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 463 (0, 1, 3) false, [((mkRat (740619) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 451 (0, 1, 7) false, [((mkRat (-442243) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 468 (0, 4, 8) false, [((mkRat (-129543) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 464 (0, 1, 8) false, [((mkRat (-545221) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 453 (2, 3, 8) true, [((mkRat (-41069) 250000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 470 (1, 3, 7) true, [((mkRat (-388651) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 472 (3, 4, 8) false, [((mkRat (-45329) 31250), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 471 (1, 3, 8) true, [((mkRat (-23129) 31250), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 469 (1, 3, 4) true, [((mkRat (32721) 62500), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 9, true, ((mkRat (231479) 500000))⟩,
    ⟨2, 11, true, ((mkRat (748761) 1000000))⟩,
    ⟨3, 0, false, ((mkRat (740619) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (442243) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (295089) 500000))⟩,
    ⟨6, 0, true, ((mkRat (333547) 500000))⟩,
    ⟨6, 10, true, ((mkRat (736169) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (12557) 100000))⟩,
    ⟨8, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (21651) 25000))⟩,
    ⟨10, 8, true, ((mkRat (467993) 500000))⟩,
    ⟨10, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨11, 2, false, ((mkRat (112231) 500000))⟩,
    ⟨11, 9, true, ((mkRat (123221) 250000))⟩,
    ⟨12, 11, true, ((mkRat (806671) 1000000))⟩,
    ⟨13, 2, false, ((mkRat (168809) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (473613) 500000))⟩],
    [((mkRat (333547) 500000), (mkRat (740619) 1000000)), ((mkRat (99601) 250000), (mkRat (21651) 25000)), ((mkRat (104233) 1000000), (mkRat (168809) 1000000)), ((mkRat (12557) 100000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (467993) 500000), 1), ((mkRat (123221) 250000), (mkRat (613113) 1000000)), ((mkRat (736169) 1000000), (mkRat (408623) 500000)), ((mkRat (473613) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]⟩⟩

def ppmp_node_rpppmmEnd : CoordinateLeaf := ⟨ppmp_node_rpppmmStage0, 14⟩

def ppmp_node_rpppmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpppmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpppmmStage0SignData1 : List SignStep := (ppmp_node_rpppmmStage0.signs.drop 0).take 8
def ppmp_node_rpppmmStage0Facts1 : List SFact := ppmp_node_rpppmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmmStage0Facts0
theorem ppmp_node_rpppmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts0 ppmp_node_rpppmmStage0SignData1 = some ppmp_node_rpppmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rpppmmStage0SignData2 : List SignStep := (ppmp_node_rpppmmStage0.signs.drop 8).take 8
def ppmp_node_rpppmmStage0Facts2 : List SFact := ppmp_node_rpppmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmmStage0Facts1
theorem ppmp_node_rpppmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts1 ppmp_node_rpppmmStage0SignData2 = some ppmp_node_rpppmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rpppmmStage0SignData3 : List SignStep := (ppmp_node_rpppmmStage0.signs.drop 16).take 6
def ppmp_node_rpppmmStage0Facts3 : List SFact := ppmp_node_rpppmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpppmmStage0Facts2
theorem ppmp_node_rpppmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts2 ppmp_node_rpppmmStage0SignData3 = some ppmp_node_rpppmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts0 ppmp_node_rpppmmStage0.signs = some ppmp_node_rpppmmStage0Facts3 := by
  let chunks := ppmp_node_rpppmmStage0SignData1 ++ (ppmp_node_rpppmmStage0SignData2 ++ (ppmp_node_rpppmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rpppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts0 steps = some ppmp_node_rpppmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rpppmmStage0Signs1_checked (replaySigns_compose ppmp_node_rpppmmStage0Signs2_checked (ppmp_node_rpppmmStage0Signs3_checked)))

theorem ppmp_node_rpppmmStage0Seeds0_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds1_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds2_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds3_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds4_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds5_checked :
    (listSlice ppmp_node_rpppmmStage0.area.seeds (40,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Seeds_checked : ppmp_node_rpppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppmmStage0Seeds0_checked, ppmp_node_rpppmmStage0Seeds1_checked, ppmp_node_rpppmmStage0Seeds2_checked, ppmp_node_rpppmmStage0Seeds3_checked, ppmp_node_rpppmmStage0Seeds4_checked, ppmp_node_rpppmmStage0Seeds5_checked]

def ppmp_node_rpppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨18, true, ((mkRat (4201) 12500))⟩,
    ⟨36, false, ((mkRat (86543) 250000))⟩,
    ⟨16, true, ((mkRat (173533) 1000000))⟩,
    ⟨134, true, ((mkRat (36469) 100000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨368, true, ((mkRat (13731) 100000))⟩,
    ⟨79, true, ((mkRat (37083) 200000))⟩,
    ⟨389, true, ((mkRat (69657) 500000))⟩,
    ⟨178, true, ((mkRat (313109) 1000000))⟩,
    ⟨678, true, ((mkRat (19893) 200000))⟩,
    ⟨68, true, ((mkRat (13819) 50000))⟩,
    ⟨146, true, ((mkRat (230969) 1000000))⟩,
    ⟨169, true, ((mkRat (34221) 250000))⟩,
    ⟨349, true, ((mkRat (25853) 200000))⟩,
    ⟨19, true, ((mkRat (64023) 250000))⟩,
    ⟨379, true, ((mkRat (47961) 500000))⟩,
    ⟨349, true, ((mkRat (143273) 1000000))⟩,
    ⟨167, true, ((mkRat (143907) 1000000))⟩,
    ⟨179, true, ((mkRat (20777) 125000))⟩,
    ⟨13, false, ((mkRat (84411) 100000))⟩,
    ⟨18, true, ((mkRat (110523) 250000))⟩,
    ⟨49, true, ((mkRat (257439) 1000000))⟩,
    ⟨37, true, ((mkRat (377569) 1000000))⟩,
    ⟨38, true, ((mkRat (605259) 1000000))⟩,
    ⟨134, true, ((mkRat (416969) 1000000))⟩,
    ⟨137, true, ((mkRat (329907) 1000000))⟩,
    ⟨139, true, ((mkRat (80721) 250000))⟩,
    ⟨178, true, ((mkRat (44027) 125000))⟩,
    ⟨348, true, ((mkRat (375587) 1000000))⟩,
    ⟨379, true, ((mkRat (38611) 250000))⟩,
    ⟨389, true, ((mkRat (153089) 1000000))⟩,
    ⟨368, true, ((mkRat (150941) 1000000))⟩,
    ⟨678, true, ((mkRat (155829) 1000000))⟩,
    ⟨39, false, ((mkRat (82503) 100000))⟩,
    ⟨139, true, ((mkRat (4113) 10000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨38, true, ((mkRat (61889) 100000))⟩,
    ⟨348, true, ((mkRat (194681) 500000))⟩,
    ⟨17, true, ((mkRat (172873) 500000))⟩,
    ⟨347, true, ((mkRat (247641) 1000000))⟩,
    ⟨368, true, ((mkRat (30577) 200000))⟩,
    ⟨349, true, ((mkRat (78057) 500000))⟩,
    ⟨78, true, ((mkRat (36539) 100000))⟩,
    ⟨389, true, ((mkRat (30939) 200000))⟩,
    ⟨146, true, ((mkRat (251179) 1000000))⟩,
    ⟨68, true, ((mkRat (319231) 1000000))⟩,
    ⟨19, true, ((mkRat (75801) 250000))⟩,
    ⟨167, true, ((mkRat (89329) 500000))⟩,
    ⟨179, true, ((mkRat (91083) 500000))⟩,
    ⟨13, false, ((mkRat (791831) 1000000))⟩,
    ⟨18, true, ((mkRat (122301) 250000))⟩,
    ⟨49, true, ((mkRat (17387) 62500))⟩,
    ⟨38, true, ((mkRat (132737) 200000))⟩,
    ⟨134, true, ((mkRat (437179) 1000000))⟩,
    ⟨137, true, ((mkRat (182329) 500000))⟩,
    ⟨178, true, ((mkRat (184083) 500000))⟩,
    ⟨348, true, ((mkRat (403809) 1000000))⟩,
    ⟨349, false, ((mkRat (165337) 500000))⟩,
    ⟨379, true, ((mkRat (158539) 1000000))⟩,
    ⟨389, true, ((mkRat (159973) 1000000))⟩,
    ⟨168, true, ((mkRat (446259) 1000000))⟩,
    ⟨169, true, ((mkRat (1521) 6250))⟩,
    ⟨368, true, ((mkRat (38731) 250000))⟩,
    ⟨678, true, ((mkRat (494) 3125))⟩,
    ⟨39, false, ((mkRat (81421) 100000))⟩,
    ⟨369, true, ((mkRat (104171) 1000000))⟩,
    ⟨38, true, ((mkRat (166431) 250000))⟩,
    ⟨138, true, ((mkRat (694183) 1000000))⟩,
    ⟨139, true, ((mkRat (440531) 1000000))⟩,
    ⟨348, true, ((mkRat (409087) 1000000))⟩,
    ⟨17, true, ((mkRat (196143) 500000))⟩,
    ⟨347, true, ((mkRat (25681) 100000))⟩,
    ⟨368, true, ((mkRat (77847) 500000))⟩,
    ⟨349, true, ((mkRat (164021) 1000000))⟩,
    ⟨389, true, ((mkRat (32047) 200000))⟩,
    ⟨146, true, ((mkRat (65711) 250000))⟩,
    ⟨68, true, ((mkRat (321079) 1000000))⟩,
    ⟨19, true, ((mkRat (161743) 500000))⟩,
    ⟨78, true, ((mkRat (371659) 1000000))⟩,
    ⟨167, true, ((mkRat (23033) 125000))⟩,
    ⟨179, true, ((mkRat (46423) 250000))⟩,
    ⟨13, false, ((mkRat (771621) 1000000))⟩,
    ⟨18, true, ((mkRat (254743) 500000))⟩,
    ⟨49, true, ((mkRat (296919) 1000000))⟩,
    ⟨38, true, ((mkRat (334171) 500000))⟩,
    ⟨134, true, ((mkRat (112211) 250000))⟩,
    ⟨137, true, ((mkRat (46283) 125000))⟩,
    ⟨138, true, ((mkRat (694953) 1000000))⟩,
    ⟨178, true, ((mkRat (92923) 250000))⟩,
    ⟨348, true, ((mkRat (52157) 125000))⟩,
    ⟨349, false, ((mkRat (329299) 1000000))⟩,
    ⟨379, true, ((mkRat (159199) 1000000))⟩,
    ⟨389, true, ((mkRat (80317) 500000))⟩,
    ⟨168, true, ((mkRat (56533) 125000))⟩,
    ⟨169, true, ((mkRat (127153) 500000))⟩,
    ⟨368, true, ((mkRat (39239) 250000))⟩,
    ⟨678, true, ((mkRat (158577) 1000000))⟩,
    ⟨39, false, ((mkRat (810221) 1000000))⟩,
    ⟨369, true, ((mkRat (52269) 500000))⟩,
    ⟨38, true, ((mkRat (167401) 250000))⟩,
    ⟨138, true, ((mkRat (35111) 50000))⟩,
    ⟨139, true, ((mkRat (112961) 250000))⟩,
    ⟨348, true, ((mkRat (83531) 200000))⟩,
    ⟨17, true, ((mkRat (81243) 200000))⟩,
    ⟨347, true, ((mkRat (26253) 100000))⟩,
    ⟨368, true, ((mkRat (158037) 1000000))⟩,
    ⟨349, true, ((mkRat (21339) 125000))⟩,
    ⟨389, true, ((mkRat (161639) 1000000))⟩,
    ⟨146, true, ((mkRat (267317) 1000000))⟩,
    ⟨68, true, ((mkRat (162047) 500000))⟩,
    ⟨19, true, ((mkRat (335591) 1000000))⟩,
    ⟨78, true, ((mkRat (75919) 200000))⟩,
    ⟨167, true, ((mkRat (187253) 1000000))⟩,
    ⟨179, true, ((mkRat (188623) 1000000))⟩,
    ⟨13, false, ((mkRat (189989) 250000))⟩,
    ⟨18, true, ((mkRat (521591) 1000000))⟩,
    ⟨47, true, ((mkRat (338733) 500000))⟩,
    ⟨49, true, ((mkRat (307599) 1000000))⟩,
    ⟨38, true, ((mkRat (6737) 10000))⟩,
    ⟨48, true, ((mkRat (493599) 1000000))⟩,
    ⟨134, true, ((mkRat (453317) 1000000))⟩,
    ⟨137, true, ((mkRat (373253) 1000000))⟩,
    ⟨138, true, ((mkRat (706483) 1000000))⟩,
    ⟨178, true, ((mkRat (374623) 1000000))⟩,
    ⟨348, true, ((mkRat (425351) 1000000))⟩,
    ⟨349, false, ((mkRat (82193) 250000))⟩,
    ⟨379, true, ((mkRat (159551) 1000000))⟩,
    ⟨389, true, ((mkRat (2541) 15625))⟩,
    ⟨168, true, ((mkRat (4583) 10000))⟩,
    ⟨169, true, ((mkRat (52061) 200000))⟩,
    ⟨689, true, ((mkRat (105167) 1000000))⟩,
    ⟨368, true, ((mkRat (6389) 40000))⟩,
    ⟨678, true, ((mkRat (158991) 1000000))⟩,
    ⟨368, false, ((mkRat (288591) 1000000))⟩,
    ⟨39, false, ((mkRat (807541) 1000000))⟩,
    ⟨139, false, ((mkRat (584267) 1000000))⟩,
    ⟨68, false, ((mkRat (130059) 250000))⟩,
    ⟨369, true, ((mkRat (52519) 500000))⟩,
    ⟨38, true, ((mkRat (168847) 250000))⟩,
    ⟨138, true, ((mkRat (28441) 40000))⟩,
    ⟨139, true, ((mkRat (458343) 1000000))⟩,
    ⟨168, true, ((mkRat (57309) 125000))⟩,
    ⟨348, true, ((mkRat (13323) 31250))⟩,
    ⟨17, true, ((mkRat (10371) 25000))⟩,
    ⟨347, true, ((mkRat (266943) 1000000))⟩,
    ⟨368, true, ((mkRat (32101) 200000))⟩,
    ⟨349, true, ((mkRat (174991) 1000000))⟩,
    ⟨389, true, ((mkRat (81679) 500000))⟩,
    ⟨46, true, ((mkRat (496467) 1000000))⟩,
    ⟨347, true, ((mkRat (133851) 500000))⟩,
    ⟨146, true, ((mkRat (135053) 500000))⟩,
    ⟨68, true, ((mkRat (327487) 1000000))⟩,
    ⟨19, true, ((mkRat (342889) 1000000))⟩,
    ⟨78, true, ((mkRat (384861) 1000000))⟩,
    ⟨167, true, ((mkRat (4737) 25000))⟩,
    ⟨179, true, ((mkRat (38117) 200000))⟩,
    ⟨13, false, ((mkRat (755483) 1000000))⟩,
    ⟨18, true, ((mkRat (528889) 1000000))⟩,
    ⟨47, true, ((mkRat (341319) 500000))⟩,
    ⟨49, true, ((mkRat (157279) 500000))⟩,
    ⟨38, true, ((mkRat (679561) 1000000))⟩,
    ⟨48, true, ((mkRat (250279) 500000))⟩,
    ⟨134, true, ((mkRat (228053) 500000))⟩,
    ⟨137, true, ((mkRat (9387) 25000))⟩,
    ⟨138, true, ((mkRat (714701) 1000000))⟩,
    ⟨178, true, ((mkRat (75317) 200000))⟩,
    ⟨348, true, ((mkRat (431349) 1000000))⟩,
    ⟨349, false, ((mkRat (82111) 250000))⟩,
    ⟨379, true, ((mkRat (79907) 500000))⟩,
    ⟨389, true, ((mkRat (164283) 1000000))⟩,
    ⟨168, true, ((mkRat (28893) 62500))⟩,
    ⟨169, true, ((mkRat (263993) 1000000))⟩,
    ⟨689, true, ((mkRat (105457) 1000000))⟩,
    ⟨368, true, ((mkRat (161731) 1000000))⟩,
    ⟨678, true, ((mkRat (39817) 250000))⟩,
    ⟨168, false, ((mkRat (14629) 25000))⟩,
    ⟨368, false, ((mkRat (284603) 1000000))⟩,
    ⟨39, false, ((mkRat (201573) 250000))⟩,
    ⟨139, false, ((mkRat (36413) 62500))⟩,
    ⟨68, false, ((mkRat (129109) 250000))⟩,
    ⟨367, true, ((mkRat (18641) 200000))⟩,
    ⟨789, true, ((mkRat (4659) 50000))⟩,
    ⟨369, true, ((mkRat (26359) 250000))⟩,
    ⟨37, true, ((mkRat (188887) 500000))⟩,
    ⟨36, false, ((mkRat (345967) 1000000))⟩,
    ⟨38, true, ((mkRat (680787) 1000000))⟩,
    ⟨137, true, ((mkRat (75137) 200000))⟩,
    ⟨138, true, ((mkRat (717019) 1000000))⟩,
    ⟨139, true, ((mkRat (462429) 1000000))⟩,
    ⟨168, true, ((mkRat (9249) 20000))⟩,
    ⟨178, true, ((mkRat (75353) 200000))⟩,
    ⟨348, true, ((mkRat (216137) 500000))⟩,
    ⟨478, true, ((mkRat (13959) 50000))⟩,
    ⟨17, true, ((mkRat (420661) 1000000))⟩,
    ⟨347, true, ((mkRat (269713) 1000000))⟩,
    ⟨368, true, ((mkRat (162189) 1000000))⟩,
    ⟨367, true, ((mkRat (93499) 1000000))⟩,
    ⟨349, true, ((mkRat (177797) 1000000))⟩,
    ⟨389, true, ((mkRat (1647) 10000))⟩,
    ⟨789, true, ((mkRat (23303) 250000))⟩,
    ⟨46, true, ((mkRat (502763) 1000000))⟩,
    ⟨347, true, ((mkRat (135971) 500000))⟩,
    ⟨146, true, ((mkRat (54503) 200000))⟩,
    ⟨68, true, ((mkRat (41221) 125000))⟩,
    ⟨19, true, ((mkRat (69513) 200000))⟩,
    ⟨148, true, ((mkRat (48361) 500000))⟩,
    ⟨78, true, ((mkRat (388803) 1000000))⟩,
    ⟨167, true, ((mkRat (9559) 50000))⟩,
    ⟨179, true, ((mkRat (96479) 500000))⟩,
    ⟨13, false, ((mkRat (376347) 500000))⟩,
    ⟨18, true, ((mkRat (106713) 200000))⟩,
    ⟨47, true, ((mkRat (343439) 500000))⟩,
    ⟨49, true, ((mkRat (318613) 1000000))⟩,
    ⟨37, true, ((mkRat (94517) 250000))⟩,
    ⟨38, true, ((mkRat (341763) 500000))⟩,
    ⟨48, true, ((mkRat (504613) 1000000))⟩,
    ⟨134, true, ((mkRat (91703) 200000))⟩,
    ⟨137, true, ((mkRat (377679) 1000000))⟩,
    ⟨138, true, ((mkRat (720129) 1000000))⟩,
    ⟨178, true, ((mkRat (37917) 100000))⟩,
    ⟨348, true, ((mkRat (435497) 1000000))⟩,
    ⟨478, true, ((mkRat (69803) 250000))⟩,
    ⟨349, false, ((mkRat (2051) 6250))⟩,
    ⟨379, true, ((mkRat (40033) 250000))⟩,
    ⟨389, true, ((mkRat (165389) 1000000))⟩,
    ⟨168, true, ((mkRat (11647) 25000))⟩,
    ⟨169, true, ((mkRat (267213) 1000000))⟩,
    ⟨689, true, ((mkRat (52863) 500000))⟩,
    ⟨368, true, ((mkRat (163083) 1000000))⟩,
    ⟨678, true, ((mkRat (159663) 1000000))⟩,
    ⟨168, false, ((mkRat (9122) 15625))⟩,
    ⟨368, false, ((mkRat (281011) 1000000))⟩,
    ⟨39, false, ((mkRat (50343) 62500))⟩,
    ⟨139, false, ((mkRat (290751) 500000))⟩,
    ⟨68, false, ((mkRat (513753) 1000000))⟩,
    ⟨367, true, ((mkRat (94089) 1000000))⟩,
    ⟨789, true, ((mkRat (941) 10000))⟩,
    ⟨369, true, ((mkRat (1323) 12500))⟩,
    ⟨37, true, ((mkRat (189329) 500000))⟩,
    ⟨36, false, ((mkRat (345083) 1000000))⟩,
    ⟨38, true, ((mkRat (34221) 50000))⟩,
    ⟨137, true, ((mkRat (378269) 1000000))⟩,
    ⟨138, true, ((mkRat (721963) 1000000))⟩,
    ⟨139, true, ((mkRat (466053) 1000000))⟩,
    ⟨168, true, ((mkRat (465939) 1000000))⟩,
    ⟨178, true, ((mkRat (190029) 500000))⟩,
    ⟨348, true, ((mkRat (218093) 500000))⟩,
    ⟨478, true, ((mkRat (2801) 10000))⟩,
    ⟨17, true, ((mkRat (426003) 1000000))⟩,
    ⟨368, true, ((mkRat (163439) 1000000))⟩,
    ⟨367, true, ((mkRat (94459) 1000000))⟩,
    ⟨349, true, ((mkRat (44913) 250000))⟩,
    ⟨389, true, ((mkRat (165711) 1000000))⟩,
    ⟨789, true, ((mkRat (94261) 1000000))⟩,
    ⟨46, true, ((mkRat (254041) 500000))⟩,
    ⟨347, true, ((mkRat (17211) 62500))⟩,
    ⟨146, true, ((mkRat (27461) 100000))⟩,
    ⟨68, true, ((mkRat (33171) 100000))⟩,
    ⟨19, true, ((mkRat (35073) 100000))⟩,
    ⟨148, true, ((mkRat (127) 1250))⟩,
    ⟨78, true, ((mkRat (24473) 62500))⟩,
    ⟨167, true, ((mkRat (38567) 200000))⟩,
    ⟨179, true, ((mkRat (98009) 500000))⟩,
    ⟨13, false, ((mkRat (150057) 200000))⟩,
    ⟨18, true, ((mkRat (53673) 100000))⟩,
    ⟨47, true, ((mkRat (86289) 125000))⟩,
    ⟨49, true, ((mkRat (40159) 125000))⟩,
    ⟨37, true, ((mkRat (94757) 250000))⟩,
    ⟨38, true, ((mkRat (343359) 500000))⟩,
    ⟨48, true, ((mkRat (63409) 125000))⟩,
    ⟨134, true, ((mkRat (46061) 100000))⟩,
    ⟨137, true, ((mkRat (190147) 500000))⟩,
    ⟨138, true, ((mkRat (181191) 250000))⟩,
    ⟨178, true, ((mkRat (383279) 1000000))⟩,
    ⟨348, true, ((mkRat (438363) 1000000))⟩,
    ⟨478, true, ((mkRat (280261) 1000000))⟩,
    ⟨379, true, ((mkRat (160553) 1000000))⟩,
    ⟨389, true, ((mkRat (20789) 125000))⟩,
    ⟨168, true, ((mkRat (29387) 62500))⟩,
    ⟨169, true, ((mkRat (270669) 1000000))⟩,
    ⟨689, true, ((mkRat (21253) 200000))⟩,
    ⟨368, true, ((mkRat (164141) 1000000))⟩,
    ⟨678, true, ((mkRat (16039) 100000))⟩,
    ⟨46, true, ((mkRat (64287) 125000))⟩,
    ⟨168, false, ((mkRat (2331) 4000))⟩,
    ⟨368, false, ((mkRat (276699) 1000000))⟩,
    ⟨39, false, ((mkRat (160959) 200000))⟩,
    ⟨139, false, ((mkRat (580579) 1000000))⟩,
    ⟨68, false, ((mkRat (127863) 250000))⟩,
    ⟨367, true, ((mkRat (47523) 500000))⟩,
    ⟨349, false, ((mkRat (163143) 500000))⟩,
    ⟨789, true, ((mkRat (95487) 1000000))⟩,
    ⟨369, true, ((mkRat (106203) 1000000))⟩,
    ⟨37, true, ((mkRat (75923) 200000))⟩,
    ⟨36, false, ((mkRat (172063) 500000))⟩,
    ⟨38, true, ((mkRat (34371) 50000))⟩,
    ⟨137, true, ((mkRat (380881) 1000000))⟩,
    ⟨138, true, ((mkRat (727333) 1000000))⟩,
    ⟨139, true, ((mkRat (29367) 62500))⟩,
    ⟨178, true, ((mkRat (76901) 200000))⟩,
    ⟨348, true, ((mkRat (109741) 250000))⟩,
    ⟨478, true, ((mkRat (281487) 1000000))⟩,
    ⟨17, true, ((mkRat (431271) 1000000))⟩,
    ⟨368, true, ((mkRat (164589) 1000000))⟩,
    ⟨367, true, ((mkRat (95391) 1000000))⟩,
    ⟨349, true, ((mkRat (18153) 100000))⟩,
    ⟨389, true, ((mkRat (166697) 1000000))⟩,
    ⟨789, true, ((mkRat (95711) 1000000))⟩,
    ⟨347, true, ((mkRat (278769) 1000000))⟩,
    ⟨146, true, ((mkRat (276497) 1000000))⟩,
    ⟨68, true, ((mkRat (333783) 1000000))⟩,
    ⟨19, true, ((mkRat (5523) 15625))⟩,
    ⟨148, true, ((mkRat (53099) 500000))⟩,
    ⟨78, true, ((mkRat (395703) 1000000))⟩,
    ⟨167, true, ((mkRat (97259) 500000))⟩,
    ⟨179, true, ((mkRat (9967) 50000))⟩,
    ⟨13, false, ((mkRat (74819) 100000))⟩,
    ⟨18, true, ((mkRat (33717) 62500))⟩,
    ⟨49, true, ((mkRat (323843) 1000000))⟩,
    ⟨37, true, ((mkRat (9499) 25000))⟩,
    ⟨38, true, ((mkRat (689941) 1000000))⟩,
    ⟨48, true, ((mkRat (509843) 1000000))⟩,
    ⟨134, true, ((mkRat (462497) 1000000))⟩,
    ⟨137, true, ((mkRat (382909) 1000000))⟩,
    ⟨138, true, ((mkRat (729569) 1000000))⟩,
    ⟨389, false, ((mkRat (277019) 1000000))⟩,
    ⟨178, true, ((mkRat (388051) 1000000))⟩,
    ⟨348, true, ((mkRat (441227) 1000000))⟩,
    ⟨478, true, ((mkRat (281711) 1000000))⟩,
    ⟨379, true, ((mkRat (160971) 1000000))⟩,
    ⟨389, true, ((mkRat (167257) 1000000))⟩,
    ⟨168, true, ((mkRat (3799) 8000))⟩,
    ⟨169, true, ((mkRat (68561) 250000))⟩,
    ⟨468, true, ((mkRat (350479) 1000000))⟩,
    ⟨689, true, ((mkRat (13369) 125000))⟩,
    ⟨368, true, ((mkRat (20653) 125000))⟩,
    ⟨678, true, ((mkRat (161269) 1000000))⟩,
    ⟨46, true, ((mkRat (521081) 1000000))⟩,
    ⟨168, false, ((mkRat (581667) 1000000))⟩,
    ⟨368, false, ((mkRat (17001) 62500))⟩,
    ⟨39, false, ((mkRat (402077) 500000))⟩,
    ⟨139, false, ((mkRat (289817) 500000))⟩,
    ⟨68, false, ((mkRat (101861) 200000))⟩,
    ⟨367, true, ((mkRat (19197) 200000))⟩,
    ⟨349, false, ((mkRat (324037) 1000000))⟩,
    ⟨789, true, ((mkRat (6071) 62500))⟩,
    ⟨369, true, ((mkRat (13321) 125000))⟩,
    ⟨37, true, ((mkRat (190277) 500000))⟩,
    ⟨36, false, ((mkRat (343187) 1000000))⟩,
    ⟨38, true, ((mkRat (43161) 62500))⟩,
    ⟨137, true, ((mkRat (383503) 1000000))⟩,
    ⟨138, true, ((mkRat (733099) 1000000))⟩,
    ⟨139, true, ((mkRat (118453) 250000))⟩,
    ⟨178, true, ((mkRat (97369) 250000))⟩,
    ⟨348, true, ((mkRat (441787) 1000000))⟩,
    ⟨478, true, ((mkRat (4424) 15625))⟩,
    ⟨368, true, ((mkRat (165801) 1000000))⟩,
    ⟨367, true, ((mkRat (19267) 200000))⟩,
    ⟨478, false, ((mkRat (20533) 40000))⟩,
    ⟨349, true, ((mkRat (183387) 1000000))⟩,
    ⟨146, true, ((mkRat (282181) 1000000))⟩,
    ⟨389, true, ((mkRat (41937) 250000))⟩,
    ⟨789, true, ((mkRat (48699) 500000))⟩,
    ⟨347, true, ((mkRat (282319) 1000000))⟩,
    ⟨68, true, ((mkRat (336301) 1000000))⟩,
    ⟨19, true, ((mkRat (71213) 200000))⟩,
    ⟨148, true, ((mkRat (22183) 200000))⟩,
    ⟨78, true, ((mkRat (400363) 1000000))⟩,
    ⟨167, true, ((mkRat (98137) 500000))⟩,
    ⟨179, true, ((mkRat (202901) 1000000))⟩,
    ⟨489, true, ((mkRat (23549) 250000))⟩,
    ⟨13, false, ((mkRat (746303) 1000000))⟩,
    ⟨18, true, ((mkRat (108413) 200000))⟩,
    ⟨49, true, ((mkRat (326341) 1000000))⟩,
    ⟨37, true, ((mkRat (47613) 125000))⟩,
    ⟨38, true, ((mkRat (693671) 1000000))⟩,
    ⟨48, true, ((mkRat (513537) 1000000))⟩,
    ⟨134, true, ((mkRat (468181) 1000000))⟩,
    ⟨137, true, ((mkRat (385609) 1000000))⟩,
    ⟨138, true, ((mkRat (4591) 6250))⟩,
    ⟨389, false, ((mkRat (273079) 1000000))⟩,
    ⟨178, true, ((mkRat (393299) 1000000))⟩,
    ⟨348, true, ((mkRat (445331) 1000000))⟩,
    ⟨478, true, ((mkRat (142297) 500000))⟩,
    ⟨379, true, ((mkRat (807) 5000))⟩,
    ⟨389, true, ((mkRat (33657) 200000))⟩,
    ⟨168, true, ((mkRat (239933) 500000))⟩,
    ⟨169, true, ((mkRat (27797) 100000))⟩,
    ⟨468, true, ((mkRat (354127) 1000000))⟩,
    ⟨689, true, ((mkRat (107739) 1000000))⟩,
    ⟨368, true, ((mkRat (166507) 1000000))⟩,
    ⟨678, true, ((mkRat (10151) 62500))⟩,
    ⟨168, false, ((mkRat (18137) 31250))⟩,
    ⟨368, false, ((mkRat (10681) 40000))⟩,
    ⟨39, false, ((mkRat (803529) 1000000))⟩,
    ⟨139, false, ((mkRat (289303) 500000))⟩,
    ⟨367, true, ((mkRat (96963) 1000000))⟩,
    ⟨789, true, ((mkRat (49517) 500000))⟩,
    ⟨369, true, ((mkRat (26761) 250000))⟩,
    ⟨38, true, ((mkRat (694377) 1000000))⟩,
    ⟨137, true, ((mkRat (386237) 1000000))⟩,
    ⟨138, true, ((mkRat (739373) 1000000))⟩,
    ⟨178, true, ((mkRat (78987) 200000))⟩,
    ⟨348, true, ((mkRat (111467) 250000))⟩,
    ⟨17, true, ((mkRat (442243) 1000000))⟩,
    ⟨123, true, ((mkRat (79817) 500000))⟩,
    ⟨238, true, ((mkRat (41069) 250000))⟩,
    ⟨368, true, ((mkRat (83631) 500000))⟩,
    ⟨367, true, ((mkRat (97397) 1000000))⟩,
    ⟨349, true, ((mkRat (37059) 200000))⟩,
    ⟨146, true, ((mkRat (9077) 31250))⟩,
    ⟨389, true, ((mkRat (33787) 200000))⟩,
    ⟨68, true, ((mkRat (42403) 125000))⟩,
    ⟨19, true, ((mkRat (359221) 1000000))⟩,
    ⟨167, true, ((mkRat (99127) 500000))⟩,
    ⟨489, true, ((mkRat (48149) 500000))⟩,
    ⟨13, false, ((mkRat (740619) 1000000))⟩,
    ⟨18, true, ((mkRat (545221) 1000000))⟩,
    ⟨49, true, ((mkRat (164437) 500000))⟩,
    ⟨37, true, ((mkRat (190983) 500000))⟩,
    ⟨38, true, ((mkRat (139611) 200000))⟩,
    ⟨48, true, ((mkRat (129543) 250000))⟩,
    ⟨134, true, ((mkRat (29779) 62500))⟩,
    ⟨137, true, ((mkRat (388651) 1000000))⟩,
    ⟨138, true, ((mkRat (23129) 31250))⟩,
    ⟨348, true, ((mkRat (14079) 31250))⟩]
theorem ppmp_node_rpppmmStage0Records_eq : ppmp_node_rpppmmStage0Records = ppmp_node_rpppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpppmmStage0Area0_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area1_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area2_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area3_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area4_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area5_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area6_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area7_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area8_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area9_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area10_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area11_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area12_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area13_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area14_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area15_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area16_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area17_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area18_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area19_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area20_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area21_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area22_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area23_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area24_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area25_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area26_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area27_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area28_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area29_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area30_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area31_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area32_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area33_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area34_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area35_checked :
    ppmp_node_rpppmmStage0.area.checkSlice .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records (420,7) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Area_checked :
    ppmp_node_rpppmmStage0.area.check .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 7)] ppmp_node_rpppmmStage0Records_eq (by decide +kernel) ppmp_node_rpppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppmmStage0Area0_checked, ppmp_node_rpppmmStage0Area1_checked, ppmp_node_rpppmmStage0Area2_checked, ppmp_node_rpppmmStage0Area3_checked, ppmp_node_rpppmmStage0Area4_checked, ppmp_node_rpppmmStage0Area5_checked, ppmp_node_rpppmmStage0Area6_checked, ppmp_node_rpppmmStage0Area7_checked, ppmp_node_rpppmmStage0Area8_checked, ppmp_node_rpppmmStage0Area9_checked, ppmp_node_rpppmmStage0Area10_checked, ppmp_node_rpppmmStage0Area11_checked, ppmp_node_rpppmmStage0Area12_checked, ppmp_node_rpppmmStage0Area13_checked, ppmp_node_rpppmmStage0Area14_checked, ppmp_node_rpppmmStage0Area15_checked, ppmp_node_rpppmmStage0Area16_checked, ppmp_node_rpppmmStage0Area17_checked, ppmp_node_rpppmmStage0Area18_checked, ppmp_node_rpppmmStage0Area19_checked, ppmp_node_rpppmmStage0Area20_checked, ppmp_node_rpppmmStage0Area21_checked, ppmp_node_rpppmmStage0Area22_checked, ppmp_node_rpppmmStage0Area23_checked, ppmp_node_rpppmmStage0Area24_checked, ppmp_node_rpppmmStage0Area25_checked, ppmp_node_rpppmmStage0Area26_checked, ppmp_node_rpppmmStage0Area27_checked, ppmp_node_rpppmmStage0Area28_checked, ppmp_node_rpppmmStage0Area29_checked, ppmp_node_rpppmmStage0Area30_checked, ppmp_node_rpppmmStage0Area31_checked, ppmp_node_rpppmmStage0Area32_checked, ppmp_node_rpppmmStage0Area33_checked, ppmp_node_rpppmmStage0Area34_checked, ppmp_node_rpppmmStage0Area35_checked]

theorem ppmp_node_rpppmmStage0Factors0_checked :
    (listSlice ppmp_node_rpppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Factors1_checked :
    (listSlice ppmp_node_rpppmmStage0.coordinate.factors (8,7)).all (CoordinateFactor.check .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Factors_checked : ppmp_node_rpppmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpppmmStage0Factors0_checked, ppmp_node_rpppmmStage0Factors1_checked]

def ppmp_node_rpppmmStage0CutData1 : List Cut := (ppmp_node_rpppmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rpppmmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (740619) 1000000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (231479) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (748761) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpppmmStage0Cut1_checked : fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0CutData1 = some ppmp_node_rpppmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rpppmmStage0CutData2 : List Cut := (ppmp_node_rpppmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rpppmmStage0CutBox2 : Box := [((mkRat (333547) 500000), (mkRat (740619) 1000000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12557) 100000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (231479) 500000), (mkRat (613113) 1000000)), ((mkRat (736169) 1000000), (mkRat (817307) 1000000)), ((mkRat (748761) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpppmmStage0Cut2_checked : fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0CutBox1 ppmp_node_rpppmmStage0CutData2 = some ppmp_node_rpppmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rpppmmStage0CutData3 : List Cut := (ppmp_node_rpppmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rpppmmStage0CutBox3 : Box := [((mkRat (333547) 500000), (mkRat (740619) 1000000)), ((mkRat (99601) 250000), (mkRat (21651) 25000)), ((mkRat (104233) 1000000), (mkRat (112231) 500000)), ((mkRat (12557) 100000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (467993) 500000), 1), ((mkRat (231479) 500000), (mkRat (613113) 1000000)), ((mkRat (736169) 1000000), (mkRat (408623) 500000)), ((mkRat (748761) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpppmmStage0Cut3_checked : fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0CutBox2 ppmp_node_rpppmmStage0CutData3 = some ppmp_node_rpppmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rpppmmStage0CutData4 : List Cut := (ppmp_node_rpppmmStage0.coordinate.updates.drop 15).take 4
def ppmp_node_rpppmmStage0CutBox4 : Box := [((mkRat (333547) 500000), (mkRat (740619) 1000000)), ((mkRat (99601) 250000), (mkRat (21651) 25000)), ((mkRat (104233) 1000000), (mkRat (168809) 1000000)), ((mkRat (12557) 100000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (467993) 500000), 1), ((mkRat (123221) 250000), (mkRat (613113) 1000000)), ((mkRat (736169) 1000000), (mkRat (408623) 500000)), ((mkRat (473613) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpppmmStage0Cut4_checked : fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0CutBox3 ppmp_node_rpppmmStage0CutData4 = some ppmp_node_rpppmmStage0CutBox4 := by
  decide +kernel

theorem ppmp_node_rpppmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0.coordinate.updates = some ppmp_node_rpppmmStage0.coordinate.final := by
  let chunks := ppmp_node_rpppmmStage0CutData1 ++ (ppmp_node_rpppmmStage0CutData2 ++ (ppmp_node_rpppmmStage0CutData3 ++ (ppmp_node_rpppmmStage0CutData4)))
  have hUpdates : chunks = ppmp_node_rpppmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpppmmStage0CutBox4 = ppmp_node_rpppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0Input updates = some ppmp_node_rpppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpppmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rpppmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rpppmmStage0Cut3_checked (ppmp_node_rpppmmStage0Cut4_checked)))))

theorem ppmp_node_rpppmmStage0Coordinate_checked :
    ppmp_node_rpppmmStage0.coordinate.check .ppmp ppmp_node_rpppmmStage0Input ppmp_node_rpppmmStage0Facts3 ppmp_node_rpppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpppmmStage0Factors_checked ppmp_node_rpppmmStage0Cuts_checked

theorem ppmp_node_rpppmmStage0_checked : ppmp_node_rpppmmStage0.check .ppmp ppmp_node_rpppmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpppmmStage0Signs_checked ppmp_node_rpppmmStage0Area_checked (ppmp_node_rpppmmStage0Records_eq ▸ ppmp_node_rpppmmStage0Coordinate_checked)

theorem ppmp_node_rpppmmEnd_checked : ppmp_node_rpppmmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rpppmmStage0_checked
  decide +kernel

def ppmp_node_rpppmm : Branch :=
  .coordinateEnd ppmp_node_rpppmmEnd

theorem ppmp_node_rpppmm_checked : ppmp_node_rpppmm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpppmmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpppmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
