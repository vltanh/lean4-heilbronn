module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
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
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 2, 7) 6), [37, 23, 10], ⟨areaIndex (0, 2, 6), false, ((mkRat (361039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [39, 26, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (86543) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [40, 30, 11], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 12, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (70931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [24, 0, 13, 5, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (36469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [24, 0, 13, 5, 42], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [25, 6, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [55, 9, 31, 5, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 4, 6⟩), [22, 10, 23, 8, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (77957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [29, 8, 32, 6, 46], ⟨areaIndex (0, 7, 9), true, ((mkRat (37083) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [53, 10, 24, 2, 13, 8, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (230969) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 52, 4, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (37973) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [57, 0, 10, 53, 8, 13, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (308959) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [10, 16, 34, 0, 58, 13, 43], ⟨areaIndex (0, 6, 9), true, ((mkRat (3197) 20000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [14, 33, 28, 18, 15, 32, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (143273) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 9, 29, 7, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (4276) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 60, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (84473) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [56, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (316181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [63, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (20441) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [26, 54, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (377569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [27, 54, 62], ⟨areaIndex (0, 3, 9), true, ((mkRat (444419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [64, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (28729) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 59], ⟨areaIndex (1, 3, 4), true, ((mkRat (416969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [63, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (329273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 61, 54, 70, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (163437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [40, 30, 11, 69, 5, 47], ⟨areaIndex (3, 4, 9), false, ((mkRat (426663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [42, 24, 59, 13, 1, 38], ⟨areaIndex (0, 4, 6), false, ((mkRat (174361) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 59, 13, 15, 72], ⟨areaIndex (3, 6, 8), true, ((mkRat (28881) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, false⟩, [42, 24, 59, 13, 44, 47], ⟨areaIndex (4, 6, 8), false, ((mkRat (264023) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 7], ⟨areaIndex (0, 3, 9), true, ((mkRat (8397) 15625))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (509) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (259889) 1000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1798281) 1000000)⟩, [5, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 78, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (45213) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [5, 10, 54, 79, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (202777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 71, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (154823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [72, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (111871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [83, 66, 31, 5, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (21527) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [83, 67, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (41451) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [71, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (61281) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 82, 65, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (82511) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 73, 0, 70, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (5353) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 66, 29, 80, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (286001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 87, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (175511) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [84, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (68443) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [85, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (349587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [89, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (472001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 86], ⟨areaIndex (1, 3, 4), true, ((mkRat (107781) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [85, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (87951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 81, 54, 93, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (41149) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 76, 88, 54, 5, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (410849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 86, 13, 15, 95], ⟨areaIndex (3, 6, 8), true, ((mkRat (29517) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (271357) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 99, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (364357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 94, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (19519) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [95, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (232703) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [102, 91, 31, 5, 41], ⟨areaIndex (3, 4, 8), true, ((mkRat (176787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [102, 92, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (2722) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [94, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (123799) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 101, 90, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (10479) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 96, 0, 93, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (345781) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 91, 29, 100, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (290513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 106, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (5526) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [103, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (351357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [104, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (357991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [108, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (476513) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 105], ⟨areaIndex (1, 3, 4), true, ((mkRat (216799) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [104, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (22513) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 97, 54, 112, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (8251) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 98, 107, 54, 5, 110], ⟨areaIndex (0, 4, 6), true, ((mkRat (3327) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 105, 13, 15, 114], ⟨areaIndex (3, 6, 8), true, ((mkRat (14877) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (543671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 118, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (729671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 113, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (31277) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [114, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (118023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [121, 111, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (177449) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [113, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (24803) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 120, 109, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (168189) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 115, 0, 112, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (86737) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 110, 29, 119, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (291967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 124, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (354189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [114, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (357991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [122, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (22577) 62500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [126, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (477967) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 123], ⟨areaIndex (1, 3, 4), true, ((mkRat (43403) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [122, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (363449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 116, 54, 130, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (41289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 117, 125, 54, 5, 128], ⟨areaIndex (0, 4, 6), true, ((mkRat (209189) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 123, 13, 15, 132], ⟨areaIndex (3, 6, 8), true, ((mkRat (37307) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 119], ⟨areaIndex (0, 3, 9), true, ((mkRat (135961) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 136, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (182461) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 131, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (6257) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [132, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (47467) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [139, 129, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (35743) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [131, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (49621) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 138, 127, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (42073) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 133, 0, 130, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (347323) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 128, 29, 137, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (292947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 142, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (88573) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [132, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (22577) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [140, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (181249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [144, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (478947) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 141], ⟨areaIndex (1, 3, 4), true, ((mkRat (86821) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [140, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (72943) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 134, 54, 148, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (2582) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 135, 143, 54, 5, 146], ⟨areaIndex (0, 4, 6), true, ((mkRat (209703) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 141, 13, 15, 150], ⟨areaIndex (3, 6, 8), true, ((mkRat (149407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 137], ⟨areaIndex (0, 3, 9), true, ((mkRat (4351) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 154, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (5839) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 149, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (9777) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [150, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (118919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [157, 147, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (179211) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [149, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (248119) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 156, 145, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (21039) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 151, 0, 148, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (43447) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 146, 29, 155, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (146709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 160, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (44289) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [150, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (181249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [158, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (181497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [162, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (239709) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 159], ⟨areaIndex (1, 3, 4), true, ((mkRat (434119) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [158, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (365211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 152, 54, 166, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (41323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 153, 161, 54, 5, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (209957) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 159, 13, 15, 168], ⟨areaIndex (3, 6, 8), true, ((mkRat (149477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 155], ⟨areaIndex (0, 3, 9), true, ((mkRat (543881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 172, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (729881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [19, 0, 167, 3, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (78217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [168, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (47607) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [175, 165, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (89703) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [167, 10, 24, 2, 13, 79, 39], ⟨areaIndex (1, 4, 6), true, ((mkRat (248121) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 174, 163, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (42079) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 169, 0, 166, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (173849) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 164, 29, 173, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (293601) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [167, 35, 17, 29, 15, 32, 47], ⟨areaIndex (1, 7, 9), true, ((mkRat (17579) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 178, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (88579) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [168, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (181497) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [176, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (363189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [180, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (479601) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [24, 13, 177], ⟨areaIndex (1, 3, 4), true, ((mkRat (434121) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [176, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (182703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 170, 54, 185, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (16531) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 171, 179, 54, 5, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (52517) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 177, 13, 15, 187], ⟨areaIndex (3, 6, 8), true, ((mkRat (2336) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [48, 35, 33, 32, 5, 68, 173], ⟨areaIndex (0, 3, 9), true, ((mkRat (271941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [30, 191, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (364941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [187, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (238113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [193, 184, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (179483) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 7), [23, 0, 10, 174, 182, 13, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (168317) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 188, 0, 185, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (173873) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 183, 29, 192, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (293673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [186, 38, 36], ⟨areaIndex (0, 1, 3), false, ((mkRat (774679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [23, 195, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (354317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [187, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (363189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [194, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (181633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [197, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (479673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [194, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (365483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 189, 54, 202, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (41329) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 190, 196, 54, 5, 200], ⟨areaIndex (0, 4, 6), true, ((mkRat (420223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 177, 13, 15, 203], ⟨areaIndex (3, 6, 8), true, ((mkRat (29903) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [203, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (3721) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [207, 201, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (179513) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 204, 0, 202, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (86941) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 200, 29, 192, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (293701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [203, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (181633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [208, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (11353) 31250))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [210, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (479701) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [208, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (365513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 205, 54, 213, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (165319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 206, 209, 54, 5, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (420257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 177, 13, 15, 214], ⟨areaIndex (3, 6, 8), true, ((mkRat (149519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [192, 1, 211, 0, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (54787) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [214, 68, 28, 5, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (47631) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [219, 212, 32, 5, 41], ⟨areaIndex (3, 4, 9), true, ((mkRat (7181) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [10, 15, 215, 0, 213, 13, 43], ⟨areaIndex (0, 6, 8), true, ((mkRat (347771) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [0, 215, 15, 10, 218, 26, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (160919) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 35, 211, 29, 192, 32, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (18357) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [214, 5, 40], ⟨areaIndex (0, 4, 8), true, ((mkRat (11353) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [220, 5, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (90827) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [223, 11, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (14991) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [220, 30, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (14621) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 24, 216, 54, 226, 28, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (4133) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [39, 26, 10, 54, 224, 227, 31], ⟨areaIndex (4, 6, 8), true, ((mkRat (308851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [40, 217, 221, 54, 5, 224], ⟨areaIndex (0, 4, 6), true, ((mkRat (42027) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 8, false⟩, [42, 24, 177, 13, 218, 40, 224], ⟨areaIndex (0, 6, 8), false, ((mkRat (599191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 8, false⟩, [42, 24, 177, 13, 15, 227], ⟨areaIndex (3, 6, 8), true, ((mkRat (149521) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 199 (0, 2, 7) true, [((mkRat (-354317) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 68 (0, 3, 7) true, [((mkRat (-377569) 1000000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 192 (0, 3, 8) true, [((mkRat (-364941) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 198 (0, 1, 3) false, [((mkRat (774679) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 227 (3, 4, 8) false, [((mkRat (-54621) 40000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 15 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 186 (1, 3, 4) true, [((mkRat (565879) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 177 (1, 4, 6) false, [((mkRat (-248121) 1000000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 195 (0, 2, 6) true, [((mkRat (-168317) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 49 (0, 2, 6) true, [((mkRat (361039) 1000000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 26 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 229 (4, 6, 8) true, [((mkRat (-308851) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 33 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 220 (3, 4, 9) false, [((mkRat (-47181) 40000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 13 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 21 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 191 (0, 3, 9) true, [((mkRat (-271941) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 222 (1, 6, 7) true, [((mkRat (-160919) 1000000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 230 (0, 4, 6) false, [((mkRat (-42027) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 75 (0, 4, 6) false, [((mkRat (174361) 250000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 181 (1, 7, 9) true, [((mkRat (-17579) 100000), []), (-1, [0, 8]), (1, [0, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 232 (3, 6, 8) false, [((mkRat (-149521) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 221 (0, 6, 8) true, [((mkRat (-347771) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (6027) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 31, (mkRat (279) 1000)⟩, ⟨.record 224, (mkRat (11353) 31250)⟩, ⟨.record 68, (mkRat (377569) 1000000)⟩, ⟨.record 46, (mkRat (11500019431) 25000000000)⟩, ⟨.record 5, (mkRat (189421607373) 200000000000)⟩, ⟨.record 41, (mkRat (60785937631) 62500000000)⟩⟩, true, ⟨.record 39, (mkRat (66521404349) 125000000000)⟩⟩, [((mkRat (-191168800651) 125000000000), []), ((mkRat (191168800651) 125000000000), [2, 3]), ((mkRat (-51538041) 25000000), [3, 9]), ((mkRat (51538041) 25000000), [8])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (6027) 10000)), ⟨.record 28, (mkRat (93) 1000)⟩, ⟨.record 31, (mkRat (279) 1000)⟩, ⟨.record 224, (mkRat (11353) 31250)⟩, ⟨.record 68, (mkRat (377569) 1000000)⟩, ⟨.record 46, (mkRat (11500019431) 25000000000)⟩, ⟨.record 5, (mkRat (189421607373) 200000000000)⟩, ⟨.record 41, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 38, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-51538041) 25000000), []), ((mkRat (51538041) 25000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-51538041) 25000000), [3, 9]), ((mkRat (51538041) 25000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(0, 3, 7, 9, 4), true, ((mkRat (384) 625), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 68, (mkRat (377569) 1000000)⟩, ⟨.record 29, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 5, (mkRat (189421607373) 200000000000)⟩, ⟨.record 51, (mkRat (30533) 40000)⟩, ⟨.record 225, (mkRat (90827) 250000)⟩, ⟨.record 74, (mkRat (426663) 1000000)⟩⟩, true, ⟨.record 38, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-336489735373) 200000000000), []), ((mkRat (336489735373) 200000000000), [2, 3]), ((mkRat (-336489735373) 200000000000), [2, 12]), ((mkRat (-15468474559) 15625000000), [3, 13]), ((mkRat (15468474559) 15625000000), [12]), ((mkRat (336489735373) 200000000000), [13])]⟩,
    ⟨.pentagon ⟨⟨(0, 6, 7, 8, 4), true, ((mkRat (3049) 10000), (mkRat (813) 2000), (mkRat (2641) 5000)), ⟨.record 10, (mkRat (93) 1000)⟩, ⟨.record 228, (mkRat (4133) 25000)⟩, ⟨.record 31, (mkRat (279) 1000)⟩, ⟨.record 230, (mkRat (42027) 100000)⟩, ⟨.record 231, (mkRat (599191) 1000000)⟩, ⟨.record 224, (mkRat (11353) 31250)⟩, ⟨.record 77, (mkRat (264023) 500000)⟩⟩, true, ⟨.record 75, (mkRat (174361) 250000)⟩⟩, [((mkRat (9603801) 6250000), [3, 7]), ((mkRat (-174361) 250000), [3, 11]), ((mkRat (-9603801) 6250000), [6]), ((mkRat (9603801) 6250000), [6, 11]), ((mkRat (-9603801) 6250000), [7, 10]), ((mkRat (174361) 250000), [10])]⟩,
    ⟨.endpoint 35 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 23 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (288949) 500000))⟩,
    ⟨1, 9, true, ((mkRat (397113) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (458561) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (195147) 250000))⟩,
    ⟨4, 0, false, ((mkRat (774679) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (120049) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨8, 10, true, ((mkRat (528107) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (854193) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (701127) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (599827) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (317671) 500000))⟩,
    ⟨12, 6, true, ((mkRat (303173) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (94333) 500000))⟩,
    ⟨14, 7, false, ((mkRat (312373) 500000))⟩,
    ⟨15, 6, false, ((mkRat (812347) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (557011) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (812347) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (866609) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (451499) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (19971) 40000))⟩,
    ⟨20, 12, true, ((mkRat (45367) 100000))⟩,
    ⟨20, 13, true, ((mkRat (142753) 250000))⟩,
    ⟨21, 12, false, ((mkRat (800947) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (399447) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (507403) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (455787) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (254693) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (54823) 125000))⟩,
    ⟨26, 13, true, ((mkRat (59139) 100000))⟩,
    ⟨27, 7, false, ((mkRat (24789) 50000))⟩,
    ⟨28, 6, true, ((mkRat (90169) 200000))⟩,
    ⟨29, 6, false, ((mkRat (809781) 1000000))⟩,
    ⟨30, 13, true, ((mkRat (608163) 1000000))⟩,
    ⟨31, 6, false, ((mkRat (50149) 62500))⟩,
    ⟨32, 6, true, ((mkRat (127397) 250000))⟩,
    ⟨33, 2, false, ((mkRat (212627) 1000000))⟩,
    ⟨33, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨34, 8, true, ((mkRat (48623) 62500))⟩,
    ⟨35, 8, true, ((mkRat (12689) 15625))⟩,
    ⟨36, 13, true, ((mkRat (645261) 1000000))⟩,
    ⟨37, 7, false, ((mkRat (226943) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (295349) 500000))⟩,
    ⟨2, 9, true, ((mkRat (28889) 62500))⟩,
    ⟨5, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (132643) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (863) 1000))⟩,
    ⟨7, 8, true, ((mkRat (883033) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (812343) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (427861) 500000))⟩,
    ⟨10, 0, false, ((mkRat (17527) 25000))⟩,
    ⟨11, 9, false, ((mkRat (23581) 40000))⟩,
    ⟨11, 10, true, ((mkRat (325723) 500000))⟩,
    ⟨11, 11, true, ((mkRat (884691) 1000000))⟩,
    ⟨38, 12, false, ((mkRat (152639) 200000))⟩,
    ⟨18, 13, false, ((mkRat (34527) 40000))⟩,
    ⟨19, 12, true, ((mkRat (465547) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (496497) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (336021) 500000))⟩,
    ⟨22, 6, true, ((mkRat (539251) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (107591) 250000))⟩,
    ⟨23, 12, true, ((mkRat (530799) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (64443) 250000))⟩,
    ⟨29, 6, false, ((mkRat (397467) 500000))⟩,
    ⟨33, 2, false, ((mkRat (100597) 500000))⟩,
    ⟨0, 2, true, ((mkRat (107763) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (601021) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (472727) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (833123) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (56473) 62500))⟩,
    ⟨7, 10, false, ((mkRat (806959) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (700049) 1000000))⟩,
    ⟨11, 9, false, ((mkRat (73281) 125000))⟩,
    ⟨11, 10, true, ((mkRat (33089) 50000))⟩,
    ⟨11, 11, true, ((mkRat (180141) 200000))⟩,
    ⟨38, 12, false, ((mkRat (15013) 20000))⟩,
    ⟨18, 13, false, ((mkRat (862083) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (697949) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (138983) 250000))⟩,
    ⟨22, 7, false, ((mkRat (10321) 25000))⟩,
    ⟨23, 12, true, ((mkRat (69361) 125000))⟩,
    ⟨24, 7, true, ((mkRat (65713) 250000))⟩,
    ⟨39, 6, false, ((mkRat (198001) 250000))⟩,
    ⟨29, 6, false, ((mkRat (158193) 200000))⟩,
    ⟨33, 3, false, ((mkRat (223469) 1000000))⟩],
    [((mkRat (410543) 1000000), (mkRat (700049) 1000000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (180141) 200000), 1), ((mkRat (69361) 125000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]⟩⟩

def ppmp_node_rpmpmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10371458779) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-5469227239) 10000000000)),
    .box (0, 4, 6) false ((mkRat (-11591876451) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-362239174073) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (-335171557) 2000000000)),
    .box (0, 6, 9) true ((mkRat (-19528459367) 250000000000)),
    .box (0, 7, 9) true ((mkRat (-1488885319) 7812500000)),
    .box (1, 2, 9) true ((mkRat (-96674807803) 250000000000)),
    .box (1, 3, 9) true ((mkRat (-6867716331) 25000000000)),
    .box (1, 6, 7) true ((mkRat (-1008533609) 31250000000)),
    .box (1, 6, 8) true ((mkRat (-270643156161) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-39426950273) 250000000000)),
    .box (1, 7, 9) true ((mkRat (-7630851161) 125000000000)),
    .box (1, 8, 9) false ((mkRat (23097313751) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-73636199823) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-11019278897) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-6256948803) 100000000000)),
    .box (3, 6, 9) false ((mkRat (6211951557) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-1564087663) 15625000000)),
    .box (4, 6, 9) true ((mkRat (-1448952859) 62500000000)),
    .box (6, 7, 9) true ((mkRat (-8629618283) 250000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (246744964403) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410543) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (23184594839) 62500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (601021) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (477519689007) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (369174845477) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (96569968211) 125000000000))),
    (.floor (0, 4, 8) false, ((mkRat (438311) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (156439249981) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (985705992391) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (30554800101) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46434230093) 50000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (34357936297) 50000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (32855947191) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (150412421223) 250000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (88887155067) 250000000000)))], #[⟨.relation (.fan (0, 3, 7) 6), [25, 16, 10], ⟨areaIndex (0, 3, 6), false, ((mkRat (302877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [27, 11, 22], ⟨areaIndex (0, 7, 9), false, ((mkRat (501159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 1, 12, 6, 31], ⟨areaIndex (1, 3, 4), true, ((mkRat (419309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [15, 1, 12, 6, 28], ⟨areaIndex (0, 3, 6), true, ((mkRat (96633) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [20, 11, 9, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (2427) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [33, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (148649) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 9, 18, 7, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (329507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [16, 34, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (189633) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 36], ⟨areaIndex (1, 3, 4), true, ((mkRat (241649) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 35, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (7077) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 37, 9, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (3051) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [28, 15, 36, 12, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (186657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 4, false⟩, [28, 15, 36, 12, 2, 24], ⟨areaIndex (0, 4, 6), false, ((mkRat (693537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 41, 21, 6, 38, 7], ⟨areaIndex (0, 3, 9), true, ((mkRat (311897) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [14, 42, 10], ⟨areaIndex (0, 2, 7), true, ((mkRat (372657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 44, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (404897) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 41, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (17727) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 44, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (3139) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 11, 9, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (97707) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [39, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (309471) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 9, 48, 46, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (415351) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 9, 48, 46, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (345977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [51, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (88341) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (495471) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 49, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (283707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 52, 53, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (98177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 56, 21, 6, 38, 46], ⟨areaIndex (0, 3, 9), true, ((mkRat (642481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 57, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (828481) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 56, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (284177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 57, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (102319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [59, 11, 53, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (307) 3125))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [54, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (311787) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 53, 60, 58, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (105287) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 53, 60, 58, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (70161) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [63, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (223751) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 62], ⟨areaIndex (1, 3, 4), true, ((mkRat (497787) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 61, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (3553) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 64, 65, 67], ⟨areaIndex (4, 8, 9), true, ((mkRat (99033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 68, 21, 6, 38, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (647369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 69, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (833369) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 68, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 69, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (12851) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [71, 11, 65, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (99141) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [66, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (312227) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 65, 72, 70, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (16947) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 65, 72, 70, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (35291) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [75, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (450029) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (498227) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 73, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 76, 77, 79], ⟨areaIndex (4, 8, 9), true, ((mkRat (99497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 80, 21, 6, 38, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (81081) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 81, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (104331) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 80, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 81, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (12867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [83, 11, 77, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (49773) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [78, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (312311) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 77, 84, 82, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (212273) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 77, 84, 82, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (88409) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [87, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (4509) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 86], ⟨areaIndex (1, 3, 4), true, ((mkRat (498311) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 85, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (142773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 88, 89, 91], ⟨areaIndex (4, 8, 9), true, ((mkRat (9967) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 92, 21, 6, 38, 82], ⟨areaIndex (0, 3, 9), true, ((mkRat (324491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 93, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (417491) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 92, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (28567) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 93, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (10297) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [95, 11, 89, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (99687) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [90, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (312327) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 89, 96, 94, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (424817) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 89, 96, 94, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (176931) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [99, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (451171) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 98], ⟨areaIndex (1, 3, 4), true, ((mkRat (498327) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 97, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 100, 101, 103], ⟨areaIndex (4, 8, 9), true, ((mkRat (49863) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 104, 21, 6, 38, 94], ⟨areaIndex (0, 3, 9), true, ((mkRat (64907) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 105, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (83507) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 104, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (142863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 105, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (102979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [107, 11, 101, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (99731) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [102, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (31233) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 101, 108, 106, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (424897) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 101, 108, 106, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (353929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [111, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (451251) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (49833) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 109, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 112, 113, 115], ⟨areaIndex (4, 8, 9), true, ((mkRat (99743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 116, 21, 6, 38, 106], ⟨areaIndex (0, 3, 9), true, ((mkRat (649093) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 117, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (835093) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 116, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 117, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (102981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [119, 11, 113, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (3117) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [114, 10, 15, 3, 12, 8, 25], ⟨areaIndex (1, 4, 6), true, ((mkRat (312331) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 113, 120, 118, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (10623) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 113, 120, 118, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (353947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [123, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (225637) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [15, 12, 122], ⟨areaIndex (1, 3, 4), true, ((mkRat (498331) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 121, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (17859) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 124, 125, 127], ⟨areaIndex (4, 8, 9), true, ((mkRat (99747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 128, 21, 6, 38, 118], ⟨areaIndex (0, 3, 9), true, ((mkRat (649099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 129, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (835099) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 128, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285747) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [17, 129, 19, 38, 26], ⟨areaIndex (3, 7, 9), true, ((mkRat (51491) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [131, 11, 125, 22, 27], ⟨areaIndex (4, 8, 9), true, ((mkRat (24937) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 125, 132, 130, 21, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (212463) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 22, 125, 132, 130, 21, 29], ⟨areaIndex (0, 7, 9), true, ((mkRat (353953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [126, 24, 23], ⟨areaIndex (0, 1, 3), false, ((mkRat (128763) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [134, 6, 26], ⟨areaIndex (0, 4, 8), true, ((mkRat (5641) 12500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 133, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (71437) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 4, 8, true⟩, [27, 22, 11, 135, 137, 138], ⟨areaIndex (4, 8, 9), true, ((mkRat (99749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [30, 22, 139, 21, 6, 38, 130], ⟨areaIndex (0, 3, 9), true, ((mkRat (6491) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [19, 140, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (8351) 10000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 139, 22], ⟨areaIndex (4, 7, 8), true, ((mkRat (285749) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 45 (0, 2, 7) true, [((mkRat (-372657) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 38 (0, 3, 7) true, [((mkRat (-189633) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 141 (0, 3, 8) true, [((mkRat (-8351) 10000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 136 (0, 1, 3) false, [((mkRat (128763) 200000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 17 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 126 (1, 3, 4) true, [((mkRat (501669) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 142 (4, 7, 8) true, [((mkRat (-285749) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 139 (4, 8, 9) false, [((mkRat (-99749) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 10 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 12 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 43 (0, 4, 6) false, [((mkRat (693537) 1000000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 2, true, ((mkRat (27907) 250000))⟩,
    ⟨1, 1, true, ((mkRat (39729) 62500))⟩,
    ⟨2, 9, true, ((mkRat (480129) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (908973) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (128763) 200000))⟩,
    ⟨5, 0, true, ((mkRat (83233) 200000))⟩,
    ⟨5, 3, true, ((mkRat (144451) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (165347) 200000))⟩,
    ⟨7, 8, true, ((mkRat (915311) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (402027) 500000))⟩,
    ⟨8, 0, false, ((mkRat (122783) 200000))⟩,
    ⟨9, 9, false, ((mkRat (566787) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (86763) 125000))⟩,
    ⟨9, 11, true, ((mkRat (925849) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (739011) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (33951) 40000))⟩,
    ⟨12, 13, true, ((mkRat (71967) 100000))⟩,
    ⟨13, 6, true, ((mkRat (117713) 200000))⟩,
    ⟨13, 7, false, ((mkRat (48523) 125000))⟩,
    ⟨14, 12, true, ((mkRat (23701) 40000))⟩,
    ⟨15, 7, true, ((mkRat (134143) 500000))⟩,
    ⟨16, 6, false, ((mkRat (781319) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (156057) 200000))⟩,
    ⟨18, 2, false, ((mkRat (19017) 100000))⟩,
    ⟨18, 3, false, ((mkRat (220091) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (11249) 100000))⟩,
    ⟨1, 1, true, ((mkRat (65749) 100000))⟩,
    ⟨2, 9, true, ((mkRat (482229) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (52819) 125000))⟩,
    ⟨5, 3, true, ((mkRat (75743) 500000))⟩,
    ⟨6, 1, false, ((mkRat (816259) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (235871) 250000))⟩,
    ⟨7, 10, false, ((mkRat (795289) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (76437) 125000))⟩,
    ⟨9, 9, false, ((mkRat (111231) 200000))⟩,
    ⟨9, 10, true, ((mkRat (87921) 125000))⟩,
    ⟨9, 11, true, ((mkRat (939907) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (726507) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (845063) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (370751) 500000))⟩,
    ⟨13, 6, true, ((mkRat (12447) 20000))⟩,
    ⟨13, 7, false, ((mkRat (45173) 125000))⟩,
    ⟨14, 12, true, ((mkRat (153637) 250000))⟩,
    ⟨15, 7, true, ((mkRat (54723) 200000))⟩,
    ⟨16, 6, false, ((mkRat (768433) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (36691) 200000))⟩,
    ⟨18, 3, false, ((mkRat (219333) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (56967) 500000))⟩,
    ⟨1, 1, true, ((mkRat (670059) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (12169) 25000))⟩,
    ⟨5, 0, true, ((mkRat (106003) 250000))⟩,
    ⟨5, 3, true, ((mkRat (76043) 500000))⟩,
    ⟨6, 1, false, ((mkRat (804259) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (953779) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (394849) 500000))⟩,
    ⟨8, 0, false, ((mkRat (305303) 500000))⟩,
    ⟨9, 9, false, ((mkRat (275923) 500000))⟩,
    ⟨9, 10, true, ((mkRat (708841) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (189647) 200000))⟩,
    ⟨10, 12, false, ((mkRat (714417) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (843559) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (378001) 500000))⟩,
    ⟨13, 6, true, ((mkRat (25657) 40000))⟩,
    ⟨13, 7, false, ((mkRat (3471) 10000))⟩,
    ⟨14, 12, true, ((mkRat (125777) 200000))⟩,
    ⟨15, 7, true, ((mkRat (278737) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (758851) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (91439) 500000))⟩,
    ⟨18, 3, false, ((mkRat (218061) 1000000))⟩],
    [((mkRat (106003) 250000), (mkRat (305303) 500000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (91439) 500000)), ((mkRat (76043) 500000), (mkRat (218061) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (25657) 40000), (mkRat (758851) 1000000)), ((mkRat (278737) 1000000), (mkRat (3471) 10000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (275923) 500000)), ((mkRat (708841) 1000000), (mkRat (394849) 500000)), ((mkRat (189647) 200000), 1), ((mkRat (125777) 200000), (mkRat (714417) 1000000)), ((mkRat (378001) 500000), (mkRat (843559) 1000000))]⟩⟩

def ppmp_node_rpmpmmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-69979923411) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-312675423937) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-5657360269) 10000000000)),
    .box (0, 4, 9) false ((mkRat (-444937680901) 1000000000000)),
    .box (0, 6, 8) true ((mkRat (-13364698363) 40000000000)),
    .box (0, 6, 9) true ((mkRat (-4738888843) 20000000000)),
    .box (0, 7, 9) true ((mkRat (-1276604171) 3906250000)),
    .box (1, 2, 9) true ((mkRat (-240712426337) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-5179846541) 12500000000)),
    .box (1, 6, 7) true ((mkRat (-28401296587) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-390768116767) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-25897560011) 100000000000)),
    .box (1, 7, 9) true ((mkRat (-43907233521) 250000000000)),
    .box (1, 8, 9) false ((mkRat (1639445451) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-66948215099) 250000000000)),
    .box (2, 6, 8) false ((mkRat (38991010833) 500000000000)),
    .box (2, 6, 9) false ((mkRat (5574549133) 62500000000)),
    .box (2, 7, 9) true ((mkRat (-1959611387) 12500000000)),
    .box (2, 8, 9) true ((mkRat (3759682609) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-26660494491) 200000000000)),
    .box (3, 6, 9) false ((mkRat (-34151328021) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-1013976113) 5000000000)),
    .box (4, 6, 9) true ((mkRat (-6813765559) 50000000000)),
    .box (6, 7, 9) true ((mkRat (-10739012687) 125000000000)),
    .box (6, 8, 9) true ((mkRat (2558891457) 125000000000))],
   .capacity (2, 4, 8) false [6, 9] ((mkRat (159403) 250000))⟩

def ppmp_node_rpmpmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmpmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmpmmStage0SignData1 : List SignStep := (ppmp_node_rpmpmmStage0.signs.drop 0).take 8
def ppmp_node_rpmpmmStage0Facts1 : List SFact := ppmp_node_rpmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage0Facts0
theorem ppmp_node_rpmpmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts0 ppmp_node_rpmpmmStage0SignData1 = some ppmp_node_rpmpmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rpmpmmStage0SignData2 : List SignStep := (ppmp_node_rpmpmmStage0.signs.drop 8).take 8
def ppmp_node_rpmpmmStage0Facts2 : List SFact := ppmp_node_rpmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage0Facts1
theorem ppmp_node_rpmpmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts1 ppmp_node_rpmpmmStage0SignData2 = some ppmp_node_rpmpmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rpmpmmStage0SignData3 : List SignStep := (ppmp_node_rpmpmmStage0.signs.drop 16).take 5
def ppmp_node_rpmpmmStage0Facts3 : List SFact := ppmp_node_rpmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage0Facts2
theorem ppmp_node_rpmpmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts2 ppmp_node_rpmpmmStage0SignData3 = some ppmp_node_rpmpmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts0 ppmp_node_rpmpmmStage0.signs = some ppmp_node_rpmpmmStage0Facts3 := by
  let chunks := ppmp_node_rpmpmmStage0SignData1 ++ (ppmp_node_rpmpmmStage0SignData2 ++ (ppmp_node_rpmpmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rpmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts0 steps = some ppmp_node_rpmpmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmpmmStage0Signs1_checked (replaySigns_compose ppmp_node_rpmpmmStage0Signs2_checked (ppmp_node_rpmpmmStage0Signs3_checked)))

theorem ppmp_node_rpmpmmStage0Seeds0_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds1_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds2_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds3_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds4_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds5_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds6_checked :
    (listSlice ppmp_node_rpmpmmStage0.area.seeds (48,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Seeds_checked : ppmp_node_rpmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage0Seeds0_checked, ppmp_node_rpmpmmStage0Seeds1_checked, ppmp_node_rpmpmmStage0Seeds2_checked, ppmp_node_rpmpmmStage0Seeds3_checked, ppmp_node_rpmpmmStage0Seeds4_checked, ppmp_node_rpmpmmStage0Seeds5_checked, ppmp_node_rpmpmmStage0Seeds6_checked]

def ppmp_node_rpmpmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨26, false, ((mkRat (361039) 1000000))⟩,
    ⟨36, false, ((mkRat (86543) 250000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨123, true, ((mkRat (70931) 500000))⟩,
    ⟨134, true, ((mkRat (36469) 100000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨348, true, ((mkRat (159199) 500000))⟩,
    ⟨467, true, ((mkRat (77957) 500000))⟩,
    ⟨79, true, ((mkRat (37083) 200000))⟩,
    ⟨146, true, ((mkRat (230969) 1000000))⟩,
    ⟨26, true, ((mkRat (37973) 250000))⟩,
    ⟨46, true, ((mkRat (308959) 1000000))⟩,
    ⟨69, true, ((mkRat (3197) 20000))⟩,
    ⟨349, true, ((mkRat (143273) 1000000))⟩,
    ⟨79, true, ((mkRat (4276) 15625))⟩,
    ⟨27, true, ((mkRat (84473) 250000))⟩,
    ⟨48, true, ((mkRat (316181) 1000000))⟩,
    ⟨49, true, ((mkRat (20441) 62500))⟩,
    ⟨37, true, ((mkRat (377569) 1000000))⟩,
    ⟨39, true, ((mkRat (444419) 1000000))⟩,
    ⟨78, true, ((mkRat (28729) 62500))⟩,
    ⟨134, true, ((mkRat (416969) 1000000))⟩,
    ⟨348, true, ((mkRat (329273) 1000000))⟩,
    ⟨678, true, ((mkRat (163437) 1000000))⟩,
    ⟨349, false, ((mkRat (426663) 1000000))⟩,
    ⟨46, false, ((mkRat (174361) 250000))⟩,
    ⟨368, true, ((mkRat (28881) 200000))⟩,
    ⟨468, false, ((mkRat (264023) 500000))⟩,
    ⟨39, true, ((mkRat (8397) 15625))⟩,
    ⟨47, true, ((mkRat (666827) 1000000))⟩,
    ⟨38, true, ((mkRat (45213) 62500))⟩,
    ⟨46, true, ((mkRat (202777) 500000))⟩,
    ⟨123, true, ((mkRat (154823) 1000000))⟩,
    ⟨347, true, ((mkRat (111871) 500000))⟩,
    ⟨348, true, ((mkRat (21527) 62500))⟩,
    ⟨349, true, ((mkRat (41451) 250000))⟩,
    ⟨146, true, ((mkRat (61281) 250000))⟩,
    ⟨26, true, ((mkRat (82511) 500000))⟩,
    ⟨68, true, ((mkRat (5353) 15625))⟩,
    ⟨79, true, ((mkRat (286001) 1000000))⟩,
    ⟨27, true, ((mkRat (175511) 500000))⟩,
    ⟨48, true, ((mkRat (68443) 200000))⟩,
    ⟨49, true, ((mkRat (349587) 1000000))⟩,
    ⟨78, true, ((mkRat (472001) 1000000))⟩,
    ⟨134, true, ((mkRat (107781) 250000))⟩,
    ⟨348, true, ((mkRat (87951) 250000))⟩,
    ⟨678, true, ((mkRat (41149) 250000))⟩,
    ⟨46, true, ((mkRat (410849) 1000000))⟩,
    ⟨368, true, ((mkRat (29517) 200000))⟩,
    ⟨39, true, ((mkRat (271357) 500000))⟩,
    ⟨38, true, ((mkRat (364357) 500000))⟩,
    ⟨123, true, ((mkRat (19519) 125000))⟩,
    ⟨347, true, ((mkRat (232703) 1000000))⟩,
    ⟨348, true, ((mkRat (176787) 500000))⟩,
    ⟨349, true, ((mkRat (2722) 15625))⟩,
    ⟨146, true, ((mkRat (123799) 500000))⟩,
    ⟨26, true, ((mkRat (10479) 62500))⟩,
    ⟨68, true, ((mkRat (345781) 1000000))⟩,
    ⟨79, true, ((mkRat (290513) 1000000))⟩,
    ⟨27, true, ((mkRat (5526) 15625))⟩,
    ⟨48, true, ((mkRat (351357) 1000000))⟩,
    ⟨49, true, ((mkRat (357991) 1000000))⟩,
    ⟨78, true, ((mkRat (476513) 1000000))⟩,
    ⟨134, true, ((mkRat (216799) 500000))⟩,
    ⟨348, true, ((mkRat (22513) 62500))⟩,
    ⟨678, true, ((mkRat (8251) 50000))⟩,
    ⟨46, true, ((mkRat (3327) 8000))⟩,
    ⟨368, true, ((mkRat (14877) 100000))⟩,
    ⟨39, true, ((mkRat (543671) 1000000))⟩,
    ⟨38, true, ((mkRat (729671) 1000000))⟩,
    ⟨123, true, ((mkRat (31277) 200000))⟩,
    ⟨347, true, ((mkRat (118023) 500000))⟩,
    ⟨349, true, ((mkRat (177449) 1000000))⟩,
    ⟨146, true, ((mkRat (24803) 100000))⟩,
    ⟨26, true, ((mkRat (168189) 1000000))⟩,
    ⟨68, true, ((mkRat (86737) 250000))⟩,
    ⟨79, true, ((mkRat (291967) 1000000))⟩,
    ⟨27, true, ((mkRat (354189) 1000000))⟩,
    ⟨48, true, ((mkRat (357991) 1000000))⟩,
    ⟨49, true, ((mkRat (22577) 62500))⟩,
    ⟨78, true, ((mkRat (477967) 1000000))⟩,
    ⟨134, true, ((mkRat (43403) 100000))⟩,
    ⟨348, true, ((mkRat (363449) 1000000))⟩,
    ⟨678, true, ((mkRat (41289) 250000))⟩,
    ⟨46, true, ((mkRat (209189) 500000))⟩,
    ⟨368, true, ((mkRat (37307) 250000))⟩,
    ⟨39, true, ((mkRat (135961) 250000))⟩,
    ⟨38, true, ((mkRat (182461) 250000))⟩,
    ⟨123, true, ((mkRat (6257) 40000))⟩,
    ⟨347, true, ((mkRat (47467) 200000))⟩,
    ⟨349, true, ((mkRat (35743) 200000))⟩,
    ⟨146, true, ((mkRat (49621) 200000))⟩,
    ⟨26, true, ((mkRat (42073) 250000))⟩,
    ⟨68, true, ((mkRat (347323) 1000000))⟩,
    ⟨79, true, ((mkRat (292947) 1000000))⟩,
    ⟨27, true, ((mkRat (88573) 250000))⟩,
    ⟨48, true, ((mkRat (22577) 62500))⟩,
    ⟨49, true, ((mkRat (181249) 500000))⟩,
    ⟨78, true, ((mkRat (478947) 1000000))⟩,
    ⟨134, true, ((mkRat (86821) 200000))⟩,
    ⟨348, true, ((mkRat (72943) 200000))⟩,
    ⟨678, true, ((mkRat (2582) 15625))⟩,
    ⟨46, true, ((mkRat (209703) 500000))⟩,
    ⟨368, true, ((mkRat (149407) 1000000))⟩,
    ⟨39, true, ((mkRat (4351) 8000))⟩,
    ⟨38, true, ((mkRat (5839) 8000))⟩,
    ⟨123, true, ((mkRat (9777) 62500))⟩,
    ⟨347, true, ((mkRat (118919) 500000))⟩,
    ⟨349, true, ((mkRat (179211) 1000000))⟩,
    ⟨146, true, ((mkRat (248119) 1000000))⟩,
    ⟨26, true, ((mkRat (21039) 125000))⟩,
    ⟨68, true, ((mkRat (43447) 125000))⟩,
    ⟨79, true, ((mkRat (146709) 500000))⟩,
    ⟨27, true, ((mkRat (44289) 125000))⟩,
    ⟨48, true, ((mkRat (181249) 500000))⟩,
    ⟨49, true, ((mkRat (181497) 500000))⟩,
    ⟨78, true, ((mkRat (239709) 500000))⟩,
    ⟨134, true, ((mkRat (434119) 1000000))⟩,
    ⟨348, true, ((mkRat (365211) 1000000))⟩,
    ⟨678, true, ((mkRat (41323) 250000))⟩,
    ⟨46, true, ((mkRat (209957) 500000))⟩,
    ⟨368, true, ((mkRat (149477) 1000000))⟩,
    ⟨39, true, ((mkRat (543881) 1000000))⟩,
    ⟨38, true, ((mkRat (729881) 1000000))⟩,
    ⟨123, true, ((mkRat (78217) 500000))⟩,
    ⟨347, true, ((mkRat (47607) 200000))⟩,
    ⟨349, true, ((mkRat (89703) 500000))⟩,
    ⟨146, true, ((mkRat (248121) 1000000))⟩,
    ⟨26, true, ((mkRat (42079) 250000))⟩,
    ⟨68, true, ((mkRat (173849) 500000))⟩,
    ⟨79, true, ((mkRat (293601) 1000000))⟩,
    ⟨179, true, ((mkRat (17579) 100000))⟩,
    ⟨27, true, ((mkRat (88579) 250000))⟩,
    ⟨48, true, ((mkRat (181497) 500000))⟩,
    ⟨49, true, ((mkRat (363189) 1000000))⟩,
    ⟨78, true, ((mkRat (479601) 1000000))⟩,
    ⟨134, true, ((mkRat (434121) 1000000))⟩,
    ⟨348, true, ((mkRat (182703) 500000))⟩,
    ⟨678, true, ((mkRat (16531) 100000))⟩,
    ⟨46, true, ((mkRat (52517) 125000))⟩,
    ⟨368, true, ((mkRat (2336) 15625))⟩,
    ⟨39, true, ((mkRat (271941) 500000))⟩,
    ⟨38, true, ((mkRat (364941) 500000))⟩,
    ⟨347, true, ((mkRat (238113) 1000000))⟩,
    ⟨349, true, ((mkRat (179483) 1000000))⟩,
    ⟨26, true, ((mkRat (168317) 1000000))⟩,
    ⟨68, true, ((mkRat (173873) 500000))⟩,
    ⟨79, true, ((mkRat (293673) 1000000))⟩,
    ⟨13, false, ((mkRat (774679) 1000000))⟩,
    ⟨27, true, ((mkRat (354317) 1000000))⟩,
    ⟨48, true, ((mkRat (363189) 1000000))⟩,
    ⟨49, true, ((mkRat (181633) 500000))⟩,
    ⟨78, true, ((mkRat (479673) 1000000))⟩,
    ⟨348, true, ((mkRat (365483) 1000000))⟩,
    ⟨678, true, ((mkRat (41329) 250000))⟩,
    ⟨46, true, ((mkRat (420223) 1000000))⟩,
    ⟨368, true, ((mkRat (29903) 200000))⟩,
    ⟨347, true, ((mkRat (3721) 15625))⟩,
    ⟨349, true, ((mkRat (179513) 1000000))⟩,
    ⟨68, true, ((mkRat (86941) 250000))⟩,
    ⟨79, true, ((mkRat (293701) 1000000))⟩,
    ⟨48, true, ((mkRat (181633) 500000))⟩,
    ⟨49, true, ((mkRat (11353) 31250))⟩,
    ⟨78, true, ((mkRat (479701) 1000000))⟩,
    ⟨348, true, ((mkRat (365513) 1000000))⟩,
    ⟨678, true, ((mkRat (165319) 1000000))⟩,
    ⟨46, true, ((mkRat (420257) 1000000))⟩,
    ⟨368, true, ((mkRat (149519) 1000000))⟩,
    ⟨18, true, ((mkRat (54787) 250000))⟩,
    ⟨347, true, ((mkRat (47631) 200000))⟩,
    ⟨349, true, ((mkRat (7181) 40000))⟩,
    ⟨68, true, ((mkRat (347771) 1000000))⟩,
    ⟨167, true, ((mkRat (160919) 1000000))⟩,
    ⟨79, true, ((mkRat (18357) 62500))⟩,
    ⟨48, true, ((mkRat (11353) 31250))⟩,
    ⟨49, true, ((mkRat (90827) 250000))⟩,
    ⟨78, true, ((mkRat (14991) 31250))⟩,
    ⟨348, true, ((mkRat (14621) 40000))⟩,
    ⟨678, true, ((mkRat (4133) 25000))⟩,
    ⟨468, true, ((mkRat (308851) 1000000))⟩,
    ⟨46, true, ((mkRat (42027) 100000))⟩,
    ⟨68, false, ((mkRat (599191) 1000000))⟩,
    ⟨368, true, ((mkRat (149521) 1000000))⟩]
theorem ppmp_node_rpmpmmStage0Records_eq : ppmp_node_rpmpmmStage0Records = ppmp_node_rpmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmpmmStage0Area0_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area1_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area2_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area3_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area4_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area5_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area6_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area7_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area8_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area9_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area10_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area11_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area12_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area13_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area14_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area15_checked :
    ppmp_node_rpmpmmStage0.area.checkSlice .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records (180,4) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Area_checked :
    ppmp_node_rpmpmmStage0.area.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 4)] ppmp_node_rpmpmmStage0Records_eq (by decide +kernel) ppmp_node_rpmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage0Area0_checked, ppmp_node_rpmpmmStage0Area1_checked, ppmp_node_rpmpmmStage0Area2_checked, ppmp_node_rpmpmmStage0Area3_checked, ppmp_node_rpmpmmStage0Area4_checked, ppmp_node_rpmpmmStage0Area5_checked, ppmp_node_rpmpmmStage0Area6_checked, ppmp_node_rpmpmmStage0Area7_checked, ppmp_node_rpmpmmStage0Area8_checked, ppmp_node_rpmpmmStage0Area9_checked, ppmp_node_rpmpmmStage0Area10_checked, ppmp_node_rpmpmmStage0Area11_checked, ppmp_node_rpmpmmStage0Area12_checked, ppmp_node_rpmpmmStage0Area13_checked, ppmp_node_rpmpmmStage0Area14_checked, ppmp_node_rpmpmmStage0Area15_checked]

theorem ppmp_node_rpmpmmStage0Factors0_checked :
    (listSlice ppmp_node_rpmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Factors1_checked :
    (listSlice ppmp_node_rpmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Factors2_checked :
    (listSlice ppmp_node_rpmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Factors3_checked :
    (listSlice ppmp_node_rpmpmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Factors4_checked :
    (listSlice ppmp_node_rpmpmmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Factors_checked : ppmp_node_rpmpmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage0Factors0_checked, ppmp_node_rpmpmmStage0Factors1_checked, ppmp_node_rpmpmmStage0Factors2_checked, ppmp_node_rpmpmmStage0Factors3_checked, ppmp_node_rpmpmmStage0Factors4_checked]

def ppmp_node_rpmpmmStage0CutData1 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rpmpmmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (288949) 500000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmpmmStage0Cut1_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0CutData1 = some ppmp_node_rpmpmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData2 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rpmpmmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (774679) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (195147) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmpmmStage0Cut2_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox1 ppmp_node_rpmpmmStage0CutData2 = some ppmp_node_rpmpmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData3 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rpmpmmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (528107) 1000000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmpmmStage0Cut3_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox2 ppmp_node_rpmpmmStage0CutData3 = some ppmp_node_rpmpmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData4 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rpmpmmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (303173) 1000000), (mkRat (812347) 1000000)), ((mkRat (94333) 500000), (mkRat (312373) 500000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rpmpmmStage0Cut4_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox3 ppmp_node_rpmpmmStage0CutData4 = some ppmp_node_rpmpmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData5 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rpmpmmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (303173) 1000000), (mkRat (812347) 1000000)), ((mkRat (94333) 500000), (mkRat (557011) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (451499) 1000000), (mkRat (812347) 1000000)), ((mkRat (19971) 40000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut5_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox4 ppmp_node_rpmpmmStage0CutData5 = some ppmp_node_rpmpmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData6 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rpmpmmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (399447) 1000000), (mkRat (812347) 1000000)), ((mkRat (94333) 500000), (mkRat (507403) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (45367) 100000), (mkRat (800947) 1000000)), ((mkRat (142753) 250000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut6_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox5 ppmp_node_rpmpmmStage0CutData6 = some ppmp_node_rpmpmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData7 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rpmpmmStage0CutBox7 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54823) 125000), (mkRat (812347) 1000000)), ((mkRat (254693) 1000000), (mkRat (24789) 50000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (455787) 1000000), (mkRat (800947) 1000000)), ((mkRat (59139) 100000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut7_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox6 ppmp_node_rpmpmmStage0CutData7 = some ppmp_node_rpmpmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData8 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rpmpmmStage0CutBox8 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (120049) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (127397) 250000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (24789) 50000)), ((mkRat (777031) 1000000), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (455787) 1000000), (mkRat (800947) 1000000)), ((mkRat (608163) 1000000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut8_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox7 ppmp_node_rpmpmmStage0CutData8 = some ppmp_node_rpmpmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData9 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rpmpmmStage0CutBox9 : Box := [((mkRat (410441) 1000000), (mkRat (701127) 1000000)), ((mkRat (288949) 500000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (212627) 1000000)), ((mkRat (120049) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (127397) 250000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (24789) 50000)), ((mkRat (12689) 15625), 1), ((mkRat (458561) 1000000), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (455787) 1000000), (mkRat (800947) 1000000)), ((mkRat (645261) 1000000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut9_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox8 ppmp_node_rpmpmmStage0CutData9 = some ppmp_node_rpmpmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData10 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rpmpmmStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (701127) 1000000)), ((mkRat (295349) 500000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (212627) 1000000)), ((mkRat (120049) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (127397) 250000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (226943) 500000)), ((mkRat (12689) 15625), 1), ((mkRat (28889) 62500), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (408623) 500000)), ((mkRat (854193) 1000000), 1), ((mkRat (455787) 1000000), (mkRat (800947) 1000000)), ((mkRat (645261) 1000000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut10_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox9 ppmp_node_rpmpmmStage0CutData10 = some ppmp_node_rpmpmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData11 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rpmpmmStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (701127) 1000000)), ((mkRat (295349) 500000), (mkRat (863) 1000)), ((mkRat (104243) 1000000), (mkRat (212627) 1000000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (127397) 250000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (226943) 500000)), ((mkRat (883033) 1000000), 1), ((mkRat (28889) 62500), (mkRat (599827) 1000000)), ((mkRat (317671) 500000), (mkRat (812343) 1000000)), ((mkRat (427861) 500000), 1), ((mkRat (455787) 1000000), (mkRat (800947) 1000000)), ((mkRat (645261) 1000000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut11_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox10 ppmp_node_rpmpmmStage0CutData11 = some ppmp_node_rpmpmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData12 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rpmpmmStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (17527) 25000)), ((mkRat (295349) 500000), (mkRat (863) 1000)), ((mkRat (104243) 1000000), (mkRat (212627) 1000000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (127397) 250000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (226943) 500000)), ((mkRat (883033) 1000000), 1), ((mkRat (28889) 62500), (mkRat (23581) 40000)), ((mkRat (325723) 500000), (mkRat (812343) 1000000)), ((mkRat (884691) 1000000), 1), ((mkRat (455787) 1000000), (mkRat (152639) 200000)), ((mkRat (645261) 1000000), (mkRat (866609) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut12_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox11 ppmp_node_rpmpmmStage0CutData12 = some ppmp_node_rpmpmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData13 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rpmpmmStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (17527) 25000)), ((mkRat (295349) 500000), (mkRat (863) 1000)), ((mkRat (104243) 1000000), (mkRat (212627) 1000000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (539251) 1000000), (mkRat (50149) 62500)), ((mkRat (254693) 1000000), (mkRat (226943) 500000)), ((mkRat (883033) 1000000), 1), ((mkRat (28889) 62500), (mkRat (23581) 40000)), ((mkRat (325723) 500000), (mkRat (812343) 1000000)), ((mkRat (884691) 1000000), 1), ((mkRat (496497) 1000000), (mkRat (152639) 200000)), ((mkRat (336021) 500000), (mkRat (34527) 40000))]
theorem ppmp_node_rpmpmmStage0Cut13_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox12 ppmp_node_rpmpmmStage0CutData13 = some ppmp_node_rpmpmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData14 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rpmpmmStage0CutBox14 : Box := [((mkRat (410543) 1000000), (mkRat (17527) 25000)), ((mkRat (295349) 500000), (mkRat (863) 1000)), ((mkRat (104243) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (539251) 1000000), (mkRat (397467) 500000)), ((mkRat (64443) 250000), (mkRat (107591) 250000)), ((mkRat (883033) 1000000), 1), ((mkRat (28889) 62500), (mkRat (23581) 40000)), ((mkRat (325723) 500000), (mkRat (812343) 1000000)), ((mkRat (884691) 1000000), 1), ((mkRat (530799) 1000000), (mkRat (152639) 200000)), ((mkRat (336021) 500000), (mkRat (34527) 40000))]
theorem ppmp_node_rpmpmmStage0Cut14_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox13 ppmp_node_rpmpmmStage0CutData14 = some ppmp_node_rpmpmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData15 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rpmpmmStage0CutBox15 : Box := [((mkRat (410543) 1000000), (mkRat (17527) 25000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (539251) 1000000), (mkRat (397467) 500000)), ((mkRat (64443) 250000), (mkRat (107591) 250000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (23581) 40000)), ((mkRat (325723) 500000), (mkRat (812343) 1000000)), ((mkRat (884691) 1000000), 1), ((mkRat (530799) 1000000), (mkRat (152639) 200000)), ((mkRat (336021) 500000), (mkRat (34527) 40000))]
theorem ppmp_node_rpmpmmStage0Cut15_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox14 ppmp_node_rpmpmmStage0CutData15 = some ppmp_node_rpmpmmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData16 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rpmpmmStage0CutBox16 : Box := [((mkRat (410543) 1000000), (mkRat (700049) 1000000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (539251) 1000000), (mkRat (397467) 500000)), ((mkRat (64443) 250000), (mkRat (107591) 250000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (180141) 200000), 1), ((mkRat (530799) 1000000), (mkRat (152639) 200000)), ((mkRat (336021) 500000), (mkRat (34527) 40000))]
theorem ppmp_node_rpmpmmStage0Cut16_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox15 ppmp_node_rpmpmmStage0CutData16 = some ppmp_node_rpmpmmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData17 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 80).take 5
def ppmp_node_rpmpmmStage0CutBox17 : Box := [((mkRat (410543) 1000000), (mkRat (700049) 1000000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (397467) 500000)), ((mkRat (64443) 250000), (mkRat (10321) 25000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (180141) 200000), 1), ((mkRat (530799) 1000000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut17_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox16 ppmp_node_rpmpmmStage0CutData17 = some ppmp_node_rpmpmmStage0CutBox17 := by
  decide +kernel

def ppmp_node_rpmpmmStage0CutData18 : List Cut := (ppmp_node_rpmpmmStage0.coordinate.updates.drop 85).take 5
def ppmp_node_rpmpmmStage0CutBox18 : Box := [((mkRat (410543) 1000000), (mkRat (700049) 1000000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (180141) 200000), 1), ((mkRat (69361) 125000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]
theorem ppmp_node_rpmpmmStage0Cut18_checked : fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0CutBox17 ppmp_node_rpmpmmStage0CutData18 = some ppmp_node_rpmpmmStage0CutBox18 := by
  decide +kernel

theorem ppmp_node_rpmpmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0.coordinate.updates = some ppmp_node_rpmpmmStage0.coordinate.final := by
  let chunks := ppmp_node_rpmpmmStage0CutData1 ++ (ppmp_node_rpmpmmStage0CutData2 ++ (ppmp_node_rpmpmmStage0CutData3 ++ (ppmp_node_rpmpmmStage0CutData4 ++ (ppmp_node_rpmpmmStage0CutData5 ++ (ppmp_node_rpmpmmStage0CutData6 ++ (ppmp_node_rpmpmmStage0CutData7 ++ (ppmp_node_rpmpmmStage0CutData8 ++ (ppmp_node_rpmpmmStage0CutData9 ++ (ppmp_node_rpmpmmStage0CutData10 ++ (ppmp_node_rpmpmmStage0CutData11 ++ (ppmp_node_rpmpmmStage0CutData12 ++ (ppmp_node_rpmpmmStage0CutData13 ++ (ppmp_node_rpmpmmStage0CutData14 ++ (ppmp_node_rpmpmmStage0CutData15 ++ (ppmp_node_rpmpmmStage0CutData16 ++ (ppmp_node_rpmpmmStage0CutData17 ++ (ppmp_node_rpmpmmStage0CutData18)))))))))))))))))
  have hUpdates : chunks = ppmp_node_rpmpmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmpmmStage0CutBox18 = ppmp_node_rpmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0Input updates = some ppmp_node_rpmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut16_checked (fastRefineBox_compose ppmp_node_rpmpmmStage0Cut17_checked (ppmp_node_rpmpmmStage0Cut18_checked)))))))))))))))))))

theorem ppmp_node_rpmpmmStage0Coordinate_checked :
    ppmp_node_rpmpmmStage0.coordinate.check .ppmp ppmp_node_rpmpmmStage0Input ppmp_node_rpmpmmStage0Facts3 ppmp_node_rpmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmpmmStage0Factors_checked ppmp_node_rpmpmmStage0Cuts_checked

theorem ppmp_node_rpmpmmStage0_checked : ppmp_node_rpmpmmStage0.check .ppmp ppmp_node_rpmpmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmpmmStage0Signs_checked ppmp_node_rpmpmmStage0Area_checked (ppmp_node_rpmpmmStage0Records_eq ▸ ppmp_node_rpmpmmStage0Coordinate_checked)

def ppmp_node_rpmpmmStage1Input : Box := [((mkRat (410543) 1000000), (mkRat (700049) 1000000)), ((mkRat (601021) 1000000), (mkRat (833123) 1000000)), ((mkRat (107763) 1000000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (56473) 62500), 1), ((mkRat (472727) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (180141) 200000), 1), ((mkRat (69361) 125000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]

def ppmp_node_rpmpmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmpmmStage1SignData1 : List SignStep := (ppmp_node_rpmpmmStage1.signs.drop 0).take 8
def ppmp_node_rpmpmmStage1Facts1 : List SFact := ppmp_node_rpmpmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage1Facts0
theorem ppmp_node_rpmpmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts0 ppmp_node_rpmpmmStage1SignData1 = some ppmp_node_rpmpmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rpmpmmStage1SignData2 : List SignStep := (ppmp_node_rpmpmmStage1.signs.drop 8).take 8
def ppmp_node_rpmpmmStage1Facts2 : List SFact := ppmp_node_rpmpmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage1Facts1
theorem ppmp_node_rpmpmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts1 ppmp_node_rpmpmmStage1SignData2 = some ppmp_node_rpmpmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rpmpmmStage1SignData3 : List SignStep := (ppmp_node_rpmpmmStage1.signs.drop 16).take 5
def ppmp_node_rpmpmmStage1Facts3 : List SFact := ppmp_node_rpmpmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmStage1Facts2
theorem ppmp_node_rpmpmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts2 ppmp_node_rpmpmmStage1SignData3 = some ppmp_node_rpmpmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts0 ppmp_node_rpmpmmStage1.signs = some ppmp_node_rpmpmmStage1Facts3 := by
  let chunks := ppmp_node_rpmpmmStage1SignData1 ++ (ppmp_node_rpmpmmStage1SignData2 ++ (ppmp_node_rpmpmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rpmpmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts0 steps = some ppmp_node_rpmpmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rpmpmmStage1Signs1_checked (replaySigns_compose ppmp_node_rpmpmmStage1Signs2_checked (ppmp_node_rpmpmmStage1Signs3_checked)))

theorem ppmp_node_rpmpmmStage1Seeds0_checked :
    (listSlice ppmp_node_rpmpmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Seeds1_checked :
    (listSlice ppmp_node_rpmpmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Seeds2_checked :
    (listSlice ppmp_node_rpmpmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Seeds3_checked :
    (listSlice ppmp_node_rpmpmmStage1.area.seeds (24,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Seeds_checked : ppmp_node_rpmpmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage1Seeds0_checked, ppmp_node_rpmpmmStage1Seeds1_checked, ppmp_node_rpmpmmStage1Seeds2_checked, ppmp_node_rpmpmmStage1Seeds3_checked]

def ppmp_node_rpmpmmStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (246744964403) 1000000000000))⟩,
    ⟨13, true, ((mkRat (410543) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (23184594839) 62500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (601021) 1000000))⟩,
    ⟨34, true, ((mkRat (477519689007) 500000000000))⟩,
    ⟨38, true, ((mkRat (369174845477) 500000000000))⟩,
    ⟨47, true, ((mkRat (96569968211) 125000000000))⟩,
    ⟨48, true, ((mkRat (438311) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (156439249981) 1000000000000))⟩,
    ⟨34, false, ((mkRat (985705992391) 1000000000000))⟩,
    ⟨37, false, ((mkRat (30554800101) 62500000000))⟩,
    ⟨38, false, ((mkRat (46434230093) 50000000000))⟩,
    ⟨78, false, ((mkRat (34357936297) 50000000000))⟩,
    ⟨134, false, ((mkRat (32855947191) 50000000000))⟩,
    ⟨348, false, ((mkRat (150412421223) 250000000000))⟩,
    ⟨478, false, ((mkRat (88887155067) 250000000000))⟩,
    ⟨36, false, ((mkRat (302877) 1000000))⟩,
    ⟨79, false, ((mkRat (501159) 1000000))⟩,
    ⟨134, true, ((mkRat (419309) 1000000))⟩,
    ⟨36, true, ((mkRat (96633) 500000))⟩,
    ⟨489, true, ((mkRat (2427) 25000))⟩,
    ⟨146, true, ((mkRat (148649) 500000))⟩,
    ⟨79, true, ((mkRat (329507) 1000000))⟩,
    ⟨37, true, ((mkRat (189633) 500000))⟩,
    ⟨134, true, ((mkRat (241649) 500000))⟩,
    ⟨478, true, ((mkRat (7077) 25000))⟩,
    ⟨489, true, ((mkRat (3051) 31250))⟩,
    ⟨26, true, ((mkRat (186657) 1000000))⟩,
    ⟨46, false, ((mkRat (693537) 1000000))⟩,
    ⟨39, true, ((mkRat (311897) 500000))⟩,
    ⟨27, true, ((mkRat (372657) 1000000))⟩,
    ⟨38, true, ((mkRat (404897) 500000))⟩,
    ⟨478, true, ((mkRat (17727) 62500))⟩,
    ⟨379, true, ((mkRat (3139) 31250))⟩,
    ⟨489, true, ((mkRat (97707) 1000000))⟩,
    ⟨146, true, ((mkRat (309471) 1000000))⟩,
    ⟨348, true, ((mkRat (415351) 1000000))⟩,
    ⟨79, true, ((mkRat (345977) 1000000))⟩,
    ⟨48, true, ((mkRat (88341) 200000))⟩,
    ⟨134, true, ((mkRat (495471) 1000000))⟩,
    ⟨478, true, ((mkRat (283707) 1000000))⟩,
    ⟨489, true, ((mkRat (98177) 1000000))⟩,
    ⟨39, true, ((mkRat (642481) 1000000))⟩,
    ⟨38, true, ((mkRat (828481) 1000000))⟩,
    ⟨478, true, ((mkRat (284177) 1000000))⟩,
    ⟨379, true, ((mkRat (102319) 1000000))⟩,
    ⟨489, true, ((mkRat (307) 3125))⟩,
    ⟨146, true, ((mkRat (311787) 1000000))⟩,
    ⟨348, true, ((mkRat (105287) 250000))⟩,
    ⟨79, true, ((mkRat (70161) 200000))⟩,
    ⟨48, true, ((mkRat (223751) 500000))⟩,
    ⟨134, true, ((mkRat (497787) 1000000))⟩,
    ⟨478, true, ((mkRat (3553) 12500))⟩,
    ⟨489, true, ((mkRat (99033) 1000000))⟩,
    ⟨39, true, ((mkRat (647369) 1000000))⟩,
    ⟨38, true, ((mkRat (833369) 1000000))⟩,
    ⟨478, true, ((mkRat (285033) 1000000))⟩,
    ⟨379, true, ((mkRat (12851) 125000))⟩,
    ⟨489, true, ((mkRat (99141) 1000000))⟩,
    ⟨146, true, ((mkRat (312227) 1000000))⟩,
    ⟨348, true, ((mkRat (16947) 40000))⟩,
    ⟨79, true, ((mkRat (35291) 100000))⟩,
    ⟨48, true, ((mkRat (450029) 1000000))⟩,
    ⟨134, true, ((mkRat (498227) 1000000))⟩,
    ⟨478, true, ((mkRat (285141) 1000000))⟩,
    ⟨489, true, ((mkRat (99497) 1000000))⟩,
    ⟨39, true, ((mkRat (81081) 125000))⟩,
    ⟨38, true, ((mkRat (104331) 125000))⟩,
    ⟨478, true, ((mkRat (285497) 1000000))⟩,
    ⟨379, true, ((mkRat (12867) 125000))⟩,
    ⟨489, true, ((mkRat (49773) 500000))⟩,
    ⟨146, true, ((mkRat (312311) 1000000))⟩,
    ⟨348, true, ((mkRat (212273) 500000))⟩,
    ⟨79, true, ((mkRat (88409) 250000))⟩,
    ⟨48, true, ((mkRat (4509) 10000))⟩,
    ⟨134, true, ((mkRat (498311) 1000000))⟩,
    ⟨478, true, ((mkRat (142773) 500000))⟩,
    ⟨489, true, ((mkRat (9967) 100000))⟩,
    ⟨39, true, ((mkRat (324491) 500000))⟩,
    ⟨38, true, ((mkRat (417491) 500000))⟩,
    ⟨478, true, ((mkRat (28567) 100000))⟩,
    ⟨379, true, ((mkRat (10297) 100000))⟩,
    ⟨489, true, ((mkRat (99687) 1000000))⟩,
    ⟨146, true, ((mkRat (312327) 1000000))⟩,
    ⟨348, true, ((mkRat (424817) 1000000))⟩,
    ⟨79, true, ((mkRat (176931) 500000))⟩,
    ⟨48, true, ((mkRat (451171) 1000000))⟩,
    ⟨134, true, ((mkRat (498327) 1000000))⟩,
    ⟨478, true, ((mkRat (285687) 1000000))⟩,
    ⟨489, true, ((mkRat (49863) 500000))⟩,
    ⟨39, true, ((mkRat (64907) 100000))⟩,
    ⟨38, true, ((mkRat (83507) 100000))⟩,
    ⟨478, true, ((mkRat (142863) 500000))⟩,
    ⟨379, true, ((mkRat (102979) 1000000))⟩,
    ⟨489, true, ((mkRat (99731) 1000000))⟩,
    ⟨146, true, ((mkRat (31233) 100000))⟩,
    ⟨348, true, ((mkRat (424897) 1000000))⟩,
    ⟨79, true, ((mkRat (353929) 1000000))⟩,
    ⟨48, true, ((mkRat (451251) 1000000))⟩,
    ⟨134, true, ((mkRat (49833) 100000))⟩,
    ⟨478, true, ((mkRat (285731) 1000000))⟩,
    ⟨489, true, ((mkRat (99743) 1000000))⟩,
    ⟨39, true, ((mkRat (649093) 1000000))⟩,
    ⟨38, true, ((mkRat (835093) 1000000))⟩,
    ⟨478, true, ((mkRat (285743) 1000000))⟩,
    ⟨379, true, ((mkRat (102981) 1000000))⟩,
    ⟨489, true, ((mkRat (3117) 31250))⟩,
    ⟨146, true, ((mkRat (312331) 1000000))⟩,
    ⟨348, true, ((mkRat (10623) 25000))⟩,
    ⟨79, true, ((mkRat (353947) 1000000))⟩,
    ⟨48, true, ((mkRat (225637) 500000))⟩,
    ⟨134, true, ((mkRat (498331) 1000000))⟩,
    ⟨478, true, ((mkRat (17859) 62500))⟩,
    ⟨489, true, ((mkRat (99747) 1000000))⟩,
    ⟨39, true, ((mkRat (649099) 1000000))⟩,
    ⟨38, true, ((mkRat (835099) 1000000))⟩,
    ⟨478, true, ((mkRat (285747) 1000000))⟩,
    ⟨379, true, ((mkRat (51491) 500000))⟩,
    ⟨489, true, ((mkRat (24937) 250000))⟩,
    ⟨348, true, ((mkRat (212463) 500000))⟩,
    ⟨79, true, ((mkRat (353953) 1000000))⟩,
    ⟨13, false, ((mkRat (128763) 200000))⟩,
    ⟨48, true, ((mkRat (5641) 12500))⟩,
    ⟨478, true, ((mkRat (71437) 250000))⟩,
    ⟨489, true, ((mkRat (99749) 1000000))⟩,
    ⟨39, true, ((mkRat (6491) 10000))⟩,
    ⟨38, true, ((mkRat (8351) 10000))⟩,
    ⟨478, true, ((mkRat (285749) 1000000))⟩]
theorem ppmp_node_rpmpmmStage1Records_eq : ppmp_node_rpmpmmStage1Records = ppmp_node_rpmpmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmpmmStage1Area0_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area1_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area2_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area3_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area4_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area5_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area6_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area7_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area8_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area9_checked :
    ppmp_node_rpmpmmStage1.area.checkSlice .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records (108,4) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Area_checked :
    ppmp_node_rpmpmmStage1.area.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmpmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 4)] ppmp_node_rpmpmmStage1Records_eq (by decide +kernel) ppmp_node_rpmpmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage1Area0_checked, ppmp_node_rpmpmmStage1Area1_checked, ppmp_node_rpmpmmStage1Area2_checked, ppmp_node_rpmpmmStage1Area3_checked, ppmp_node_rpmpmmStage1Area4_checked, ppmp_node_rpmpmmStage1Area5_checked, ppmp_node_rpmpmmStage1Area6_checked, ppmp_node_rpmpmmStage1Area7_checked, ppmp_node_rpmpmmStage1Area8_checked, ppmp_node_rpmpmmStage1Area9_checked]

theorem ppmp_node_rpmpmmStage1Factors0_checked :
    (listSlice ppmp_node_rpmpmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Factors1_checked :
    (listSlice ppmp_node_rpmpmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Factors2_checked :
    (listSlice ppmp_node_rpmpmmStage1.coordinate.factors (16,3)).all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Factors_checked : ppmp_node_rpmpmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmpmmStage1Factors0_checked, ppmp_node_rpmpmmStage1Factors1_checked, ppmp_node_rpmpmmStage1Factors2_checked]

def ppmp_node_rpmpmmStage1CutData1 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rpmpmmStage1CutBox1 : Box := [((mkRat (410543) 1000000), (mkRat (128763) 200000)), ((mkRat (39729) 62500), (mkRat (833123) 1000000)), ((mkRat (27907) 250000), (mkRat (100597) 500000)), ((mkRat (132643) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (56473) 62500), 1), ((mkRat (480129) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (806959) 1000000)), ((mkRat (908973) 1000000), 1), ((mkRat (69361) 125000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut1_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1CutData1 = some ppmp_node_rpmpmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData2 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rpmpmmStage1CutBox2 : Box := [((mkRat (83233) 200000), (mkRat (128763) 200000)), ((mkRat (39729) 62500), (mkRat (165347) 200000)), ((mkRat (27907) 250000), (mkRat (100597) 500000)), ((mkRat (144451) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (915311) 1000000), 1), ((mkRat (480129) 1000000), (mkRat (73281) 125000)), ((mkRat (33089) 50000), (mkRat (402027) 500000)), ((mkRat (908973) 1000000), 1), ((mkRat (69361) 125000), (mkRat (15013) 20000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut2_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox1 ppmp_node_rpmpmmStage1CutData2 = some ppmp_node_rpmpmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData3 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rpmpmmStage1CutBox3 : Box := [((mkRat (83233) 200000), (mkRat (122783) 200000)), ((mkRat (39729) 62500), (mkRat (165347) 200000)), ((mkRat (27907) 250000), (mkRat (100597) 500000)), ((mkRat (144451) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (138983) 250000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (10321) 25000)), ((mkRat (915311) 1000000), 1), ((mkRat (480129) 1000000), (mkRat (566787) 1000000)), ((mkRat (86763) 125000), (mkRat (402027) 500000)), ((mkRat (925849) 1000000), 1), ((mkRat (69361) 125000), (mkRat (739011) 1000000)), ((mkRat (697949) 1000000), (mkRat (862083) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut3_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox2 ppmp_node_rpmpmmStage1CutData3 = some ppmp_node_rpmpmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData4 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rpmpmmStage1CutBox4 : Box := [((mkRat (83233) 200000), (mkRat (122783) 200000)), ((mkRat (39729) 62500), (mkRat (165347) 200000)), ((mkRat (27907) 250000), (mkRat (100597) 500000)), ((mkRat (144451) 1000000), (mkRat (223469) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117713) 200000), (mkRat (158193) 200000)), ((mkRat (65713) 250000), (mkRat (48523) 125000)), ((mkRat (915311) 1000000), 1), ((mkRat (480129) 1000000), (mkRat (566787) 1000000)), ((mkRat (86763) 125000), (mkRat (402027) 500000)), ((mkRat (925849) 1000000), 1), ((mkRat (23701) 40000), (mkRat (739011) 1000000)), ((mkRat (71967) 100000), (mkRat (33951) 40000))]
theorem ppmp_node_rpmpmmStage1Cut4_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox3 ppmp_node_rpmpmmStage1CutData4 = some ppmp_node_rpmpmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData5 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rpmpmmStage1CutBox5 : Box := [((mkRat (83233) 200000), (mkRat (122783) 200000)), ((mkRat (39729) 62500), (mkRat (165347) 200000)), ((mkRat (27907) 250000), (mkRat (19017) 100000)), ((mkRat (144451) 1000000), (mkRat (220091) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117713) 200000), (mkRat (156057) 200000)), ((mkRat (134143) 500000), (mkRat (48523) 125000)), ((mkRat (915311) 1000000), 1), ((mkRat (480129) 1000000), (mkRat (566787) 1000000)), ((mkRat (86763) 125000), (mkRat (402027) 500000)), ((mkRat (925849) 1000000), 1), ((mkRat (23701) 40000), (mkRat (739011) 1000000)), ((mkRat (71967) 100000), (mkRat (33951) 40000))]
theorem ppmp_node_rpmpmmStage1Cut5_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox4 ppmp_node_rpmpmmStage1CutData5 = some ppmp_node_rpmpmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData6 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rpmpmmStage1CutBox6 : Box := [((mkRat (52819) 125000), (mkRat (122783) 200000)), ((mkRat (65749) 100000), (mkRat (165347) 200000)), ((mkRat (11249) 100000), (mkRat (19017) 100000)), ((mkRat (75743) 500000), (mkRat (220091) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117713) 200000), (mkRat (156057) 200000)), ((mkRat (134143) 500000), (mkRat (48523) 125000)), ((mkRat (915311) 1000000), 1), ((mkRat (482229) 1000000), (mkRat (566787) 1000000)), ((mkRat (86763) 125000), (mkRat (402027) 500000)), ((mkRat (925849) 1000000), 1), ((mkRat (23701) 40000), (mkRat (739011) 1000000)), ((mkRat (71967) 100000), (mkRat (33951) 40000))]
theorem ppmp_node_rpmpmmStage1Cut6_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox5 ppmp_node_rpmpmmStage1CutData6 = some ppmp_node_rpmpmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData7 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rpmpmmStage1CutBox7 : Box := [((mkRat (52819) 125000), (mkRat (76437) 125000)), ((mkRat (65749) 100000), (mkRat (816259) 1000000)), ((mkRat (11249) 100000), (mkRat (19017) 100000)), ((mkRat (75743) 500000), (mkRat (220091) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117713) 200000), (mkRat (156057) 200000)), ((mkRat (134143) 500000), (mkRat (48523) 125000)), ((mkRat (235871) 250000), 1), ((mkRat (482229) 1000000), (mkRat (111231) 200000)), ((mkRat (86763) 125000), (mkRat (795289) 1000000)), ((mkRat (925849) 1000000), 1), ((mkRat (23701) 40000), (mkRat (739011) 1000000)), ((mkRat (71967) 100000), (mkRat (33951) 40000))]
theorem ppmp_node_rpmpmmStage1Cut7_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox6 ppmp_node_rpmpmmStage1CutData7 = some ppmp_node_rpmpmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData8 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rpmpmmStage1CutBox8 : Box := [((mkRat (52819) 125000), (mkRat (76437) 125000)), ((mkRat (65749) 100000), (mkRat (816259) 1000000)), ((mkRat (11249) 100000), (mkRat (19017) 100000)), ((mkRat (75743) 500000), (mkRat (220091) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (117713) 200000), (mkRat (156057) 200000)), ((mkRat (134143) 500000), (mkRat (48523) 125000)), ((mkRat (235871) 250000), 1), ((mkRat (482229) 1000000), (mkRat (111231) 200000)), ((mkRat (87921) 125000), (mkRat (795289) 1000000)), ((mkRat (939907) 1000000), 1), ((mkRat (23701) 40000), (mkRat (726507) 1000000)), ((mkRat (370751) 500000), (mkRat (845063) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut8_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox7 ppmp_node_rpmpmmStage1CutData8 = some ppmp_node_rpmpmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData9 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rpmpmmStage1CutBox9 : Box := [((mkRat (52819) 125000), (mkRat (76437) 125000)), ((mkRat (65749) 100000), (mkRat (816259) 1000000)), ((mkRat (11249) 100000), (mkRat (19017) 100000)), ((mkRat (75743) 500000), (mkRat (220091) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12447) 20000), (mkRat (768433) 1000000)), ((mkRat (54723) 200000), (mkRat (45173) 125000)), ((mkRat (235871) 250000), 1), ((mkRat (482229) 1000000), (mkRat (111231) 200000)), ((mkRat (87921) 125000), (mkRat (795289) 1000000)), ((mkRat (939907) 1000000), 1), ((mkRat (153637) 250000), (mkRat (726507) 1000000)), ((mkRat (370751) 500000), (mkRat (845063) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut9_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox8 ppmp_node_rpmpmmStage1CutData9 = some ppmp_node_rpmpmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData10 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rpmpmmStage1CutBox10 : Box := [((mkRat (52819) 125000), (mkRat (76437) 125000)), ((mkRat (670059) 1000000), (mkRat (816259) 1000000)), ((mkRat (56967) 500000), (mkRat (36691) 200000)), ((mkRat (75743) 500000), (mkRat (219333) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12447) 20000), (mkRat (768433) 1000000)), ((mkRat (54723) 200000), (mkRat (45173) 125000)), ((mkRat (235871) 250000), 1), ((mkRat (12169) 25000), (mkRat (111231) 200000)), ((mkRat (87921) 125000), (mkRat (795289) 1000000)), ((mkRat (939907) 1000000), 1), ((mkRat (153637) 250000), (mkRat (726507) 1000000)), ((mkRat (370751) 500000), (mkRat (845063) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut10_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox9 ppmp_node_rpmpmmStage1CutData10 = some ppmp_node_rpmpmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData11 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rpmpmmStage1CutBox11 : Box := [((mkRat (106003) 250000), (mkRat (76437) 125000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (36691) 200000)), ((mkRat (76043) 500000), (mkRat (219333) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12447) 20000), (mkRat (768433) 1000000)), ((mkRat (54723) 200000), (mkRat (45173) 125000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (111231) 200000)), ((mkRat (87921) 125000), (mkRat (394849) 500000)), ((mkRat (939907) 1000000), 1), ((mkRat (153637) 250000), (mkRat (726507) 1000000)), ((mkRat (370751) 500000), (mkRat (845063) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut11_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox10 ppmp_node_rpmpmmStage1CutData11 = some ppmp_node_rpmpmmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData12 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rpmpmmStage1CutBox12 : Box := [((mkRat (106003) 250000), (mkRat (305303) 500000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (36691) 200000)), ((mkRat (76043) 500000), (mkRat (219333) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (12447) 20000), (mkRat (768433) 1000000)), ((mkRat (54723) 200000), (mkRat (45173) 125000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (275923) 500000)), ((mkRat (708841) 1000000), (mkRat (394849) 500000)), ((mkRat (189647) 200000), 1), ((mkRat (153637) 250000), (mkRat (714417) 1000000)), ((mkRat (370751) 500000), (mkRat (845063) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut12_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox11 ppmp_node_rpmpmmStage1CutData12 = some ppmp_node_rpmpmmStage1CutBox12 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData13 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rpmpmmStage1CutBox13 : Box := [((mkRat (106003) 250000), (mkRat (305303) 500000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (36691) 200000)), ((mkRat (76043) 500000), (mkRat (219333) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (25657) 40000), (mkRat (768433) 1000000)), ((mkRat (54723) 200000), (mkRat (3471) 10000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (275923) 500000)), ((mkRat (708841) 1000000), (mkRat (394849) 500000)), ((mkRat (189647) 200000), 1), ((mkRat (125777) 200000), (mkRat (714417) 1000000)), ((mkRat (378001) 500000), (mkRat (843559) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut13_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox12 ppmp_node_rpmpmmStage1CutData13 = some ppmp_node_rpmpmmStage1CutBox13 := by
  decide +kernel

def ppmp_node_rpmpmmStage1CutData14 : List Cut := (ppmp_node_rpmpmmStage1.coordinate.updates.drop 65).take 4
def ppmp_node_rpmpmmStage1CutBox14 : Box := [((mkRat (106003) 250000), (mkRat (305303) 500000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (91439) 500000)), ((mkRat (76043) 500000), (mkRat (218061) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (25657) 40000), (mkRat (758851) 1000000)), ((mkRat (278737) 1000000), (mkRat (3471) 10000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (275923) 500000)), ((mkRat (708841) 1000000), (mkRat (394849) 500000)), ((mkRat (189647) 200000), 1), ((mkRat (125777) 200000), (mkRat (714417) 1000000)), ((mkRat (378001) 500000), (mkRat (843559) 1000000))]
theorem ppmp_node_rpmpmmStage1Cut14_checked : fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1CutBox13 ppmp_node_rpmpmmStage1CutData14 = some ppmp_node_rpmpmmStage1CutBox14 := by
  decide +kernel

theorem ppmp_node_rpmpmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1.coordinate.updates = some ppmp_node_rpmpmmStage1.coordinate.final := by
  let chunks := ppmp_node_rpmpmmStage1CutData1 ++ (ppmp_node_rpmpmmStage1CutData2 ++ (ppmp_node_rpmpmmStage1CutData3 ++ (ppmp_node_rpmpmmStage1CutData4 ++ (ppmp_node_rpmpmmStage1CutData5 ++ (ppmp_node_rpmpmmStage1CutData6 ++ (ppmp_node_rpmpmmStage1CutData7 ++ (ppmp_node_rpmpmmStage1CutData8 ++ (ppmp_node_rpmpmmStage1CutData9 ++ (ppmp_node_rpmpmmStage1CutData10 ++ (ppmp_node_rpmpmmStage1CutData11 ++ (ppmp_node_rpmpmmStage1CutData12 ++ (ppmp_node_rpmpmmStage1CutData13 ++ (ppmp_node_rpmpmmStage1CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rpmpmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rpmpmmStage1CutBox14 = ppmp_node_rpmpmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1Input updates = some ppmp_node_rpmpmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rpmpmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rpmpmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut11_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut12_checked (fastRefineBox_compose ppmp_node_rpmpmmStage1Cut13_checked (ppmp_node_rpmpmmStage1Cut14_checked)))))))))))))))

theorem ppmp_node_rpmpmmStage1Coordinate_checked :
    ppmp_node_rpmpmmStage1.coordinate.check .ppmp ppmp_node_rpmpmmStage1Input ppmp_node_rpmpmmStage1Facts3 ppmp_node_rpmpmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rpmpmmStage1Factors_checked ppmp_node_rpmpmmStage1Cuts_checked

theorem ppmp_node_rpmpmmStage1_checked : ppmp_node_rpmpmmStage1.check .ppmp ppmp_node_rpmpmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rpmpmmStage1Signs_checked ppmp_node_rpmpmmStage1Area_checked (ppmp_node_rpmpmmStage1Records_eq ▸ ppmp_node_rpmpmmStage1Coordinate_checked)

def ppmp_node_rpmpmmEndInput : Box := [((mkRat (106003) 250000), (mkRat (305303) 500000)), ((mkRat (670059) 1000000), (mkRat (804259) 1000000)), ((mkRat (56967) 500000), (mkRat (91439) 500000)), ((mkRat (76043) 500000), (mkRat (218061) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (25657) 40000), (mkRat (758851) 1000000)), ((mkRat (278737) 1000000), (mkRat (3471) 10000)), ((mkRat (953779) 1000000), 1), ((mkRat (12169) 25000), (mkRat (275923) 500000)), ((mkRat (708841) 1000000), (mkRat (394849) 500000)), ((mkRat (189647) 200000), 1), ((mkRat (125777) 200000), (mkRat (714417) 1000000)), ((mkRat (378001) 500000), (mkRat (843559) 1000000))]

def ppmp_node_rpmpmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmpmmEndSignData1 : List SignStep := (ppmp_node_rpmpmmEnd.signs.drop 0).take 8
def ppmp_node_rpmpmmEndFacts1 : List SFact := ppmp_node_rpmpmmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmEndFacts0
theorem ppmp_node_rpmpmmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts0 ppmp_node_rpmpmmEndSignData1 = some ppmp_node_rpmpmmEndFacts1 := by
  decide +kernel

def ppmp_node_rpmpmmEndSignData2 : List SignStep := (ppmp_node_rpmpmmEnd.signs.drop 8).take 8
def ppmp_node_rpmpmmEndFacts2 : List SFact := ppmp_node_rpmpmmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmEndFacts1
theorem ppmp_node_rpmpmmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts1 ppmp_node_rpmpmmEndSignData2 = some ppmp_node_rpmpmmEndFacts2 := by
  decide +kernel

def ppmp_node_rpmpmmEndSignData3 : List SignStep := (ppmp_node_rpmpmmEnd.signs.drop 16).take 8
def ppmp_node_rpmpmmEndFacts3 : List SFact := ppmp_node_rpmpmmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmEndFacts2
theorem ppmp_node_rpmpmmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts2 ppmp_node_rpmpmmEndSignData3 = some ppmp_node_rpmpmmEndFacts3 := by
  decide +kernel

def ppmp_node_rpmpmmEndSignData4 : List SignStep := (ppmp_node_rpmpmmEnd.signs.drop 24).take 1
def ppmp_node_rpmpmmEndFacts4 : List SFact := ppmp_node_rpmpmmEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpmpmmEndFacts3
theorem ppmp_node_rpmpmmEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts3 ppmp_node_rpmpmmEndSignData4 = some ppmp_node_rpmpmmEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpmpmmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts0 ppmp_node_rpmpmmEnd.signs = some ppmp_node_rpmpmmEndFacts4 := by
  let chunks := ppmp_node_rpmpmmEndSignData1 ++ (ppmp_node_rpmpmmEndSignData2 ++ (ppmp_node_rpmpmmEndSignData3 ++ (ppmp_node_rpmpmmEndSignData4)))
  have hSteps : chunks = ppmp_node_rpmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmpmmEndInput ppmp_node_rpmpmmEndFacts0 steps = some ppmp_node_rpmpmmEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpmpmmEndSigns1_checked (replaySigns_compose ppmp_node_rpmpmmEndSigns2_checked (replaySigns_compose ppmp_node_rpmpmmEndSigns3_checked (ppmp_node_rpmpmmEndSigns4_checked))))

theorem ppmp_node_rpmpmmEnd_checked : ppmp_node_rpmpmmEnd.check .ppmp ppmp_node_rpmpmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply GeometricLeaf.check_of_parts ppmp_node_rpmpmmEndSigns_checked
  decide +kernel

def ppmp_node_rpmpmm : Branch :=
  .refine ppmp_node_rpmpmmStage0 (.refine ppmp_node_rpmpmmStage1 (.geometry ppmp_node_rpmpmmEnd))

theorem ppmp_node_rpmpmm_checked : ppmp_node_rpmpmm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpmpmmStage0.check .ppmp ppmp_node_rpmpmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) && (ppmp_node_rpmpmmStage1.check .ppmp ppmp_node_rpmpmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) && (ppmp_node_rpmpmmEnd.check .ppmp ppmp_node_rpmpmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rpmpmmStage0_checked, ppmp_node_rpmpmmStage1_checked, ppmp_node_rpmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
