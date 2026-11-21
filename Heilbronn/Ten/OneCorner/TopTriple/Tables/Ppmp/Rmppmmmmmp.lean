module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-23431057621) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-34741759443) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-38022770001) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-138798988761) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-27838422251) 500000000000)),
    .box (1, 6, 8) true ((mkRat (914430443) 250000000000)),
    .box (2, 4, 9) false ((mkRat (16522362761) 200000000000)),
    .box (2, 7, 9) true ((mkRat (550665057) 12500000000)),
    .box (3, 6, 8) false ((mkRat (39246018881) 1000000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (105409) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (33811939521) 250000000000))),
    (.floor (0, 1, 8) false, ((mkRat (658911659) 3125000000))),
    (.floor (0, 1, 9) false, ((mkRat (24731164989) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (949828713553) 1000000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (279511) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (138798988761) 500000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (133255108239) 1000000000000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (168006289) 1000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (901523) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (901523) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (47605048881) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (209287) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (25390070979) 50000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (209287) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (19770835771) 20000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (801548293) 1562500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (11805620167) 12500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (19387068259) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (45337621) 62500000))),
    (.cap (0, 7, 8) true .box, ((mkRat (10642784143) 12500000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (31296442529) 50000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (51667265519) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660680031341) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (354581) 500000))),
    (.cap (4, 7, 8) true .box, ((mkRat (249232502833) 500000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [39, 28, 14], ⟨areaIndex (0, 2, 9), false, ((mkRat (162787) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [49, 23, 26], ⟨areaIndex (4, 6, 8), false, ((mkRat (261581) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [49, 28, 33], ⟨areaIndex (2, 4, 9), false, ((mkRat (261581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [6, 7, 36, 44, 42], ⟨areaIndex (0, 2, 4), true, ((mkRat (34481) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 8, 9, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (706837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [23, 6, 26, 54, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (163361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [28, 56, 27, 6, 51], ⟨areaIndex (2, 6, 8), true, ((mkRat (30613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [23, 16, 57, 15, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (5701) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 4, 6, 8, 9⟩), [24, 27, 23, 28, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (139901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 7, 29, 5, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (18349) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 55, 31, 5, 41], ⟨areaIndex (2, 3, 8), true, ((mkRat (72501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [30, 60, 31, 7, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (136893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [24, 1, 19, 54, 44], ⟨areaIndex (1, 2, 4), true, ((mkRat (19963) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [62, 10, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (130329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [28, 3, 16, 14, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (100521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [61, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (21861) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [61, 14, 28, 55, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (11829) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [66, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (48263) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 55, 59, 7, 52, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (139597) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [58, 14, 59, 4, 16, 12, 51], ⟨areaIndex (1, 6, 8), true, ((mkRat (157913) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [60, 70, 31, 2, 13, 18, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (106199) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 23, 18, 54, 69, 63, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (85377) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [17, 28, 64, 16, 20, 61, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (16859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [36, 54, 40], ⟨areaIndex (2, 3, 4), false, ((mkRat (313633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [36, 6, 42], ⟨areaIndex (2, 3, 8), false, ((mkRat (44087) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 8)), [24, 54, 39], ⟨areaIndex (0, 4, 8), true, ((mkRat (102137) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 56, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (349361) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [21, 58, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (15001) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [67, 73, 65], ⟨areaIndex (1, 3, 8), true, ((mkRat (363743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [34, 18, 69, 72, 7, 17], ⟨areaIndex (3, 4, 6), true, ((mkRat (61999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [35, 71, 11, 72, 5, 78, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (22871) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 0, 3, true⟩, [39, 28, 14, 77, 5, 42], ⟨areaIndex (0, 3, 9), false, ((mkRat (362139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [39, 28, 14, 77, 1, 63, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (10041) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 4, false⟩, [39, 28, 14, 77, 54, 49], ⟨areaIndex (2, 4, 9), false, ((mkRat (49031) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [39, 28, 14, 77, 60, 22, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (3959) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [39, 28, 14, 77, 76, 24], ⟨areaIndex (4, 8, 9), true, ((mkRat (122483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 56, 1, 63, 83], ⟨areaIndex (1, 4, 6), true, ((mkRat (52193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 8, true⟩, [51, 27, 12, 56, 3, 16, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (100521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [51, 27, 12, 56, 55, 61, 67], ⟨areaIndex (3, 6, 8), true, ((mkRat (11829) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 8, true⟩, [51, 27, 12, 56, 76, 24, 86], ⟨areaIndex (4, 6, 8), true, ((mkRat (122483) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 81, 18, 58, 83, 25, 64], ⟨areaIndex (4, 6, 9), true, ((mkRat (66197) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 1, 2, false⟩, [49, 90, 59, 23, 63, 16], ⟨areaIndex (1, 2, 6), true, ((mkRat (122517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 0, 4, false⟩, [49, 86, 28, 25, 37, 44], ⟨areaIndex (0, 4, 9), false, ((mkRat (683401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 9, 4), 6, 2, 8, false⟩, [84, 91, 27, 23, 24, 28], ⟨areaIndex (2, 6, 8), true, ((mkRat (74637) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 8, 7, 3, 2), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 4, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (315193078777) 500000000000))⟩, ⟨.seed (.cost (2, 3, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 8) true .box), ((mkRat (581009675491) 1000000000000))⟩⟩) ⟨areaIndex (2, 4, 8), areaIndex (2, 3, 4), areaIndex (3, 4, 8), (mkRat (677054921223) 500000000000)⟩, [24, 74], ⟨areaIndex (3, 4, 8), true, ((mkRat (372517) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [81, 92, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (20617) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [81, 23, 80], ⟨areaIndex (2, 3, 4), true, ((mkRat (331353) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [49, 23, 94], ⟨areaIndex (4, 6, 8), false, ((mkRat (58361) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 91], ⟨areaIndex (2, 4, 9), true, ((mkRat (159197) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 86, 68], ⟨areaIndex (4, 7, 8), true, ((mkRat (312009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [55, 1, 76, 0, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (15047) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 60, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (741889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 60, 76, 42], ⟨areaIndex (0, 4, 7), true, ((mkRat (761451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [22, 6, 66, 5, 38], ⟨areaIndex (2, 3, 8), true, ((mkRat (15913) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 6, 8⟩), [23, 6, 94, 54, 49], ⟨areaIndex (0, 2, 6), true, ((mkRat (10357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [23, 16, 94, 63, 49], ⟨areaIndex (1, 2, 6), true, ((mkRat (31157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 102, 31, 5, 75], ⟨areaIndex (0, 3, 7), true, ((mkRat (44029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [95, 107, 31, 7, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (81497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 79, 31, 96, 75], ⟨areaIndex (1, 3, 7), true, ((mkRat (29263) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [95, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (169531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [100, 1, 19, 103, 44], ⟨areaIndex (1, 4, 7), true, ((mkRat (68811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [108, 76, 100, 7, 43], ⟨areaIndex (3, 4, 8), true, ((mkRat (18721) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [28, 101, 16, 14, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (51921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [104, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (18527) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [104, 14, 28, 102, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (20019) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [114, 19, 100, 16, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (164817) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 102, 94, 7, 98, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (85929) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [109, 76, 31, 1, 116, 7, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (393583) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [108, 14, 32, 102, 85, 76, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (146331) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [107, 88, 31, 72, 13, 18, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (122641) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 97, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (89253) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [0, 23, 18, 54, 117, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (5877) 31250))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [18, 24, 89, 63, 118, 23, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (104717) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [110, 94, 87, 121, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (65613) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 9), [110, 28, 119, 16, 83, 121, 49], ⟨areaIndex (1, 3, 9), true, ((mkRat (190709) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [111, 28, 32, 16, 83, 114, 49], ⟨areaIndex (1, 7, 9), true, ((mkRat (135291) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 2 3 4), [97, 13, 54, 31, 36, 50, 40], ⟨areaIndex (2, 7, 8), true, ((mkRat (47127) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 117, 122], ⟨areaIndex (0, 1, 3), true, ((mkRat (226461) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [27, 105, 12], ⟨areaIndex (0, 2, 9), true, ((mkRat (19657) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (371881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [119, 7, 93], ⟨areaIndex (0, 3, 9), true, ((mkRat (206379) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [81, 106, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (331983) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [115, 125, 113], ⟨areaIndex (1, 3, 8), true, ((mkRat (197323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [35, 120, 11, 122, 5, 132, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (117653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [39, 28, 14, 129, 107, 22, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (102233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 129, 102, 121], ⟨areaIndex (3, 8, 9), true, ((mkRat (12781) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [39, 28, 14, 129, 13, 127], ⟨areaIndex (7, 8, 9), true, ((mkRat (98039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 83], ⟨areaIndex (1, 4, 6), true, ((mkRat (26221) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [51, 27, 12, 105, 102, 121, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (12781) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 136, 14, 131, 1, 110, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (12567) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 134, 18, 106, 140, 99, 119], ⟨areaIndex (4, 6, 9), true, ((mkRat (142023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 137, 86, 32, 7, 107, 102], ⟨areaIndex (0, 3, 9), true, ((mkRat (433849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [50, 137, 86, 32, 110, 109, 133], ⟨areaIndex (1, 3, 9), true, ((mkRat (49303) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [134, 106, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (335281) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [136, 143, 113], ⟨areaIndex (1, 3, 8), true, ((mkRat (201651) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [126, 113, 137], ⟨areaIndex (1, 7, 8), true, ((mkRat (84293) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [134, 23, 124], ⟨areaIndex (2, 3, 4), true, ((mkRat (341879) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 141], ⟨areaIndex (2, 4, 9), true, ((mkRat (328023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [102, 1, 76, 128, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (12849) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 107, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (94281) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [148, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (393359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 150, 31, 5, 75], ⟨areaIndex (0, 3, 7), true, ((mkRat (44681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [119, 152, 135, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (85089) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 145, 31, 144, 75], ⟨areaIndex (1, 3, 7), true, ((mkRat (155801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [112, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (6791) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [153, 130, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (156413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [28, 149, 16, 14, 39], ⟨areaIndex (1, 8, 9), true, ((mkRat (21129) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [121, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (199507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [121, 14, 28, 150, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (103621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [158, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (99261) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 150, 94, 7, 98, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (173479) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 8), [154, 76, 31, 1, 146, 7, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (404967) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [154, 130, 135, 1, 126, 7, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (40429) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [152, 123, 31, 122, 13, 18, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (126489) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 147, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (93021) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [128, 23, 18, 54, 161, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (38623) 200000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [18, 24, 139, 63, 162, 23, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (43) 200))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [155, 94, 138, 165, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (66167) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 161, 166], ⟨areaIndex (0, 1, 3), true, ((mkRat (229797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (381963) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [159, 163, 157], ⟨areaIndex (1, 3, 8), true, ((mkRat (411411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [35, 164, 11, 166, 5, 144, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (117993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 151, 150, 165], ⟨areaIndex (3, 8, 9), true, ((mkRat (52229) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 140], ⟨areaIndex (1, 4, 6), true, ((mkRat (26231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 3, 8, false⟩, [51, 27, 12, 105, 150, 165, 173], ⟨areaIndex (3, 6, 8), true, ((mkRat (52229) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 173, 14, 142, 1, 155, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1257) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 172, 18, 106, 176, 148, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (145477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 148, 22, 153, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (103121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 160, 86, 32, 7, 152, 150], ⟨areaIndex (0, 3, 9), true, ((mkRat (439653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [50, 160, 86, 32, 155, 154, 171], ⟨areaIndex (1, 3, 9), true, ((mkRat (206273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [172, 106, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (335621) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [173, 180, 157], ⟨areaIndex (1, 3, 8), true, ((mkRat (52047) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [172, 23, 168], ⟨areaIndex (2, 3, 4), true, ((mkRat (343327) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 177], ⟨areaIndex (2, 4, 9), true, ((mkRat (331477) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [156, 173, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (191677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 152, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (755347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [184, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (396739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 186, 31, 5, 75], ⟨areaIndex (0, 3, 7), true, ((mkRat (35791) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [156, 188, 178, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (4347) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [185, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (4273) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [189, 170, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (79821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [165, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (41009) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [192, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (24969) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 186, 94, 7, 98, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (173623) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [188, 167, 31, 166, 13, 18, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (32023) 250000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 183, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (187079) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [169, 23, 18, 54, 194, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (194141) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 1 3 6 8), [18, 24, 175, 63, 182, 23, 74], ⟨areaIndex (1, 6, 8), true, ((mkRat (217817) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [190, 94, 174, 196, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (132681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 194, 197], ⟨areaIndex (0, 1, 3), true, ((mkRat (115191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [191, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (48149) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [35, 195, 11, 197, 5, 181, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (29507) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 187, 186, 196], ⟨areaIndex (3, 8, 9), true, ((mkRat (20939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 176], ⟨areaIndex (1, 4, 6), true, ((mkRat (104931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 203, 14, 179, 1, 190, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1573) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 202, 18, 106, 205, 184, 191], ⟨areaIndex (4, 6, 9), true, ((mkRat (73353) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 184, 22, 189, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (51803) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 193, 86, 32, 7, 188, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (440951) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [202, 106, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (41957) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [202, 23, 199], ⟨areaIndex (2, 3, 4), true, ((mkRat (343709) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 206], ⟨areaIndex (2, 4, 9), true, ((mkRat (166353) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [191, 203, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (19341) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 188, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (188861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [211, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (198971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 213, 31, 5, 75], ⟨areaIndex (0, 3, 7), true, ((mkRat (5593) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [191, 215, 207, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (175319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [212, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (42841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [216, 201, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (160793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [196, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (205807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [219, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (2499) 25000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 213, 94, 7, 98, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (43409) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [215, 198, 31, 197, 13, 18, 42], ⟨areaIndex (1, 6, 7), true, ((mkRat (32183) 250000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 210, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (23419) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [200, 23, 18, 54, 221, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (97159) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [217, 94, 204, 223, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (66399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 221, 224], ⟨areaIndex (0, 1, 3), true, ((mkRat (230477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [218, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (386343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [35, 222, 11, 224, 5, 209, 22], ⟨areaIndex (2, 3, 6), true, ((mkRat (7377) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 214, 213, 223], ⟨areaIndex (3, 8, 9), true, ((mkRat (3273) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 205], ⟨areaIndex (1, 4, 6), true, ((mkRat (104967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 229, 14, 208, 1, 217, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (25179) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 228, 18, 106, 231, 211, 218], ⟨areaIndex (4, 6, 9), true, ((mkRat (73573) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 211, 22, 216, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (20759) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 220, 86, 32, 7, 215, 213], ⟨areaIndex (0, 3, 9), true, ((mkRat (55139) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [228, 106, 18], ⟨areaIndex (1, 2, 3), true, ((mkRat (16783) 50000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [228, 23, 225], ⟨areaIndex (2, 3, 4), true, ((mkRat (34383) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 232], ⟨areaIndex (2, 4, 9), true, ((mkRat (166573) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [218, 229, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (97003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 215, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (755453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [237, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (398373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 239, 31, 5, 75], ⟨areaIndex (0, 3, 7), true, ((mkRat (89489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [218, 241, 233, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (43963) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [238, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (171517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [242, 227, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (161213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [223, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (25751) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [245, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (99983) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [23, 239, 94, 7, 98, 36, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (173637) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 236, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (187439) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [226, 23, 18, 54, 247, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (97173) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [243, 94, 230, 248, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (26569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 247, 249], ⟨areaIndex (0, 1, 3), true, ((mkRat (460983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [244, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (386763) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [228, 23, 250], ⟨areaIndex (2, 3, 4), true, ((mkRat (343877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 240, 239, 248], ⟨areaIndex (3, 8, 9), true, ((mkRat (104747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 231], ⟨areaIndex (1, 4, 6), true, ((mkRat (104981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 254, 14, 234, 1, 243, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (100731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 228, 18, 106, 256, 237, 244], ⟨areaIndex (4, 6, 9), true, ((mkRat (29461) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 237, 22, 242, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (20773) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 246, 86, 32, 7, 241, 239], ⟨areaIndex (0, 3, 9), true, ((mkRat (441151) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 257], ⟨areaIndex (2, 4, 9), true, ((mkRat (66661) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [244, 254, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (388443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 13, 241, 76, 43], ⟨areaIndex (0, 3, 8), true, ((mkRat (377727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [260, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (6227) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [244, 241, 258, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (176047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [261, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (42893) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [264, 252, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (161367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [248, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (25759) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [267, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (9999) 100000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 253, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (187473) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [251, 23, 18, 54, 247, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (3887) 20000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [265, 94, 255, 269, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (66431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 247, 270], ⟨areaIndex (0, 1, 3), true, ((mkRat (460987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [266, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (386917) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [228, 23, 271], ⟨areaIndex (2, 3, 4), true, ((mkRat (171947) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 263, 262, 269], ⟨areaIndex (3, 8, 9), true, ((mkRat (104751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 256], ⟨areaIndex (1, 4, 6), true, ((mkRat (52493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 275, 14, 259, 1, 265, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (1574) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 228, 18, 106, 277, 260, 266], ⟨areaIndex (4, 6, 9), true, ((mkRat (147363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 260, 22, 264, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (10389) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [50, 268, 86, 32, 7, 241, 262], ⟨areaIndex (0, 3, 9), true, ((mkRat (220581) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 278], ⟨areaIndex (2, 4, 9), true, ((mkRat (333363) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [266, 275, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (388601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [281, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (79717) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [266, 241, 279, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (88059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [282, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (171593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [284, 273, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (10089) 62500))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 274, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (37497) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [272, 23, 18, 54, 247, 63, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (194351) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [285, 94, 276, 287, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (132869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [18, 247, 288], ⟨areaIndex (0, 1, 3), true, ((mkRat (115247) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [286, 7, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (193487) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [228, 23, 289], ⟨areaIndex (2, 3, 4), true, ((mkRat (343901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 283, 262, 287], ⟨areaIndex (3, 8, 9), true, ((mkRat (6547) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 277], ⟨areaIndex (1, 4, 6), true, ((mkRat (104987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [42, 293, 14, 280, 1, 285, 19], ⟨areaIndex (1, 4, 9), true, ((mkRat (100739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [46, 228, 18, 106, 295, 281, 286], ⟨areaIndex (4, 6, 9), true, ((mkRat (29477) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [49, 86, 28, 281, 22, 284, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (1039) 10000))⟩⟩,
    ⟨.relation (.fan (2, 4, 9) 6), [23, 27, 296], ⟨areaIndex (2, 4, 9), true, ((mkRat (66677) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [286, 293, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (388659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 4, 8, 9⟩), [298, 6, 28, 54, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (199303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [286, 241, 297, 7, 82], ⟨areaIndex (3, 4, 7), true, ((mkRat (35229) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [299, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (429) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [301, 291, 32, 7, 43], ⟨areaIndex (3, 4, 9), true, ((mkRat (32289) 200000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 292, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (18749) 100000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [302, 94, 294, 304, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (132871) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [228, 23, 305], ⟨areaIndex (2, 3, 4), true, ((mkRat (343903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [39, 28, 14, 300, 262, 304], ⟨areaIndex (3, 8, 9), true, ((mkRat (104753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [51, 27, 12, 105, 1, 63, 295], ⟨areaIndex (1, 4, 6), true, ((mkRat (26247) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [303, 307, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (388681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [309, 1, 19, 7, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (171603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [304, 13, 31, 6, 42], ⟨areaIndex (2, 7, 8), true, ((mkRat (206109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [311, 14, 28, 13, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (49997) 500000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 7 8), [13, 306, 76, 22, 50, 36, 43], ⟨areaIndex (2, 3, 8), true, ((mkRat (187491) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 1 3 4 6), [310, 94, 308, 313, 18, 24, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (16609) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [306, 36, 40], ⟨areaIndex (0, 2, 4), false, ((mkRat (835059) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [228, 23, 314], ⟨areaIndex (2, 3, 4), true, ((mkRat (10747) 31250))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [32, 86, 312], ⟨areaIndex (4, 7, 8), true, ((mkRat (315477) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 8) true, [((mkRat (-347) 500), []), (1, [1, 11])]⟩,
    ⟨.endpoint 315 (0, 2, 4) true, [((mkRat (835059) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 290 (0, 1, 3) false, [((mkRat (-115247) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 13 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 316 (2, 3, 4) true, [((mkRat (20503) 31250), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 235 (1, 2, 3) true, [((mkRat (-16783) 50000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 24 (2, 4, 8) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 317 (4, 7, 8) true, [((mkRat (-315477) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (347) 500))⟩,
    ⟨1, 1, false, ((mkRat (835059) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (115247) 250000))⟩,
    ⟨3, 8, true, ((mkRat (842577) 1000000))⟩,
    ⟨3, 11, true, ((mkRat (842577) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (357857) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (102363) 125000))⟩,
    ⟨6, 0, true, ((mkRat (581047) 1000000))⟩,
    ⟨7, 3, false, ((mkRat (14789) 125000))⟩,
    ⟨7, 10, true, ((mkRat (15943) 20000))⟩,
    ⟨7, 11, true, ((mkRat (487169) 500000))⟩,
    ⟨8, 2, false, ((mkRat (148119) 1000000))⟩,
    ⟨8, 8, true, ((mkRat (991297) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (569549) 1000000))⟩],
    [((mkRat (581047) 1000000), (mkRat (901523) 1000000)), ((mkRat (347) 500), (mkRat (102363) 125000)), ((mkRat (111083) 1000000), (mkRat (148119) 1000000)), ((mkRat (2063) 20000), (mkRat (14789) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (991297) 1000000), 1), ((mkRat (569549) 1000000), (mkRat (121317) 200000)), ((mkRat (15943) 20000), (mkRat (101539) 125000)), ((mkRat (487169) 500000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]⟩⟩

def ppmp_node_rmppmmmmmpEnd : CoordinateLeaf := ⟨ppmp_node_rmppmmmmmpStage0, 9⟩

def ppmp_node_rmppmmmmmpStage0Input : Box := [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]

def ppmp_node_rmppmmmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))))

def ppmp_node_rmppmmmmmpStage0SignData1 : List SignStep := (ppmp_node_rmppmmmmmpStage0.signs.drop 0).take 8
def ppmp_node_rmppmmmmmpStage0Facts1 : List SFact := ppmp_node_rmppmmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmpStage0Facts0
theorem ppmp_node_rmppmmmmmpStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts0 ppmp_node_rmppmmmmmpStage0SignData1 = some ppmp_node_rmppmmmmmpStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppmmmmmpStage0SignData2 : List SignStep := (ppmp_node_rmppmmmmmpStage0.signs.drop 8).take 8
def ppmp_node_rmppmmmmmpStage0Facts2 : List SFact := ppmp_node_rmppmmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmpStage0Facts1
theorem ppmp_node_rmppmmmmmpStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts1 ppmp_node_rmppmmmmmpStage0SignData2 = some ppmp_node_rmppmmmmmpStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppmmmmmpStage0SignData3 : List SignStep := (ppmp_node_rmppmmmmmpStage0.signs.drop 16).take 4
def ppmp_node_rmppmmmmmpStage0Facts3 : List SFact := ppmp_node_rmppmmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmmmpStage0Facts2
theorem ppmp_node_rmppmmmmmpStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts2 ppmp_node_rmppmmmmmpStage0SignData3 = some ppmp_node_rmppmmmmmpStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts0 ppmp_node_rmppmmmmmpStage0.signs = some ppmp_node_rmppmmmmmpStage0Facts3 := by
  let chunks := ppmp_node_rmppmmmmmpStage0SignData1 ++ (ppmp_node_rmppmmmmmpStage0SignData2 ++ (ppmp_node_rmppmmmmmpStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppmmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts0 steps = some ppmp_node_rmppmmmmmpStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmmmpStage0Signs1_checked (replaySigns_compose ppmp_node_rmppmmmmmpStage0Signs2_checked (ppmp_node_rmppmmmmmpStage0Signs3_checked)))

theorem ppmp_node_rmppmmmmmpStage0Seeds0_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds1_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds2_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds3_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds4_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds5_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds6_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Seeds_checked : ppmp_node_rmppmmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmpStage0Seeds0_checked, ppmp_node_rmppmmmmmpStage0Seeds1_checked, ppmp_node_rmppmmmmmpStage0Seeds2_checked, ppmp_node_rmppmmmmmpStage0Seeds3_checked, ppmp_node_rmppmmmmmpStage0Seeds4_checked, ppmp_node_rmppmmmmmpStage0Seeds5_checked, ppmp_node_rmppmmmmmpStage0Seeds6_checked]

def ppmp_node_rmppmmmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (105409) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (33811939521) 250000000000))⟩,
    ⟨18, true, ((mkRat (658911659) 3125000000))⟩,
    ⟨19, true, ((mkRat (24731164989) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (949828713553) 1000000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279511) 1000000))⟩,
    ⟨49, true, ((mkRat (138798988761) 500000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (133255108239) 1000000000000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (168006289) 1000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (347) 500))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (901523) 1000000))⟩,
    ⟨17, false, ((mkRat (901523) 1000000))⟩,
    ⟨23, false, ((mkRat (47605048881) 250000000000))⟩,
    ⟨24, false, ((mkRat (209287) 250000))⟩,
    ⟨27, false, ((mkRat (25390070979) 50000000000))⟩,
    ⟨28, false, ((mkRat (209287) 250000))⟩,
    ⟨34, false, ((mkRat (19770835771) 20000000000))⟩,
    ⟨37, false, ((mkRat (801548293) 1562500000))⟩,
    ⟨38, false, ((mkRat (11805620167) 12500000000))⟩,
    ⟨47, false, ((mkRat (19387068259) 20000000000))⟩,
    ⟨48, false, ((mkRat (45337621) 62500000))⟩,
    ⟨78, false, ((mkRat (10642784143) 12500000000))⟩,
    ⟨123, false, ((mkRat (31296442529) 50000000000))⟩,
    ⟨128, false, ((mkRat (51667265519) 62500000000))⟩,
    ⟨234, false, ((mkRat (660680031341) 1000000000000))⟩,
    ⟨248, false, ((mkRat (354581) 500000))⟩,
    ⟨478, false, ((mkRat (249232502833) 500000000000))⟩,
    ⟨29, false, ((mkRat (162787) 250000))⟩,
    ⟨468, false, ((mkRat (261581) 500000))⟩,
    ⟨249, false, ((mkRat (261581) 500000))⟩,
    ⟨24, true, ((mkRat (34481) 62500))⟩,
    ⟨38, true, ((mkRat (706837) 1000000))⟩,
    ⟨26, true, ((mkRat (163361) 1000000))⟩,
    ⟨268, true, ((mkRat (30613) 250000))⟩,
    ⟨126, true, ((mkRat (5701) 50000))⟩,
    ⟨268, true, ((mkRat (139901) 1000000))⟩,
    ⟨37, true, ((mkRat (18349) 125000))⟩,
    ⟨238, true, ((mkRat (72501) 500000))⟩,
    ⟨347, true, ((mkRat (136893) 1000000))⟩,
    ⟨124, true, ((mkRat (19963) 125000))⟩,
    ⟨349, true, ((mkRat (130329) 1000000))⟩,
    ⟨189, true, ((mkRat (100521) 1000000))⟩,
    ⟨278, true, ((mkRat (21861) 125000))⟩,
    ⟨389, true, ((mkRat (11829) 125000))⟩,
    ⟨789, true, ((mkRat (48263) 500000))⟩,
    ⟨36, true, ((mkRat (139597) 1000000))⟩,
    ⟨168, true, ((mkRat (157913) 1000000))⟩,
    ⟨167, true, ((mkRat (106199) 1000000))⟩,
    ⟨16, true, ((mkRat (85377) 500000))⟩,
    ⟨139, true, ((mkRat (16859) 100000))⟩,
    ⟨234, false, ((mkRat (313633) 500000))⟩,
    ⟨238, false, ((mkRat (44087) 100000))⟩,
    ⟨48, true, ((mkRat (102137) 250000))⟩,
    ⟨29, true, ((mkRat (349361) 1000000))⟩,
    ⟨123, true, ((mkRat (15001) 50000))⟩,
    ⟨138, true, ((mkRat (363743) 1000000))⟩,
    ⟨346, true, ((mkRat (61999) 500000))⟩,
    ⟨236, true, ((mkRat (22871) 200000))⟩,
    ⟨39, false, ((mkRat (362139) 500000))⟩,
    ⟨149, true, ((mkRat (10041) 100000))⟩,
    ⟨249, false, ((mkRat (49031) 100000))⟩,
    ⟨379, true, ((mkRat (3959) 40000))⟩,
    ⟨489, true, ((mkRat (122483) 1000000))⟩,
    ⟨146, true, ((mkRat (52193) 500000))⟩,
    ⟨168, true, ((mkRat (100521) 500000))⟩,
    ⟨368, true, ((mkRat (11829) 62500))⟩,
    ⟨468, true, ((mkRat (122483) 500000))⟩,
    ⟨469, true, ((mkRat (66197) 500000))⟩,
    ⟨126, true, ((mkRat (122517) 1000000))⟩,
    ⟨49, false, ((mkRat (683401) 1000000))⟩,
    ⟨268, true, ((mkRat (74637) 500000))⟩,
    ⟨348, true, ((mkRat (372517) 1000000))⟩,
    ⟨123, true, ((mkRat (20617) 62500))⟩,
    ⟨234, true, ((mkRat (331353) 1000000))⟩,
    ⟨468, false, ((mkRat (58361) 125000))⟩,
    ⟨249, true, ((mkRat (159197) 500000))⟩,
    ⟨478, true, ((mkRat (312009) 1000000))⟩,
    ⟨18, true, ((mkRat (15047) 62500))⟩,
    ⟨38, true, ((mkRat (741889) 1000000))⟩,
    ⟨47, true, ((mkRat (761451) 1000000))⟩,
    ⟨238, true, ((mkRat (15913) 100000))⟩,
    ⟨26, true, ((mkRat (10357) 50000))⟩,
    ⟨126, true, ((mkRat (31157) 250000))⟩,
    ⟨37, true, ((mkRat (44029) 250000))⟩,
    ⟨347, true, ((mkRat (81497) 500000))⟩,
    ⟨137, true, ((mkRat (29263) 200000))⟩,
    ⟨134, true, ((mkRat (169531) 1000000))⟩,
    ⟨147, true, ((mkRat (68811) 500000))⟩,
    ⟨348, true, ((mkRat (18721) 50000))⟩,
    ⟨189, true, ((mkRat (51921) 500000))⟩,
    ⟨278, true, ((mkRat (18527) 100000))⟩,
    ⟨389, true, ((mkRat (20019) 200000))⟩,
    ⟨178, true, ((mkRat (164817) 500000))⟩,
    ⟨36, true, ((mkRat (85929) 500000))⟩,
    ⟨138, true, ((mkRat (393583) 1000000))⟩,
    ⟨349, true, ((mkRat (146331) 1000000))⟩,
    ⟨167, true, ((mkRat (122641) 1000000))⟩,
    ⟨238, true, ((mkRat (89253) 500000))⟩,
    ⟨16, true, ((mkRat (5877) 31250))⟩,
    ⟨168, true, ((mkRat (104717) 500000))⟩,
    ⟨346, true, ((mkRat (65613) 500000))⟩,
    ⟨139, true, ((mkRat (190709) 1000000))⟩,
    ⟨179, true, ((mkRat (135291) 1000000))⟩,
    ⟨278, true, ((mkRat (47127) 250000))⟩,
    ⟨13, true, ((mkRat (226461) 500000))⟩,
    ⟨29, true, ((mkRat (19657) 50000))⟩,
    ⟨49, true, ((mkRat (371881) 1000000))⟩,
    ⟨39, true, ((mkRat (206379) 500000))⟩,
    ⟨123, true, ((mkRat (331983) 1000000))⟩,
    ⟨138, true, ((mkRat (197323) 500000))⟩,
    ⟨236, true, ((mkRat (117653) 1000000))⟩,
    ⟨379, true, ((mkRat (102233) 1000000))⟩,
    ⟨389, true, ((mkRat (12781) 125000))⟩,
    ⟨789, true, ((mkRat (98039) 1000000))⟩,
    ⟨146, true, ((mkRat (26221) 250000))⟩,
    ⟨368, true, ((mkRat (12781) 62500))⟩,
    ⟨149, true, ((mkRat (12567) 125000))⟩,
    ⟨469, true, ((mkRat (142023) 1000000))⟩,
    ⟨39, true, ((mkRat (433849) 1000000))⟩,
    ⟨139, true, ((mkRat (49303) 250000))⟩,
    ⟨123, true, ((mkRat (335281) 1000000))⟩,
    ⟨138, true, ((mkRat (201651) 500000))⟩,
    ⟨178, true, ((mkRat (84293) 250000))⟩,
    ⟨234, true, ((mkRat (341879) 1000000))⟩,
    ⟨249, true, ((mkRat (328023) 1000000))⟩,
    ⟨18, true, ((mkRat (12849) 50000))⟩,
    ⟨38, true, ((mkRat (94281) 125000))⟩,
    ⟨29, true, ((mkRat (393359) 1000000))⟩,
    ⟨37, true, ((mkRat (44681) 250000))⟩,
    ⟨347, true, ((mkRat (85089) 500000))⟩,
    ⟨137, true, ((mkRat (155801) 1000000))⟩,
    ⟨134, true, ((mkRat (6791) 40000))⟩,
    ⟨349, true, ((mkRat (156413) 1000000))⟩,
    ⟨189, true, ((mkRat (21129) 200000))⟩,
    ⟨278, true, ((mkRat (199507) 1000000))⟩,
    ⟨389, true, ((mkRat (103621) 1000000))⟩,
    ⟨789, true, ((mkRat (99261) 1000000))⟩,
    ⟨36, true, ((mkRat (173479) 1000000))⟩,
    ⟨138, true, ((mkRat (404967) 1000000))⟩,
    ⟨139, true, ((mkRat (40429) 200000))⟩,
    ⟨167, true, ((mkRat (126489) 1000000))⟩,
    ⟨238, true, ((mkRat (93021) 500000))⟩,
    ⟨16, true, ((mkRat (38623) 200000))⟩,
    ⟨168, true, ((mkRat (43) 200))⟩,
    ⟨346, true, ((mkRat (66167) 500000))⟩,
    ⟨13, true, ((mkRat (229797) 500000))⟩,
    ⟨49, true, ((mkRat (381963) 1000000))⟩,
    ⟨138, true, ((mkRat (411411) 1000000))⟩,
    ⟨236, true, ((mkRat (117993) 1000000))⟩,
    ⟨389, true, ((mkRat (52229) 500000))⟩,
    ⟨146, true, ((mkRat (26231) 250000))⟩,
    ⟨368, true, ((mkRat (52229) 250000))⟩,
    ⟨149, true, ((mkRat (1257) 12500))⟩,
    ⟨469, true, ((mkRat (145477) 1000000))⟩,
    ⟨379, true, ((mkRat (103121) 1000000))⟩,
    ⟨39, true, ((mkRat (439653) 1000000))⟩,
    ⟨139, true, ((mkRat (206273) 1000000))⟩,
    ⟨123, true, ((mkRat (335621) 1000000))⟩,
    ⟨138, true, ((mkRat (52047) 125000))⟩,
    ⟨234, true, ((mkRat (343327) 1000000))⟩,
    ⟨249, true, ((mkRat (331477) 1000000))⟩,
    ⟨348, true, ((mkRat (191677) 500000))⟩,
    ⟨38, true, ((mkRat (755347) 1000000))⟩,
    ⟨29, true, ((mkRat (396739) 1000000))⟩,
    ⟨37, true, ((mkRat (35791) 200000))⟩,
    ⟨347, true, ((mkRat (4347) 25000))⟩,
    ⟨134, true, ((mkRat (4273) 25000))⟩,
    ⟨349, true, ((mkRat (79821) 500000))⟩,
    ⟨278, true, ((mkRat (41009) 200000))⟩,
    ⟨789, true, ((mkRat (24969) 250000))⟩,
    ⟨36, true, ((mkRat (173623) 1000000))⟩,
    ⟨167, true, ((mkRat (32023) 250000))⟩,
    ⟨238, true, ((mkRat (187079) 1000000))⟩,
    ⟨16, true, ((mkRat (194141) 1000000))⟩,
    ⟨168, true, ((mkRat (217817) 1000000))⟩,
    ⟨346, true, ((mkRat (132681) 1000000))⟩,
    ⟨13, true, ((mkRat (115191) 250000))⟩,
    ⟨49, true, ((mkRat (48149) 125000))⟩,
    ⟨236, true, ((mkRat (29507) 250000))⟩,
    ⟨389, true, ((mkRat (20939) 200000))⟩,
    ⟨146, true, ((mkRat (104931) 1000000))⟩,
    ⟨149, true, ((mkRat (1573) 15625))⟩,
    ⟨469, true, ((mkRat (73353) 500000))⟩,
    ⟨379, true, ((mkRat (51803) 500000))⟩,
    ⟨39, true, ((mkRat (440951) 1000000))⟩,
    ⟨123, true, ((mkRat (41957) 125000))⟩,
    ⟨234, true, ((mkRat (343709) 1000000))⟩,
    ⟨249, true, ((mkRat (166353) 500000))⟩,
    ⟨348, true, ((mkRat (19341) 50000))⟩,
    ⟨38, true, ((mkRat (188861) 250000))⟩,
    ⟨29, true, ((mkRat (198971) 500000))⟩,
    ⟨37, true, ((mkRat (5593) 31250))⟩,
    ⟨347, true, ((mkRat (175319) 1000000))⟩,
    ⟨134, true, ((mkRat (42841) 250000))⟩,
    ⟨349, true, ((mkRat (160793) 1000000))⟩,
    ⟨278, true, ((mkRat (205807) 1000000))⟩,
    ⟨789, true, ((mkRat (2499) 25000))⟩,
    ⟨36, true, ((mkRat (43409) 250000))⟩,
    ⟨167, true, ((mkRat (32183) 250000))⟩,
    ⟨238, true, ((mkRat (23419) 125000))⟩,
    ⟨16, true, ((mkRat (97159) 500000))⟩,
    ⟨346, true, ((mkRat (66399) 500000))⟩,
    ⟨13, true, ((mkRat (230477) 500000))⟩,
    ⟨49, true, ((mkRat (386343) 1000000))⟩,
    ⟨236, true, ((mkRat (7377) 62500))⟩,
    ⟨389, true, ((mkRat (3273) 31250))⟩,
    ⟨146, true, ((mkRat (104967) 1000000))⟩,
    ⟨149, true, ((mkRat (25179) 250000))⟩,
    ⟨469, true, ((mkRat (73573) 500000))⟩,
    ⟨379, true, ((mkRat (20759) 200000))⟩,
    ⟨39, true, ((mkRat (55139) 125000))⟩,
    ⟨123, true, ((mkRat (16783) 50000))⟩,
    ⟨234, true, ((mkRat (34383) 100000))⟩,
    ⟨249, true, ((mkRat (166573) 500000))⟩,
    ⟨348, true, ((mkRat (97003) 250000))⟩,
    ⟨38, true, ((mkRat (755453) 1000000))⟩,
    ⟨29, true, ((mkRat (398373) 1000000))⟩,
    ⟨37, true, ((mkRat (89489) 500000))⟩,
    ⟨347, true, ((mkRat (43963) 250000))⟩,
    ⟨134, true, ((mkRat (171517) 1000000))⟩,
    ⟨349, true, ((mkRat (161213) 1000000))⟩,
    ⟨278, true, ((mkRat (25751) 125000))⟩,
    ⟨789, true, ((mkRat (99983) 1000000))⟩,
    ⟨36, true, ((mkRat (173637) 1000000))⟩,
    ⟨238, true, ((mkRat (187439) 1000000))⟩,
    ⟨16, true, ((mkRat (97173) 500000))⟩,
    ⟨346, true, ((mkRat (26569) 200000))⟩,
    ⟨13, true, ((mkRat (460983) 1000000))⟩,
    ⟨49, true, ((mkRat (386763) 1000000))⟩,
    ⟨234, true, ((mkRat (343877) 1000000))⟩,
    ⟨389, true, ((mkRat (104747) 1000000))⟩,
    ⟨146, true, ((mkRat (104981) 1000000))⟩,
    ⟨149, true, ((mkRat (100731) 1000000))⟩,
    ⟨469, true, ((mkRat (29461) 200000))⟩,
    ⟨379, true, ((mkRat (20773) 200000))⟩,
    ⟨39, true, ((mkRat (441151) 1000000))⟩,
    ⟨249, true, ((mkRat (66661) 200000))⟩,
    ⟨348, true, ((mkRat (388443) 1000000))⟩,
    ⟨38, true, ((mkRat (377727) 500000))⟩,
    ⟨29, true, ((mkRat (6227) 15625))⟩,
    ⟨347, true, ((mkRat (176047) 1000000))⟩,
    ⟨134, true, ((mkRat (42893) 250000))⟩,
    ⟨349, true, ((mkRat (161367) 1000000))⟩,
    ⟨278, true, ((mkRat (25759) 125000))⟩,
    ⟨789, true, ((mkRat (9999) 100000))⟩,
    ⟨238, true, ((mkRat (187473) 1000000))⟩,
    ⟨16, true, ((mkRat (3887) 20000))⟩,
    ⟨346, true, ((mkRat (66431) 500000))⟩,
    ⟨13, true, ((mkRat (460987) 1000000))⟩,
    ⟨49, true, ((mkRat (386917) 1000000))⟩,
    ⟨234, true, ((mkRat (171947) 500000))⟩,
    ⟨389, true, ((mkRat (104751) 1000000))⟩,
    ⟨146, true, ((mkRat (52493) 500000))⟩,
    ⟨149, true, ((mkRat (1574) 15625))⟩,
    ⟨469, true, ((mkRat (147363) 1000000))⟩,
    ⟨379, true, ((mkRat (10389) 100000))⟩,
    ⟨39, true, ((mkRat (220581) 500000))⟩,
    ⟨249, true, ((mkRat (333363) 1000000))⟩,
    ⟨348, true, ((mkRat (388601) 1000000))⟩,
    ⟨29, true, ((mkRat (79717) 200000))⟩,
    ⟨347, true, ((mkRat (88059) 500000))⟩,
    ⟨134, true, ((mkRat (171593) 1000000))⟩,
    ⟨349, true, ((mkRat (10089) 62500))⟩,
    ⟨238, true, ((mkRat (37497) 200000))⟩,
    ⟨16, true, ((mkRat (194351) 1000000))⟩,
    ⟨346, true, ((mkRat (132869) 1000000))⟩,
    ⟨13, true, ((mkRat (115247) 250000))⟩,
    ⟨49, true, ((mkRat (193487) 500000))⟩,
    ⟨234, true, ((mkRat (343901) 1000000))⟩,
    ⟨389, true, ((mkRat (6547) 62500))⟩,
    ⟨146, true, ((mkRat (104987) 1000000))⟩,
    ⟨149, true, ((mkRat (100739) 1000000))⟩,
    ⟨469, true, ((mkRat (29477) 200000))⟩,
    ⟨379, true, ((mkRat (1039) 10000))⟩,
    ⟨249, true, ((mkRat (66677) 200000))⟩,
    ⟨348, true, ((mkRat (388659) 1000000))⟩,
    ⟨29, true, ((mkRat (199303) 500000))⟩,
    ⟨347, true, ((mkRat (35229) 200000))⟩,
    ⟨134, true, ((mkRat (429) 2500))⟩,
    ⟨349, true, ((mkRat (32289) 200000))⟩,
    ⟨238, true, ((mkRat (18749) 100000))⟩,
    ⟨346, true, ((mkRat (132871) 1000000))⟩,
    ⟨234, true, ((mkRat (343903) 1000000))⟩,
    ⟨389, true, ((mkRat (104753) 1000000))⟩,
    ⟨146, true, ((mkRat (26247) 250000))⟩,
    ⟨348, true, ((mkRat (388681) 1000000))⟩,
    ⟨134, true, ((mkRat (171603) 1000000))⟩,
    ⟨278, true, ((mkRat (206109) 1000000))⟩,
    ⟨789, true, ((mkRat (49997) 500000))⟩,
    ⟨238, true, ((mkRat (187491) 1000000))⟩,
    ⟨346, true, ((mkRat (16609) 125000))⟩,
    ⟨24, false, ((mkRat (835059) 1000000))⟩,
    ⟨234, true, ((mkRat (10747) 31250))⟩,
    ⟨478, true, ((mkRat (315477) 1000000))⟩]
theorem ppmp_node_rmppmmmmmpStage0Records_eq : ppmp_node_rmppmmmmmpStage0Records = ppmp_node_rmppmmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmmmpStage0Area0_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area1_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area2_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area3_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area4_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area5_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area6_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area7_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area8_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area9_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area10_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area11_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area12_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area13_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area14_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area15_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area16_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area17_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area18_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area19_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area20_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area21_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area22_checked :
    ppmp_node_rmppmmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records (264,3) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Area_checked :
    ppmp_node_rmppmmmmmpStage0.area.check .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 3)] ppmp_node_rmppmmmmmpStage0Records_eq (by decide +kernel) ppmp_node_rmppmmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmpStage0Area0_checked, ppmp_node_rmppmmmmmpStage0Area1_checked, ppmp_node_rmppmmmmmpStage0Area2_checked, ppmp_node_rmppmmmmmpStage0Area3_checked, ppmp_node_rmppmmmmmpStage0Area4_checked, ppmp_node_rmppmmmmmpStage0Area5_checked, ppmp_node_rmppmmmmmpStage0Area6_checked, ppmp_node_rmppmmmmmpStage0Area7_checked, ppmp_node_rmppmmmmmpStage0Area8_checked, ppmp_node_rmppmmmmmpStage0Area9_checked, ppmp_node_rmppmmmmmpStage0Area10_checked, ppmp_node_rmppmmmmmpStage0Area11_checked, ppmp_node_rmppmmmmmpStage0Area12_checked, ppmp_node_rmppmmmmmpStage0Area13_checked, ppmp_node_rmppmmmmmpStage0Area14_checked, ppmp_node_rmppmmmmmpStage0Area15_checked, ppmp_node_rmppmmmmmpStage0Area16_checked, ppmp_node_rmppmmmmmpStage0Area17_checked, ppmp_node_rmppmmmmmpStage0Area18_checked, ppmp_node_rmppmmmmmpStage0Area19_checked, ppmp_node_rmppmmmmmpStage0Area20_checked, ppmp_node_rmppmmmmmpStage0Area21_checked, ppmp_node_rmppmmmmmpStage0Area22_checked]

theorem ppmp_node_rmppmmmmmpStage0Factors0_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Factors1_checked :
    (listSlice ppmp_node_rmppmmmmmpStage0.coordinate.factors (8,2)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Factors_checked : ppmp_node_rmppmmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmmmpStage0Factors0_checked, ppmp_node_rmppmmmmmpStage0Factors1_checked]

def ppmp_node_rmppmmmmmpStage0CutData1 : List Cut := (ppmp_node_rmppmmmmmpStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmmmmpStage0CutBox1 : Box := [((mkRat (115247) 250000), (mkRat (901523) 1000000)), ((mkRat (347) 500), (mkRat (835059) 1000000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (842577) 1000000), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmpStage0Cut1_checked : fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0CutData1 = some ppmp_node_rmppmmmmmpStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmmmmpStage0CutData2 : List Cut := (ppmp_node_rmppmmmmmpStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmmmmpStage0CutBox2 : Box := [((mkRat (581047) 1000000), (mkRat (901523) 1000000)), ((mkRat (347) 500), (mkRat (102363) 125000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (14789) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (842577) 1000000), 1), ((mkRat (357857) 1000000), (mkRat (121317) 200000)), ((mkRat (15943) 20000), (mkRat (101539) 125000)), ((mkRat (842577) 1000000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmpStage0Cut2_checked : fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0CutBox1 ppmp_node_rmppmmmmmpStage0CutData2 = some ppmp_node_rmppmmmmmpStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmmmmpStage0CutData3 : List Cut := (ppmp_node_rmppmmmmmpStage0.coordinate.updates.drop 10).take 4
def ppmp_node_rmppmmmmmpStage0CutBox3 : Box := [((mkRat (581047) 1000000), (mkRat (901523) 1000000)), ((mkRat (347) 500), (mkRat (102363) 125000)), ((mkRat (111083) 1000000), (mkRat (148119) 1000000)), ((mkRat (2063) 20000), (mkRat (14789) 125000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (991297) 1000000), 1), ((mkRat (569549) 1000000), (mkRat (121317) 200000)), ((mkRat (15943) 20000), (mkRat (101539) 125000)), ((mkRat (487169) 500000), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))]
theorem ppmp_node_rmppmmmmmpStage0Cut3_checked : fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0CutBox2 ppmp_node_rmppmmmmmpStage0CutData3 = some ppmp_node_rmppmmmmmpStage0CutBox3 := by
  decide +kernel

theorem ppmp_node_rmppmmmmmpStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0.coordinate.updates = some ppmp_node_rmppmmmmmpStage0.coordinate.final := by
  let chunks := ppmp_node_rmppmmmmmpStage0CutData1 ++ (ppmp_node_rmppmmmmmpStage0CutData2 ++ (ppmp_node_rmppmmmmmpStage0CutData3))
  have hUpdates : chunks = ppmp_node_rmppmmmmmpStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmmmmpStage0CutBox3 = ppmp_node_rmppmmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0Input updates = some ppmp_node_rmppmmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmmmmpStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmmmmpStage0Cut2_checked (ppmp_node_rmppmmmmmpStage0Cut3_checked))))

theorem ppmp_node_rmppmmmmmpStage0Coordinate_checked :
    ppmp_node_rmppmmmmmpStage0.coordinate.check .ppmp ppmp_node_rmppmmmmmpStage0Input ppmp_node_rmppmmmmmpStage0Facts3 ppmp_node_rmppmmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmmmmpStage0Factors_checked ppmp_node_rmppmmmmmpStage0Cuts_checked

theorem ppmp_node_rmppmmmmmpStage0_checked : ppmp_node_rmppmmmmmpStage0.check .ppmp ppmp_node_rmppmmmmmpStage0Input (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmmmmpStage0Signs_checked ppmp_node_rmppmmmmmpStage0Area_checked (ppmp_node_rmppmmmmmpStage0Records_eq ▸ ppmp_node_rmppmmmmmpStage0Coordinate_checked)

theorem ppmp_node_rmppmmmmmpEnd_checked : ppmp_node_rmppmmmmmpEnd.check .ppmp [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmppmmmmmpStage0_checked
  decide +kernel

def ppmp_node_rmppmmmmmp : Branch :=
  .coordinateEnd ppmp_node_rmppmmmmmpEnd

theorem ppmp_node_rmppmmmmmp_checked : ppmp_node_rmppmmmmmp.check .ppmp [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true := by
  change ppmp_node_rmppmmmmmpEnd.check .ppmp [((mkRat (105409) 250000), (mkRat (901523) 1000000)), ((mkRat (408857) 1000000), (mkRat (209287) 250000)), ((mkRat (111083) 1000000), (mkRat (227463) 1000000)), ((mkRat (2063) 20000), (mkRat (220569) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (320769) 1000000), (mkRat (724733) 1000000)), ((mkRat (188281) 1000000), (mkRat (118471) 200000)), ((mkRat (2633) 3125), 1), ((mkRat (297107) 1000000), (mkRat (121317) 200000)), ((mkRat (6251) 12500), (mkRat (101539) 125000)), ((mkRat (2633) 3125), 1), ((mkRat (234621) 500000), (mkRat (101539) 125000)), ((mkRat (92541) 200000), (mkRat (434431) 500000))] (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 6, 9) false :: (Bracket.fact (2, 6, 8) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))) = true
  rw [ppmp_node_rmppmmmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
