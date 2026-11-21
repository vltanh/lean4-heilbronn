module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rpmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 8, 9), [], 2, ((1, 2, 9), true)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(4, 6, 7), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), false)],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (99817897401) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (37029505677) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [12, 3, 1, 17, 46], ⟨areaIndex (0, 1, 6), true, ((mkRat (127439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [6, 16, 7, 14, 45], ⟨areaIndex (0, 2, 8), true, ((mkRat (60733) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [11, 17, 12, 15, 46], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [28, 11, 32, 6, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (3821) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 13, 33, 11, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [61, 16, 32, 7, 45], ⟨areaIndex (2, 4, 8), true, ((mkRat (19251) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [62, 16, 36, 11, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (159199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [61, 22, 64, 19, 55], ⟨areaIndex (1, 3, 4), true, ((mkRat (32521) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [33, 3, 24, 13, 49], ⟨areaIndex (1, 3, 7), true, ((mkRat (124811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [31, 14, 35, 59, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (78301) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [36, 6, 30, 11, 63, 13, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (362257) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [40, 11, 38, 13, 37, 14, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (346411) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [19, 17, 29, 3, 20, 15, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (52531) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [61, 17, 29, 13, 26, 15, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (207881) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [62, 67, 37, 14, 34, 16, 49], ⟨areaIndex (3, 4, 9), true, ((mkRat (6739) 50000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 8), [64, 0, 16, 18, 14, 19, 45], ⟨areaIndex (1, 2, 8), true, ((mkRat (321403) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [64, 58, 16, 21, 14, 70, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (106351) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [11, 24, 62, 4, 13, 22, 48], ⟨areaIndex (1, 3, 8), true, ((mkRat (41781) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [11, 25, 62, 5, 13, 23, 48], ⟨areaIndex (1, 3, 9), true, ((mkRat (144213) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 4 7 8 9), [40, 61, 38, 27, 37, 28, 57], ⟨areaIndex (2, 3, 9), true, ((mkRat (122261) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [12, 68, 17, 61, 13, 29, 43], ⟨areaIndex (3, 6, 7), true, ((mkRat (49351) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [62, 8, 15, 26, 13, 29, 45], ⟨areaIndex (2, 6, 7), true, ((mkRat (102573) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [64, 8, 16, 26, 14, 29, 45], ⟨areaIndex (2, 6, 8), true, ((mkRat (119519) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [11, 30, 64, 9, 16, 27, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (397383) 1000000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 4 8), [11, 31, 64, 10, 16, 77, 47], ⟨areaIndex (2, 4, 9), true, ((mkRat (54957) 250000))⟩⟩,
    ⟨.relation (.six 3 8 2 4 7 9), [81, 35, 37, 28, 82, 33, 56], ⟨areaIndex (2, 7, 9), true, ((mkRat (129017) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [28, 37, 35, 81, 31, 62, 57], ⟨areaIndex (2, 3, 9), true, ((mkRat (153559) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 39, 75, 17, 4, 78, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (87053) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 40, 16, 34, 14, 37, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (4276) 15625))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [19, 40, 22, 83, 73, 37, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (94067) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [6, 38, 11, 31, 7, 35, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (39803) 200000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [18, 38, 65, 31, 19, 35, 52], ⟨areaIndex (1, 8, 9), true, ((mkRat (49849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 8, 60], ⟨areaIndex (0, 2, 4), true, ((mkRat (18521) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [79, 8, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (288573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [64, 11, 47], ⟨areaIndex (0, 4, 8), true, ((mkRat (316181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [78, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (142351) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [86, 88, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (565679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 20, 70], ⟨areaIndex (1, 2, 4), true, ((mkRat (99031) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [79, 20, 85], ⟨areaIndex (1, 2, 7), true, ((mkRat (369679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [80, 20, 74], ⟨areaIndex (1, 2, 8), true, ((mkRat (425221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [35, 76, 89], ⟨areaIndex (1, 3, 8), true, ((mkRat (336911) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [87, 89, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (57353) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [84, 31, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (339559) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [83, 31, 40], ⟨areaIndex (2, 7, 8), true, ((mkRat (315017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [72, 35, 38], ⟨areaIndex (3, 4, 8), true, ((mkRat (16039) 50000))⟩⟩,
    ⟨.relation (.anchorQuad true), [95], ⟨areaIndex (2, 3, 4), false, ((mkRat (150969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [43, 29, 60, 8, 93, 27, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (24301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [43, 29, 60, 8, 14, 100, 102], ⟨areaIndex (3, 6, 8), true, ((mkRat (45689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [43, 29, 60, 8, 69, 84, 72], ⟨areaIndex (3, 6, 9), true, ((mkRat (162669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 8, 9, true⟩, [43, 29, 60, 8, 88, 31, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (2081) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [44, 79, 17, 8, 4, 97, 99], ⟨areaIndex (1, 6, 8), true, ((mkRat (252799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [45, 71, 60, 12, 86, 34, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (16367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [46, 104, 17, 12, 14, 94], ⟨areaIndex (0, 6, 8), true, ((mkRat (27517) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [46, 104, 17, 12, 42, 53], ⟨areaIndex (2, 3, 6), false, ((mkRat (244201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 3, 8, true⟩, [46, 104, 17, 12, 47, 33], ⟨areaIndex (3, 6, 8), false, ((mkRat (601273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [46, 104, 17, 12, 92, 102, 36], ⟨areaIndex (4, 6, 8), true, ((mkRat (29479) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 8, false⟩, [47, 105, 110, 12, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (490813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [49, 40, 88, 86, 6, 27, 100], ⟨areaIndex (2, 3, 9), true, ((mkRat (85671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 7, false⟩, [49, 40, 88, 86, 91, 101], ⟨areaIndex (2, 7, 9), true, ((mkRat (26251) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [50, 29, 70, 20, 0, 90], ⟨areaIndex (0, 2, 6), true, ((mkRat (18823) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [50, 29, 70, 20, 96, 81], ⟨areaIndex (2, 6, 7), true, ((mkRat (3601) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [54, 35, 31, 115, 6, 47], ⟨areaIndex (0, 3, 9), false, ((mkRat (636697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 7, true⟩, [54, 35, 31, 115, 91, 93, 49], ⟨areaIndex (0, 7, 9), false, ((mkRat (500897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 8, true⟩, [54, 35, 31, 115, 97, 98], ⟨areaIndex (1, 8, 9), true, ((mkRat (119631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 4, 8, true⟩, [112, 107, 35, 106, 102, 113], ⟨areaIndex (4, 8, 9), true, ((mkRat (50553) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [57, 40, 122, 37, 11, 93, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (9561) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 6, false⟩, [57, 40, 122, 37, 60, 17, 110], ⟨areaIndex (0, 6, 9), true, ((mkRat (149137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [57, 40, 122, 37, 65, 66, 98], ⟨areaIndex (1, 3, 9), true, ((mkRat (84947) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [57, 40, 122, 37, 61, 27, 100], ⟨areaIndex (2, 3, 9), true, ((mkRat (43963) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 6, true⟩, [57, 40, 122, 37, 29, 118, 80], ⟨areaIndex (2, 6, 9), true, ((mkRat (1596) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [57, 40, 122, 37, 71, 104, 105], ⟨areaIndex (3, 6, 9), true, ((mkRat (18111) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (509) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 4, 8) false), ((mkRat (259889) 1000000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1798281) 1000000)⟩, [11, 46], ⟨areaIndex (0, 4, 7), true, ((mkRat (666827) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [11, 119], ⟨areaIndex (0, 4, 9), true, ((mkRat (115093) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 9, 7, 3, 0), false, ((mkRat (38) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩⟩) ⟨areaIndex (0, 4, 9), areaIndex (0, 3, 4), areaIndex (3, 4, 9), (mkRat (1404662045321) 1000000000000)⟩, [130, 45], ⟨areaIndex (3, 4, 9), true, ((mkRat (135909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [29, 117, 60], ⟨areaIndex (0, 2, 4), true, ((mkRat (23207) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [118, 117, 17], ⟨areaIndex (0, 2, 7), true, ((mkRat (302347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [127, 117, 124], ⟨areaIndex (0, 2, 9), true, ((mkRat (86349) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [104, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (61501) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 123, 88], ⟨areaIndex (0, 3, 8), true, ((mkRat (154013) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 35, 123], ⟨areaIndex (0, 8, 9), false, ((mkRat (15131) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [118, 20, 85], ⟨areaIndex (1, 2, 7), true, ((mkRat (191169) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [80, 20, 108], ⟨areaIndex (1, 2, 8), true, ((mkRat (232659) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [35, 125, 121], ⟨areaIndex (1, 3, 8), true, ((mkRat (15301) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [126, 31, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (90463) 250000))⟩⟩,
    ⟨.relation (.fan (2, 7, 8) 9), [116, 31, 40], ⟨areaIndex (2, 7, 8), true, ((mkRat (63451) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [131, 35, 122], ⟨areaIndex (3, 4, 8), true, ((mkRat (66003) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [35, 128, 107], ⟨areaIndex (3, 6, 8), true, ((mkRat (4727) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [37, 122, 40], ⟨areaIndex (4, 7, 8), true, ((mkRat (143553) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [40, 109, 107], ⟨areaIndex (6, 7, 8), true, ((mkRat (163993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [136, 2, 92, 1, 45], ⟨areaIndex (0, 1, 8), true, ((mkRat (40681) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [123, 2, 130, 1, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (7367) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [12, 148, 1, 124, 119], ⟨areaIndex (0, 1, 6), true, ((mkRat (65279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 124, 12, 130, 119], ⟨areaIndex (0, 4, 6), true, ((mkRat (289091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [81, 20, 29, 138, 50], ⟨areaIndex (2, 6, 7), true, ((mkRat (58567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [141, 11, 143, 6, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (49167) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [103, 47, 143, 6, 11], ⟨areaIndex (2, 3, 8), false, ((mkRat (114577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [131, 135, 34, 11, 119], ⟨areaIndex (3, 4, 7), true, ((mkRat (10199) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [95, 11, 103, 41, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (272389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [154, 92, 145, 11, 48], ⟨areaIndex (3, 4, 8), true, ((mkRat (345901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [154, 130, 37, 11, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (187119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [144, 17, 12, 146, 114], ⟨areaIndex (3, 6, 7), true, ((mkRat (133801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [31, 123, 35, 134, 137], ⟨areaIndex (2, 3, 9), true, ((mkRat (101223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [157, 88, 35, 130, 119], ⟨areaIndex (4, 8, 9), true, ((mkRat (125733) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [95, 17, 29, 3, 20, 129, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (117459) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [156, 149, 92, 21, 136, 161, 45], ⟨areaIndex (1, 6, 8), true, ((mkRat (64513) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 11, 20, 41, 111, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (27621) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 8), [156, 163, 92, 26, 136, 29, 45], ⟨areaIndex (2, 6, 8), true, ((mkRat (70323) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [11, 142, 156, 133, 92, 27, 47], ⟨areaIndex (2, 4, 7), true, ((mkRat (457653) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 2 7 9), [133, 35, 86, 141, 134, 33, 47], ⟨areaIndex (2, 7, 9), true, ((mkRat (167767) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 8), [1, 146, 140, 17, 147, 158, 47], ⟨areaIndex (1, 6, 7), true, ((mkRat (207923) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 40, 92, 34, 136, 37, 120], ⟨areaIndex (3, 4, 8), true, ((mkRat (188763) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 40, 92, 34, 136, 37, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (146359) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [95, 40, 22, 166, 139, 37, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (132729) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [6, 160, 11, 31, 132, 35, 103], ⟨areaIndex (0, 8, 9), true, ((mkRat (118351) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [18, 160, 155, 31, 95, 35, 103], ⟨areaIndex (1, 8, 9), true, ((mkRat (32209) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [152, 42, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (804921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [168, 11, 47], ⟨areaIndex (0, 4, 8), true, ((mkRat (375309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [157, 11, 119], ⟨areaIndex (0, 4, 9), true, ((mkRat (49753) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [158, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (319801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 123, 171], ⟨areaIndex (0, 3, 8), true, ((mkRat (100969) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 47, 171], ⟨areaIndex (0, 3, 9), false, ((mkRat (619623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [169, 171, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (31121) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 20, 161], ⟨areaIndex (1, 2, 4), true, ((mkRat (210459) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [151, 20, 167], ⟨areaIndex (1, 2, 7), true, ((mkRat (418057) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [164, 20, 162], ⟨areaIndex (1, 2, 8), true, ((mkRat (245849) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [170, 172, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (193387) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [159, 31, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (194223) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [153, 31, 35], ⟨areaIndex (2, 3, 9), false, ((mkRat (77377) 200000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [166, 31, 40], ⟨areaIndex (2, 7, 8), true, ((mkRat (353767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [157, 35, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (101463) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [37, 160, 40], ⟨areaIndex (4, 7, 8), true, ((mkRat (311733) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [152], ⟨areaIndex (1, 2, 4), false, ((mkRat (75833) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [180], ⟨areaIndex (2, 3, 4), false, ((mkRat (289541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [173, 29, 150, 163, 176, 27, 154], ⟨areaIndex (3, 6, 7), true, ((mkRat (134437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [173, 29, 150, 163, 177, 184, 187], ⟨areaIndex (3, 6, 8), true, ((mkRat (439281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [173, 29, 150, 163, 123, 159, 157], ⟨areaIndex (3, 6, 9), true, ((mkRat (226237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [173, 29, 150, 163, 179, 186, 188], ⟨areaIndex (6, 7, 8), true, ((mkRat (181363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [44, 151, 17, 163, 147, 182, 183], ⟨areaIndex (1, 6, 8), true, ((mkRat (289451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [46, 191, 17, 12, 177, 179], ⟨areaIndex (0, 6, 8), true, ((mkRat (24993) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 8, false⟩, [47, 192, 196, 12, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (104261) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 3, 7, false⟩, [47, 192, 196, 12, 176, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (39273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [47, 35, 171, 123, 11, 56], ⟨areaIndex (3, 4, 9), false, ((mkRat (164437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [47, 35, 171, 123, 174, 187], ⟨areaIndex (4, 8, 9), true, ((mkRat (3449) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [178, 193, 124, 12, 11, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (151317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 2, 3, true⟩, [178, 193, 124, 12, 42, 185], ⟨areaIndex (2, 3, 6), false, ((mkRat (28569) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 3, false⟩, [189, 29, 161, 20, 18, 152], ⟨areaIndex (2, 3, 6), true, ((mkRat (103067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [189, 29, 161, 20, 181, 165], ⟨areaIndex (2, 6, 7), true, ((mkRat (33561) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [57, 40, 200, 37, 11, 176, 177], ⟨areaIndex (0, 3, 9), true, ((mkRat (521007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 6, false⟩, [57, 40, 200, 37, 201, 17, 196], ⟨areaIndex (0, 6, 9), true, ((mkRat (39783) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [57, 40, 200, 37, 161, 167, 195], ⟨areaIndex (1, 6, 9), true, ((mkRat (227501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 6, true⟩, [57, 40, 200, 37, 29, 204, 164], ⟨areaIndex (2, 6, 9), true, ((mkRat (56317) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [29, 163, 201], ⟨areaIndex (0, 2, 4), true, ((mkRat (253059) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [208, 163, 206], ⟨areaIndex (0, 2, 9), true, ((mkRat (1529) 4000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [198, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (85773) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 205, 171], ⟨areaIndex (0, 3, 8), true, ((mkRat (850709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 35, 205], ⟨areaIndex (0, 8, 9), false, ((mkRat (167659) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [203, 20, 21], ⟨areaIndex (1, 2, 3), true, ((mkRat (289067) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [157, 35, 200], ⟨areaIndex (3, 4, 8), true, ((mkRat (418079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [209, 1, 42, 41, 45], ⟨areaIndex (0, 1, 2), true, ((mkRat (163763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [212, 2, 174, 1, 45], ⟨areaIndex (0, 1, 8), true, ((mkRat (235491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [211, 217, 1, 179, 47], ⟨areaIndex (0, 1, 7), true, ((mkRat (177083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 206, 12, 175, 178], ⟨areaIndex (0, 4, 6), true, ((mkRat (317911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [11, 179, 211, 174, 47], ⟨areaIndex (0, 4, 7), true, ((mkRat (151321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [178, 48, 211, 175, 11], ⟨areaIndex (0, 7, 9), false, ((mkRat (456053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 3, 4, 6⟩), [152, 20, 29, 214, 189], ⟨areaIndex (2, 3, 6), true, ((mkRat (10461) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [190, 47, 215, 6, 11], ⟨areaIndex (2, 3, 8), false, ((mkRat (107877) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [157, 211, 34, 11, 178], ⟨areaIndex (3, 4, 7), true, ((mkRat (122881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [224, 175, 37, 11, 48], ⟨areaIndex (3, 4, 9), true, ((mkRat (108143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [192, 17, 12, 194, 197], ⟨areaIndex (3, 6, 7), true, ((mkRat (35769) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [31, 205, 35, 210, 213], ⟨areaIndex (2, 3, 9), true, ((mkRat (250517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [199, 221, 37, 205, 175], ⟨areaIndex (3, 7, 9), false, ((mkRat (204069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [225, 171, 35, 175, 178], ⟨areaIndex (4, 8, 9), true, ((mkRat (78649) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [180, 17, 29, 218, 20, 220, 44], ⟨areaIndex (1, 4, 6), true, ((mkRat (65099) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 29, 11, 20, 41, 202, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (723) 6250))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 9), [225, 231, 175, 222, 205, 29, 45], ⟨areaIndex (2, 6, 9), true, ((mkRat (12679) 100000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 4 8), [11, 31, 215, 210, 174, 227, 47], ⟨areaIndex (2, 4, 9), true, ((mkRat (90041) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 40, 174, 34, 212, 37, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (443151) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 40, 174, 34, 212, 37, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (7821) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [6, 229, 11, 31, 209, 35, 213], ⟨areaIndex (2, 3, 4), true, ((mkRat (111669) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [6, 229, 11, 31, 209, 35, 190], ⟨areaIndex (0, 8, 9), true, ((mkRat (32331) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [236, 42, 45], ⟨areaIndex (0, 2, 4), false, ((mkRat (751581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [29, 231, 219], ⟨areaIndex (0, 2, 4), true, ((mkRat (526591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [234, 11, 47], ⟨areaIndex (0, 4, 8), true, ((mkRat (220467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [225, 11, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (543771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [226, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (72969) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [228, 178, 235], ⟨areaIndex (0, 3, 7), false, ((mkRat (127713) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 205, 237], ⟨areaIndex (0, 3, 8), true, ((mkRat (174531) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [35, 47, 237], ⟨areaIndex (0, 3, 9), false, ((mkRat (597677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [235, 237, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (83061) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 20, 230], ⟨areaIndex (1, 2, 4), true, ((mkRat (111599) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [232, 20, 207], ⟨areaIndex (1, 2, 9), true, ((mkRat (447291) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [227, 31, 35], ⟨areaIndex (2, 3, 8), true, ((mkRat (436517) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [225, 35, 229], ⟨areaIndex (3, 4, 8), true, ((mkRat (58323) 125000))⟩⟩,
    ⟨.relation (.anchorQuad true), [236], ⟨areaIndex (1, 2, 4), false, ((mkRat (138331) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [247], ⟨areaIndex (2, 3, 4), false, ((mkRat (138401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [238, 29, 219, 231, 244, 249, 250], ⟨areaIndex (3, 6, 8), true, ((mkRat (61889) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [238, 29, 219, 231, 205, 227, 225], ⟨areaIndex (3, 6, 9), true, ((mkRat (268471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [243, 226, 17, 12, 244, 246], ⟨areaIndex (0, 6, 8), true, ((mkRat (55967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 8, false⟩, [47, 253, 255, 12, 47], ⟨areaIndex (0, 6, 8), false, ((mkRat (361213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 3, 4, false⟩, [47, 253, 255, 12, 11, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (37529) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 3, 7, false⟩, [47, 253, 255, 12, 242, 33], ⟨areaIndex (3, 6, 7), true, ((mkRat (6231) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [47, 35, 237, 205, 240, 250], ⟨areaIndex (4, 8, 9), true, ((mkRat (85159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [245, 254, 206, 12, 11, 241], ⟨areaIndex (0, 4, 6), true, ((mkRat (16839) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [251, 29, 230, 20, 216, 239], ⟨areaIndex (0, 2, 6), true, ((mkRat (116031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 4, false⟩, [251, 29, 230, 20, 251], ⟨areaIndex (1, 4, 6), false, ((mkRat (91831) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 9, false⟩, [251, 29, 230, 20, 248, 233], ⟨areaIndex (2, 6, 9), true, ((mkRat (135713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [223, 35, 31, 227, 261, 12, 256], ⟨areaIndex (0, 6, 9), false, ((mkRat (200613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [57, 40, 259, 37, 11, 242, 244], ⟨areaIndex (0, 3, 9), true, ((mkRat (561507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 6, false⟩, [57, 40, 259, 37, 260, 17, 255], ⟨areaIndex (0, 6, 9), true, ((mkRat (2667) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [57, 40, 259, 37, 257, 258, 253], ⟨areaIndex (3, 6, 9), true, ((mkRat (284477) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [263, 261, 266], ⟨areaIndex (0, 2, 9), true, ((mkRat (13201) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [258, 12, 17], ⟨areaIndex (0, 3, 7), true, ((mkRat (24087) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [35, 265, 237], ⟨areaIndex (0, 3, 8), true, ((mkRat (182631) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 35, 265], ⟨areaIndex (0, 8, 9), false, ((mkRat (147409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [245, 12, 266], ⟨areaIndex (3, 6, 9), false, ((mkRat (333989) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [245, 267, 266], ⟨areaIndex (0, 3, 6), false, ((mkRat (8907) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [265, 2, 241, 1, 45], ⟨areaIndex (0, 1, 9), true, ((mkRat (55631) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [12, 274, 1, 266, 245], ⟨areaIndex (0, 1, 6), true, ((mkRat (80239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [11, 266, 12, 241, 245], ⟨areaIndex (0, 4, 6), true, ((mkRat (88773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [47, 48, 269, 240, 11], ⟨areaIndex (0, 7, 8), false, ((mkRat (79543) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [245, 48, 269, 241, 11], ⟨areaIndex (0, 7, 9), false, ((mkRat (2453) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [270, 17, 12, 246, 256], ⟨areaIndex (0, 3, 7), true, ((mkRat (406189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [252, 245, 225, 6, 11], ⟨areaIndex (2, 3, 9), false, ((mkRat (328117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [33, 265, 35, 279, 47], ⟨areaIndex (3, 7, 9), true, ((mkRat (94799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 4⟩), [29, 275, 20, 276, 262], ⟨areaIndex (0, 2, 6), true, ((mkRat (130533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [31, 265, 35, 268, 271], ⟨areaIndex (2, 3, 9), true, ((mkRat (155191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [31, 265, 35, 268, 280], ⟨areaIndex (0, 8, 9), true, ((mkRat (278883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [281, 241, 37, 265, 278], ⟨areaIndex (3, 4, 9), true, ((mkRat (264393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [285, 284, 35, 241, 245], ⟨areaIndex (4, 8, 9), true, ((mkRat (10399) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [29, 1, 20, 11, 251, 273, 262], ⟨areaIndex (0, 2, 3), true, ((mkRat (25803) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [37, 12, 281, 276, 285, 17, 264], ⟨areaIndex (3, 4, 7), true, ((mkRat (333477) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [288, 284, 37, 270, 281, 240, 277], ⟨areaIndex (3, 4, 9), true, ((mkRat (276233) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [29, 265, 276, 283, 282, 289, 272], ⟨areaIndex (0, 2, 4), true, ((mkRat (297153) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [252, 271, 11, 31, 290, 35, 286], ⟨areaIndex (0, 2, 3), false, ((mkRat (19099) 200000))⟩⟩]⟩, .interval 287 291⟩

def ppmp_node_rpmmpmEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rpmmpmEndFacts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rpmmpmEndSignData1 : List SignStep := (ppmp_node_rpmmpmEnd.signs.drop 0).take 8
def ppmp_node_rpmmpmEndFacts1 : List SFact := ppmp_node_rpmmpmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmpmEndFacts0
theorem ppmp_node_rpmmpmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts0 ppmp_node_rpmmpmEndSignData1 = some ppmp_node_rpmmpmEndFacts1 := by
  decide +kernel

def ppmp_node_rpmmpmEndSignData2 : List SignStep := (ppmp_node_rpmmpmEnd.signs.drop 8).take 8
def ppmp_node_rpmmpmEndFacts2 : List SFact := ppmp_node_rpmmpmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmpmEndFacts1
theorem ppmp_node_rpmmpmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts1 ppmp_node_rpmmpmEndSignData2 = some ppmp_node_rpmmpmEndFacts2 := by
  decide +kernel

def ppmp_node_rpmmpmEndSignData3 : List SignStep := (ppmp_node_rpmmpmEnd.signs.drop 16).take 8
def ppmp_node_rpmmpmEndFacts3 : List SFact := ppmp_node_rpmmpmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmpmEndFacts2
theorem ppmp_node_rpmmpmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts2 ppmp_node_rpmmpmEndSignData3 = some ppmp_node_rpmmpmEndFacts3 := by
  decide +kernel

def ppmp_node_rpmmpmEndSignData4 : List SignStep := (ppmp_node_rpmmpmEnd.signs.drop 24).take 1
def ppmp_node_rpmmpmEndFacts4 : List SFact := ppmp_node_rpmmpmEndSignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rpmmpmEndFacts3
theorem ppmp_node_rpmmpmEndSigns4_checked :
    replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts3 ppmp_node_rpmmpmEndSignData4 = some ppmp_node_rpmmpmEndFacts4 := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts0 ppmp_node_rpmmpmEnd.signs = some ppmp_node_rpmmpmEndFacts4 := by
  let chunks := ppmp_node_rpmmpmEndSignData1 ++ (ppmp_node_rpmmpmEndSignData2 ++ (ppmp_node_rpmmpmEndSignData3 ++ (ppmp_node_rpmmpmEndSignData4)))
  have hSteps : chunks = ppmp_node_rpmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts0 steps = some ppmp_node_rpmmpmEndFacts4)
    hSteps (replaySigns_compose ppmp_node_rpmmpmEndSigns1_checked (replaySigns_compose ppmp_node_rpmmpmEndSigns2_checked (replaySigns_compose ppmp_node_rpmmpmEndSigns3_checked (ppmp_node_rpmmpmEndSigns4_checked))))

theorem ppmp_node_rpmmpmEndSeeds0_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds1_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds2_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds3_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds4_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds5_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds6_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds7_checked :
    (listSlice ppmp_node_rpmmpmEnd.area.seeds (56,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndSeeds_checked : ppmp_node_rpmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmpmEndSeeds0_checked, ppmp_node_rpmmpmEndSeeds1_checked, ppmp_node_rpmmpmEndSeeds2_checked, ppmp_node_rpmmpmEndSeeds3_checked, ppmp_node_rpmmpmEndSeeds4_checked, ppmp_node_rpmmpmEndSeeds5_checked, ppmp_node_rpmmpmEndSeeds6_checked, ppmp_node_rpmmpmEndSeeds7_checked]

def ppmp_node_rpmmpmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨18, true, ((mkRat (99817897401) 500000000000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨29, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨238, false, ((mkRat (37029505677) 62500000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨16, true, ((mkRat (127439) 1000000))⟩,
    ⟨28, true, ((mkRat (60733) 200000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨234, true, ((mkRat (3821) 12500))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨248, true, ((mkRat (19251) 100000))⟩,
    ⟨348, true, ((mkRat (159199) 500000))⟩,
    ⟨134, true, ((mkRat (32521) 200000))⟩,
    ⟨137, true, ((mkRat (124811) 1000000))⟩,
    ⟨89, true, ((mkRat (78301) 500000))⟩,
    ⟨247, true, ((mkRat (362257) 1000000))⟩,
    ⟨39, true, ((mkRat (346411) 1000000))⟩,
    ⟨146, true, ((mkRat (52531) 250000))⟩,
    ⟨346, true, ((mkRat (207881) 1000000))⟩,
    ⟨349, true, ((mkRat (6739) 50000))⟩,
    ⟨128, true, ((mkRat (321403) 1000000))⟩,
    ⟨168, true, ((mkRat (106351) 500000))⟩,
    ⟨138, true, ((mkRat (41781) 125000))⟩,
    ⟨139, true, ((mkRat (144213) 1000000))⟩,
    ⟨239, true, ((mkRat (122261) 1000000))⟩,
    ⟨367, true, ((mkRat (49351) 500000))⟩,
    ⟨267, true, ((mkRat (102573) 1000000))⟩,
    ⟨268, true, ((mkRat (119519) 1000000))⟩,
    ⟨247, true, ((mkRat (397383) 1000000))⟩,
    ⟨249, true, ((mkRat (54957) 250000))⟩,
    ⟨279, true, ((mkRat (129017) 1000000))⟩,
    ⟨239, true, ((mkRat (153559) 1000000))⟩,
    ⟨167, true, ((mkRat (87053) 500000))⟩,
    ⟨79, true, ((mkRat (4276) 15625))⟩,
    ⟨179, true, ((mkRat (94067) 1000000))⟩,
    ⟨89, true, ((mkRat (39803) 200000))⟩,
    ⟨189, true, ((mkRat (49849) 500000))⟩,
    ⟨24, true, ((mkRat (18521) 40000))⟩,
    ⟨27, true, ((mkRat (288573) 1000000))⟩,
    ⟨48, true, ((mkRat (316181) 1000000))⟩,
    ⟨37, true, ((mkRat (142351) 500000))⟩,
    ⟨78, true, ((mkRat (565679) 1000000))⟩,
    ⟨124, true, ((mkRat (99031) 250000))⟩,
    ⟨127, true, ((mkRat (369679) 1000000))⟩,
    ⟨128, true, ((mkRat (425221) 1000000))⟩,
    ⟨138, true, ((mkRat (336911) 1000000))⟩,
    ⟨178, true, ((mkRat (57353) 200000))⟩,
    ⟨238, true, ((mkRat (339559) 1000000))⟩,
    ⟨278, true, ((mkRat (315017) 1000000))⟩,
    ⟨348, true, ((mkRat (16039) 50000))⟩,
    ⟨234, false, ((mkRat (150969) 250000))⟩,
    ⟨367, true, ((mkRat (24301) 200000))⟩,
    ⟨368, true, ((mkRat (45689) 125000))⟩,
    ⟨369, true, ((mkRat (162669) 1000000))⟩,
    ⟨689, true, ((mkRat (2081) 20000))⟩,
    ⟨168, true, ((mkRat (252799) 1000000))⟩,
    ⟨679, true, ((mkRat (16367) 125000))⟩,
    ⟨68, true, ((mkRat (27517) 125000))⟩,
    ⟨236, false, ((mkRat (244201) 1000000))⟩,
    ⟨368, false, ((mkRat (601273) 1000000))⟩,
    ⟨468, true, ((mkRat (29479) 100000))⟩,
    ⟨68, false, ((mkRat (490813) 1000000))⟩,
    ⟨239, true, ((mkRat (85671) 500000))⟩,
    ⟨279, true, ((mkRat (26251) 200000))⟩,
    ⟨26, true, ((mkRat (18823) 200000))⟩,
    ⟨267, true, ((mkRat (3601) 31250))⟩,
    ⟨39, false, ((mkRat (636697) 1000000))⟩,
    ⟨79, false, ((mkRat (500897) 1000000))⟩,
    ⟨189, true, ((mkRat (119631) 1000000))⟩,
    ⟨489, true, ((mkRat (50553) 500000))⟩,
    ⟨39, true, ((mkRat (9561) 20000))⟩,
    ⟨69, true, ((mkRat (149137) 1000000))⟩,
    ⟨139, true, ((mkRat (84947) 500000))⟩,
    ⟨239, true, ((mkRat (43963) 250000))⟩,
    ⟨269, true, ((mkRat (1596) 15625))⟩,
    ⟨369, true, ((mkRat (18111) 100000))⟩,
    ⟨47, true, ((mkRat (666827) 1000000))⟩,
    ⟨49, true, ((mkRat (115093) 250000))⟩,
    ⟨349, true, ((mkRat (135909) 1000000))⟩,
    ⟨24, true, ((mkRat (23207) 50000))⟩,
    ⟨27, true, ((mkRat (302347) 1000000))⟩,
    ⟨29, true, ((mkRat (86349) 250000))⟩,
    ⟨37, true, ((mkRat (61501) 200000))⟩,
    ⟨38, true, ((mkRat (154013) 200000))⟩,
    ⟨89, false, ((mkRat (15131) 40000))⟩,
    ⟨127, true, ((mkRat (191169) 500000))⟩,
    ⟨128, true, ((mkRat (232659) 500000))⟩,
    ⟨138, true, ((mkRat (15301) 40000))⟩,
    ⟨238, true, ((mkRat (90463) 250000))⟩,
    ⟨278, true, ((mkRat (63451) 200000))⟩,
    ⟨348, true, ((mkRat (66003) 200000))⟩,
    ⟨368, true, ((mkRat (4727) 12500))⟩,
    ⟨478, true, ((mkRat (143553) 500000))⟩,
    ⟨678, true, ((mkRat (163993) 500000))⟩,
    ⟨18, true, ((mkRat (40681) 200000))⟩,
    ⟨19, true, ((mkRat (7367) 31250))⟩,
    ⟨16, true, ((mkRat (65279) 500000))⟩,
    ⟨46, true, ((mkRat (289091) 1000000))⟩,
    ⟨267, true, ((mkRat (58567) 500000))⟩,
    ⟨234, true, ((mkRat (49167) 125000))⟩,
    ⟨238, false, ((mkRat (114577) 200000))⟩,
    ⟨347, true, ((mkRat (10199) 50000))⟩,
    ⟨134, true, ((mkRat (272389) 1000000))⟩,
    ⟨348, true, ((mkRat (345901) 1000000))⟩,
    ⟨349, true, ((mkRat (187119) 1000000))⟩,
    ⟨367, true, ((mkRat (133801) 1000000))⟩,
    ⟨239, true, ((mkRat (101223) 500000))⟩,
    ⟨489, true, ((mkRat (125733) 1000000))⟩,
    ⟨146, true, ((mkRat (117459) 500000))⟩,
    ⟨168, true, ((mkRat (64513) 250000))⟩,
    ⟨26, true, ((mkRat (27621) 250000))⟩,
    ⟨268, true, ((mkRat (70323) 500000))⟩,
    ⟨247, true, ((mkRat (457653) 1000000))⟩,
    ⟨279, true, ((mkRat (167767) 1000000))⟩,
    ⟨167, true, ((mkRat (207923) 1000000))⟩,
    ⟨348, true, ((mkRat (188763) 500000))⟩,
    ⟨79, true, ((mkRat (146359) 500000))⟩,
    ⟨179, true, ((mkRat (132729) 1000000))⟩,
    ⟨89, true, ((mkRat (118351) 500000))⟩,
    ⟨189, true, ((mkRat (32209) 200000))⟩,
    ⟨24, false, ((mkRat (804921) 1000000))⟩,
    ⟨48, true, ((mkRat (375309) 1000000))⟩,
    ⟨49, true, ((mkRat (49753) 100000))⟩,
    ⟨37, true, ((mkRat (319801) 1000000))⟩,
    ⟨38, true, ((mkRat (100969) 125000))⟩,
    ⟨39, false, ((mkRat (619623) 1000000))⟩,
    ⟨78, true, ((mkRat (31121) 50000))⟩,
    ⟨124, true, ((mkRat (210459) 500000))⟩,
    ⟨127, true, ((mkRat (418057) 1000000))⟩,
    ⟨128, true, ((mkRat (245849) 500000))⟩,
    ⟨178, true, ((mkRat (193387) 500000))⟩,
    ⟨238, true, ((mkRat (194223) 500000))⟩,
    ⟨239, false, ((mkRat (77377) 200000))⟩,
    ⟨278, true, ((mkRat (353767) 1000000))⟩,
    ⟨348, true, ((mkRat (101463) 250000))⟩,
    ⟨478, true, ((mkRat (311733) 1000000))⟩,
    ⟨124, false, ((mkRat (75833) 125000))⟩,
    ⟨234, false, ((mkRat (289541) 500000))⟩,
    ⟨367, true, ((mkRat (134437) 1000000))⟩,
    ⟨368, true, ((mkRat (439281) 1000000))⟩,
    ⟨369, true, ((mkRat (226237) 1000000))⟩,
    ⟨678, true, ((mkRat (181363) 500000))⟩,
    ⟨168, true, ((mkRat (289451) 1000000))⟩,
    ⟨68, true, ((mkRat (24993) 100000))⟩,
    ⟨68, false, ((mkRat (104261) 250000))⟩,
    ⟨367, true, ((mkRat (39273) 250000))⟩,
    ⟨349, false, ((mkRat (164437) 500000))⟩,
    ⟨489, true, ((mkRat (3449) 25000))⟩,
    ⟨46, true, ((mkRat (151317) 500000))⟩,
    ⟨236, false, ((mkRat (28569) 125000))⟩,
    ⟨236, true, ((mkRat (103067) 1000000))⟩,
    ⟨267, true, ((mkRat (33561) 250000))⟩,
    ⟨39, true, ((mkRat (521007) 1000000))⟩,
    ⟨69, true, ((mkRat (39783) 250000))⟩,
    ⟨169, true, ((mkRat (227501) 1000000))⟩,
    ⟨269, true, ((mkRat (56317) 500000))⟩,
    ⟨24, true, ((mkRat (253059) 500000))⟩,
    ⟨29, true, ((mkRat (1529) 4000))⟩,
    ⟨37, true, ((mkRat (85773) 250000))⟩,
    ⟨38, true, ((mkRat (850709) 1000000))⟩,
    ⟨89, false, ((mkRat (167659) 500000))⟩,
    ⟨123, true, ((mkRat (289067) 1000000))⟩,
    ⟨348, true, ((mkRat (418079) 1000000))⟩,
    ⟨12, true, ((mkRat (163763) 1000000))⟩,
    ⟨18, true, ((mkRat (235491) 1000000))⟩,
    ⟨17, true, ((mkRat (177083) 500000))⟩,
    ⟨46, true, ((mkRat (317911) 1000000))⟩,
    ⟨47, true, ((mkRat (151321) 200000))⟩,
    ⟨79, false, ((mkRat (456053) 1000000))⟩,
    ⟨236, true, ((mkRat (10461) 100000))⟩,
    ⟨238, false, ((mkRat (107877) 200000))⟩,
    ⟨347, true, ((mkRat (122881) 500000))⟩,
    ⟨349, true, ((mkRat (108143) 500000))⟩,
    ⟨367, true, ((mkRat (35769) 200000))⟩,
    ⟨239, true, ((mkRat (250517) 1000000))⟩,
    ⟨379, false, ((mkRat (204069) 1000000))⟩,
    ⟨489, true, ((mkRat (78649) 500000))⟩,
    ⟨146, true, ((mkRat (65099) 250000))⟩,
    ⟨26, true, ((mkRat (723) 6250))⟩,
    ⟨269, true, ((mkRat (12679) 100000))⟩,
    ⟨249, true, ((mkRat (90041) 250000))⟩,
    ⟨348, true, ((mkRat (443151) 1000000))⟩,
    ⟨79, true, ((mkRat (7821) 25000))⟩,
    ⟨234, true, ((mkRat (111669) 250000))⟩,
    ⟨89, true, ((mkRat (32331) 125000))⟩,
    ⟨24, false, ((mkRat (751581) 1000000))⟩,
    ⟨24, true, ((mkRat (526591) 1000000))⟩,
    ⟨48, true, ((mkRat (220467) 500000))⟩,
    ⟨49, true, ((mkRat (543771) 1000000))⟩,
    ⟨37, true, ((mkRat (72969) 200000))⟩,
    ⟨37, false, ((mkRat (127713) 250000))⟩,
    ⟨38, true, ((mkRat (174531) 200000))⟩,
    ⟨39, false, ((mkRat (597677) 1000000))⟩,
    ⟨78, true, ((mkRat (83061) 125000))⟩,
    ⟨124, true, ((mkRat (111599) 250000))⟩,
    ⟨129, true, ((mkRat (447291) 1000000))⟩,
    ⟨238, true, ((mkRat (436517) 1000000))⟩,
    ⟨348, true, ((mkRat (58323) 125000))⟩,
    ⟨124, false, ((mkRat (138331) 250000))⟩,
    ⟨234, false, ((mkRat (138401) 250000))⟩,
    ⟨368, true, ((mkRat (61889) 125000))⟩,
    ⟨369, true, ((mkRat (268471) 1000000))⟩,
    ⟨68, true, ((mkRat (55967) 200000))⟩,
    ⟨68, false, ((mkRat (361213) 1000000))⟩,
    ⟨346, true, ((mkRat (37529) 100000))⟩,
    ⟨367, true, ((mkRat (6231) 31250))⟩,
    ⟨489, true, ((mkRat (85159) 500000))⟩,
    ⟨46, true, ((mkRat (16839) 50000))⟩,
    ⟨26, true, ((mkRat (116031) 1000000))⟩,
    ⟨146, false, ((mkRat (91831) 250000))⟩,
    ⟨269, true, ((mkRat (135713) 1000000))⟩,
    ⟨69, false, ((mkRat (200613) 1000000))⟩,
    ⟨39, true, ((mkRat (561507) 1000000))⟩,
    ⟨69, true, ((mkRat (2667) 15625))⟩,
    ⟨369, true, ((mkRat (284477) 1000000))⟩,
    ⟨29, true, ((mkRat (13201) 31250))⟩,
    ⟨37, true, ((mkRat (24087) 62500))⟩,
    ⟨38, true, ((mkRat (182631) 200000))⟩,
    ⟨89, false, ((mkRat (147409) 500000))⟩,
    ⟨369, false, ((mkRat (333989) 1000000))⟩,
    ⟨36, false, ((mkRat (8907) 62500))⟩,
    ⟨19, true, ((mkRat (55631) 200000))⟩,
    ⟨16, true, ((mkRat (80239) 500000))⟩,
    ⟨46, true, ((mkRat (88773) 250000))⟩,
    ⟨78, false, ((mkRat (79543) 100000))⟩,
    ⟨79, false, ((mkRat (2453) 6250))⟩,
    ⟨37, true, ((mkRat (406189) 1000000))⟩,
    ⟨239, false, ((mkRat (328117) 1000000))⟩,
    ⟨379, true, ((mkRat (94799) 1000000))⟩,
    ⟨26, true, ((mkRat (130533) 1000000))⟩,
    ⟨239, true, ((mkRat (155191) 500000))⟩,
    ⟨89, true, ((mkRat (278883) 1000000))⟩,
    ⟨349, true, ((mkRat (264393) 1000000))⟩,
    ⟨489, true, ((mkRat (10399) 50000))⟩,
    ⟨23, true, ((mkRat (25803) 200000))⟩,
    ⟨347, true, ((mkRat (333477) 1000000))⟩,
    ⟨349, true, ((mkRat (276233) 1000000))⟩,
    ⟨24, true, ((mkRat (297153) 500000))⟩,
    ⟨23, false, ((mkRat (19099) 200000))⟩]
theorem ppmp_node_rpmmpmEndRecords_eq : ppmp_node_rpmmpmEndRecords = ppmp_node_rpmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rpmmpmEndArea0_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea1_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea2_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea3_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea4_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea5_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea6_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea7_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea8_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea9_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea10_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea11_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea12_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea13_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea14_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea15_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea16_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea17_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea18_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea19_checked :
    ppmp_node_rpmmpmEnd.area.checkSlice .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 ppmp_node_rpmmpmEndRecords (228,6) = true := by
  decide +kernel

theorem ppmp_node_rpmmpmEndArea_checked :
    ppmp_node_rpmmpmEnd.area.check .ppmp ppmp_node_rpmmpmEndInput ppmp_node_rpmmpmEndFacts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rpmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 6)] ppmp_node_rpmmpmEndRecords_eq (by decide +kernel) ppmp_node_rpmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rpmmpmEndArea0_checked, ppmp_node_rpmmpmEndArea1_checked, ppmp_node_rpmmpmEndArea2_checked, ppmp_node_rpmmpmEndArea3_checked, ppmp_node_rpmmpmEndArea4_checked, ppmp_node_rpmmpmEndArea5_checked, ppmp_node_rpmmpmEndArea6_checked, ppmp_node_rpmmpmEndArea7_checked, ppmp_node_rpmmpmEndArea8_checked, ppmp_node_rpmmpmEndArea9_checked, ppmp_node_rpmmpmEndArea10_checked, ppmp_node_rpmmpmEndArea11_checked, ppmp_node_rpmmpmEndArea12_checked, ppmp_node_rpmmpmEndArea13_checked, ppmp_node_rpmmpmEndArea14_checked, ppmp_node_rpmmpmEndArea15_checked, ppmp_node_rpmmpmEndArea16_checked, ppmp_node_rpmmpmEndArea17_checked, ppmp_node_rpmmpmEndArea18_checked, ppmp_node_rpmmpmEndArea19_checked]

theorem ppmp_node_rpmmpmEnd_checked : ppmp_node_rpmmpmEnd.check .ppmp ppmp_node_rpmmpmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rpmmpmEndSigns_checked ppmp_node_rpmmpmEndArea_checked
  rw [← ppmp_node_rpmmpmEndRecords_eq]
  decide +kernel

def ppmp_node_rpmmpm : Branch :=
  .area ppmp_node_rpmmpmEnd

theorem ppmp_node_rpmmpm_checked : ppmp_node_rpmmpm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rpmmpmEnd.check .ppmp ppmp_node_rpmmpmEndInput (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rpmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
