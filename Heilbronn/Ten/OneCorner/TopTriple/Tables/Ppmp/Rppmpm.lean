module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmpmStage0 : Stage :=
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
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (99817897401) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (3, 7, 9) true .box, ((mkRat (64563032287) 200000000000)))], #[⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [21, 2, 16, 6, 35], ⟨areaIndex (1, 2, 4), true, ((mkRat (22787) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 16, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (385893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [22, 2, 16, 8, 36], ⟨areaIndex (0, 4, 8), true, ((mkRat (440343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [43, 46, 25, 8, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (175413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [43, 13, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [48, 16, 27, 45, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (10773) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [24, 12, 25, 10, 40], ⟨areaIndex (0, 7, 8), true, ((mkRat (74557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [47, 4, 16, 11, 35], ⟨areaIndex (1, 3, 8), true, ((mkRat (137161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [25, 4, 16, 50, 35], ⟨areaIndex (1, 7, 8), true, ((mkRat (184713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [47, 17, 27, 51, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (3187) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [25, 17, 27, 52, 37], ⟨areaIndex (7, 8, 9), true, ((mkRat (591) 6250))⟩⟩,
    ⟨.relation (.six 2 4 0 1 3 6), [1, 20, 15, 6, 9, 44, 38], ⟨areaIndex (0, 1, 6), true, ((mkRat (13711) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 53, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (209559) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 54, 43, 56, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (156421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [45, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (822907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [47, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (272969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 8, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 60, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (537543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 49, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (29373) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [48, 57, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (370239) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 54], ⟨areaIndex (4, 7, 8), true, ((mkRat (3507) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [58, 15, 9, 55, 8, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (150647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 56, 60, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (26897) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [35, 27, 56, 60, 59, 63], ⟨areaIndex (3, 8, 9), true, ((mkRat (170691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 56, 60, 50, 64], ⟨areaIndex (7, 8, 9), true, ((mkRat (57533) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [37, 27, 17, 49, 2, 35], ⟨areaIndex (0, 4, 9), false, ((mkRat (13323) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [37, 27, 17, 49, 3, 12, 50], ⟨areaIndex (0, 7, 9), true, ((mkRat (185873) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 65, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (152703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 67, 48, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (379) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 67, 48, 45, 62], ⟨areaIndex (1, 4, 9), true, ((mkRat (22097) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 8, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 8) true .box), ((mkRat (59332811023) 62500000000))⟩, ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (80752424081) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 8), areaIndex (0, 3, 8), (mkRat (1156) 625)⟩, [8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (14051) 25000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (329823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 72, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (269717) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 73, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (59297) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [48, 67, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (384509) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 68], ⟨areaIndex (4, 7, 8), true, ((mkRat (150533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [78, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (205787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [78, 2, 77, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (420963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [80, 76, 79, 8, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (407321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [80, 72, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (28137) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [83, 76, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (253817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [83, 77, 27, 81, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (125167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [83, 56, 27, 75, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (42609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [26, 56, 27, 70, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (31701) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 84, 74, 26, 66], ⟨areaIndex (0, 7, 8), true, ((mkRat (378561) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 86, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (110817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [81, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (787837) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [82, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (602433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [83, 8, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (254851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [83, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (661457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 92, 89], ⟨areaIndex (0, 4, 8), true, ((mkRat (113897) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 85, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (311167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [83, 86, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (44673) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 87], ⟨areaIndex (4, 7, 8), true, ((mkRat (78201) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [90, 15, 9, 71, 8, 81], ⟨areaIndex (3, 4, 6), true, ((mkRat (161493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 89, 92, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (64649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 89, 92, 88, 97], ⟨areaIndex (7, 8, 9), true, ((mkRat (139009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 98, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (1923) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 86, 83, 8, 94], ⟨areaIndex (0, 4, 9), true, ((mkRat (130181) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 86, 83, 81, 95], ⟨areaIndex (1, 4, 9), true, ((mkRat (32091) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 102, 89], ⟨areaIndex (0, 4, 8), true, ((mkRat (143749) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 103, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (78591) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 100], ⟨areaIndex (4, 7, 8), true, ((mkRat (325009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [96, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (224073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [96, 2, 105, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (56397) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [107, 104, 106, 8, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (112243) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [107, 102, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (150549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [110, 104, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (270341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [110, 105, 27, 108, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (13821) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 104, 106, 91, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (6029) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [106, 89, 27, 113, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (35877) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [110, 89, 27, 93, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (27819) 125000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 111, 91, 26, 99], ⟨areaIndex (0, 7, 8), true, ((mkRat (414217) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 115, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (3484) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [108, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (94703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (161021) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (671321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 111, 117], ⟨areaIndex (0, 4, 8), true, ((mkRat (586317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 112, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (32421) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [110, 115, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (466101) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 114], ⟨areaIndex (4, 7, 8), true, ((mkRat (82377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [118, 15, 9, 101, 8, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (85821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 117, 111, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (257443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 117, 111, 116, 124], ⟨areaIndex (7, 8, 9), true, ((mkRat (148929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 125, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (19363) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 115, 110, 8, 121], ⟨areaIndex (0, 4, 9), true, ((mkRat (13649) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 115, 110, 108, 122], ⟨areaIndex (1, 4, 9), true, ((mkRat (17563) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 129, 117], ⟨areaIndex (0, 4, 8), true, ((mkRat (147239) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 130, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (40813) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 127], ⟨areaIndex (4, 7, 8), true, ((mkRat (334929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [123, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (114883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [123, 2, 132, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (468861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [134, 129, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (77527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [136, 131, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (138851) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [136, 132, 27, 135, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (72931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [24, 131, 133, 119, 41], ⟨areaIndex (0, 7, 8), true, ((mkRat (41871) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [133, 117, 27, 139, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (37773) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [136, 117, 27, 120, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (113767) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 137, 119, 26, 126], ⟨areaIndex (0, 7, 8), true, ((mkRat (433777) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 141, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (223679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [135, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (739939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [123, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (661213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [136, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (337913) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 137, 143], ⟨areaIndex (0, 4, 8), true, ((mkRat (594381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 138, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (165931) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [136, 141, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (118897) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 140], ⟨areaIndex (4, 7, 8), true, ((mkRat (84273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [144, 15, 9, 128, 8, 135], ⟨areaIndex (3, 4, 6), true, ((mkRat (177967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 143, 137, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (256839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 143, 137, 142, 150], ⟨areaIndex (7, 8, 9), true, ((mkRat (19239) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 151, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (155567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 141, 136, 8, 147], ⟨areaIndex (0, 4, 9), true, ((mkRat (69751) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 141, 136, 135, 148], ⟨areaIndex (1, 4, 9), true, ((mkRat (36787) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 155, 143], ⟨areaIndex (0, 4, 8), true, ((mkRat (595683) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 156, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (83287) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 153], ⟨areaIndex (4, 7, 8), true, ((mkRat (42489) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (116277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 2, 158, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (478403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [160, 155, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (157277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [162, 157, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (140683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [162, 158, 27, 161, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (18747) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [159, 143, 27, 142, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (154751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [162, 143, 27, 146, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (229939) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 163, 145, 26, 152], ⟨areaIndex (0, 7, 8), true, ((mkRat (442327) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 166, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (112009) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 165, 160, 168, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (115471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [161, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (730397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (6707) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [162, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (678049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 163, 168], ⟨areaIndex (0, 4, 8), true, ((mkRat (37399) 62500))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 164, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (41997) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [162, 169, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (481219) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 165], ⟨areaIndex (4, 7, 8), true, ((mkRat (340751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [170, 15, 9, 154, 8, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (181507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 168, 163, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (64137) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 168, 163, 167, 176], ⟨areaIndex (7, 8, 9), true, ((mkRat (39053) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 177, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (77969) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 169, 162, 8, 173], ⟨areaIndex (0, 4, 9), true, ((mkRat (35253) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 169, 162, 161, 174], ⟨areaIndex (1, 4, 9), true, ((mkRat (30133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 181, 168], ⟨areaIndex (0, 4, 8), true, ((mkRat (299521) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 182, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (67333) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 179], ⟨areaIndex (4, 7, 8), true, ((mkRat (85553) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [175, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (234209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [175, 2, 184, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (483529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [186, 181, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (158479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [188, 183, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (141649) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [188, 184, 27, 187, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (152197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [185, 168, 27, 167, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (156647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [188, 168, 27, 172, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (11559) 50000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 189, 171, 26, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (55871) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 192, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (224193) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 191, 186, 194, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (58303) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [187, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (725271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [175, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (676331) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 189, 194], ⟨areaIndex (0, 4, 8), true, ((mkRat (600491) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 190, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (338197) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [188, 195, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (484691) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 191], ⟨areaIndex (4, 7, 8), true, ((mkRat (342647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [196, 15, 9, 180, 8, 187], ⟨areaIndex (3, 4, 6), true, ((mkRat (183447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 194, 189, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (128199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 194, 189, 193, 201], ⟨areaIndex (7, 8, 9), true, ((mkRat (15743) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 202, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 195, 188, 8, 198], ⟨areaIndex (0, 4, 9), true, ((mkRat (141827) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 195, 188, 187, 199], ⟨areaIndex (1, 4, 9), true, ((mkRat (152573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 206, 194], ⟨areaIndex (0, 4, 8), true, ((mkRat (600847) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 207, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (338573) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 204], ⟨areaIndex (4, 7, 8), true, ((mkRat (34343) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [200, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (23523) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [200, 2, 209, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (486361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [211, 206, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (15917) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [213, 208, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (8887) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [213, 209, 27, 212, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (30687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [210, 194, 27, 193, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (4927) 31250))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 214, 197, 26, 203], ⟨areaIndex (0, 7, 8), true, ((mkRat (224833) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 195, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (1403) 6250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 216, 211, 218, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (234507) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [212, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (722439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [200, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (679803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 214, 218], ⟨areaIndex (0, 4, 8), true, ((mkRat (75233) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 215, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (67887) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [213, 219, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (486677) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 216], ⟨areaIndex (4, 7, 8), true, ((mkRat (21479) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [220, 15, 9, 205, 8, 212], ⟨areaIndex (3, 4, 6), true, ((mkRat (184531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 218, 214, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (256151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 218, 214, 217, 225], ⟨areaIndex (7, 8, 9), true, ((mkRat (79099) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 226, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (31251) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 219, 213, 8, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (56927) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 219, 213, 212, 223], ⟨areaIndex (1, 4, 9), true, ((mkRat (153647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 230, 218], ⟨areaIndex (0, 4, 8), true, ((mkRat (120423) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 231, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (339647) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 228], ⟨areaIndex (4, 7, 8), true, ((mkRat (172099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [224, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (235813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [224, 2, 233, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (487959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [235, 230, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (79789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [237, 232, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (285077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [237, 233, 27, 236, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (4817) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [234, 218, 27, 217, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (79179) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 238, 221, 26, 227], ⟨areaIndex (0, 7, 8), true, ((mkRat (451611) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 219, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (224663) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 240, 235, 242, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (117681) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [236, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (720841) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [224, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (681789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 238, 242], ⟨areaIndex (0, 4, 8), true, ((mkRat (30137) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 239, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (21259) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [237, 243, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (24397) 50000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 240], ⟨areaIndex (4, 7, 8), true, ((mkRat (172179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [244, 15, 9, 229, 8, 236], ⟨areaIndex (3, 4, 6), true, ((mkRat (92573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 242, 238, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (127997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 242, 238, 241, 249], ⟨areaIndex (7, 8, 9), true, ((mkRat (15873) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 250, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (977) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 243, 237, 8, 246], ⟨areaIndex (0, 4, 9), true, ((mkRat (285231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 243, 237, 236, 247], ⟨areaIndex (1, 4, 9), true, ((mkRat (154267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 254, 242], ⟨areaIndex (0, 4, 8), true, ((mkRat (301447) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 255, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (340267) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 252], ⟨areaIndex (4, 7, 8), true, ((mkRat (34473) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [248, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (29523) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [248, 2, 257, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (7639) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [259, 254, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (159831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [261, 256, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (57101) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [261, 257, 27, 260, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (30913) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [258, 242, 27, 241, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (158841) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 262, 245, 26, 251], ⟨areaIndex (0, 7, 8), true, ((mkRat (90553) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 243, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (224783) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 264, 259, 266, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (235947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [260, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (22497) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [248, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (170763) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 262, 266], ⟨areaIndex (0, 4, 8), true, ((mkRat (75411) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 263, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (68113) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [261, 267, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (244389) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 264], ⟨areaIndex (4, 7, 8), true, ((mkRat (344841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [268, 15, 9, 253, 8, 260], ⟨areaIndex (3, 4, 6), true, ((mkRat (46377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [268, 15, 9, 253, 262, 263, 261], ⟨areaIndex (4, 6, 9), true, ((mkRat (172623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [31, 23, 14, 9, 266, 267, 264], ⟨areaIndex (6, 8, 9), true, ((mkRat (183839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [35, 27, 266, 262, 8, 41], ⟨areaIndex (3, 4, 9), false, ((mkRat (255891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 266, 262, 265, 273], ⟨areaIndex (7, 8, 9), true, ((mkRat (4971) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 274, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (78179) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 27, 267, 261, 8, 270], ⟨areaIndex (0, 4, 9), true, ((mkRat (285603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [41, 27, 267, 261, 260, 271], ⟨areaIndex (1, 4, 9), true, ((mkRat (154639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [27, 280, 266], ⟨areaIndex (0, 4, 8), true, ((mkRat (301693) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [27, 281, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (340639) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [18, 20, 274], ⟨areaIndex (2, 3, 4), true, ((mkRat (92877) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 275, 276], ⟨areaIndex (4, 6, 8), true, ((mkRat (224731) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [26, 27, 278], ⟨areaIndex (4, 7, 8), true, ((mkRat (21567) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [32, 34, 10, 282, 8], ⟨areaIndex (0, 7, 8), false, ((mkRat (398553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [272, 10, 24, 8, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (236431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [272, 2, 283, 8, 35], ⟨areaIndex (1, 3, 4), true, ((mkRat (122367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 8⟩), [20, 282, 285, 6, 39], ⟨areaIndex (0, 4, 6), true, ((mkRat (326091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [288, 280, 26, 8, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (79997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [291, 282, 27, 8, 41], ⟨areaIndex (0, 4, 9), true, ((mkRat (285779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [41, 69, 291, 282, 8], ⟨areaIndex (4, 8, 9), false, ((mkRat (94437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [291, 283, 27, 289, 41], ⟨areaIndex (1, 4, 9), true, ((mkRat (77413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [286, 266, 27, 265, 35], ⟨areaIndex (7, 8, 9), true, ((mkRat (159141) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [286, 9, 24, 290, 272, 14, 40], ⟨areaIndex (0, 6, 8), true, ((mkRat (234509) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [286, 9, 265, 274, 282, 23, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (177053) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [10, 27, 24, 292, 269, 26, 277], ⟨areaIndex (0, 7, 8), true, ((mkRat (226753) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 27, 8, 17, 2, 267, 36], ⟨areaIndex (0, 8, 9), true, ((mkRat (112433) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 295, 288, 299, 10, 27, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (236317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [289, 30, 28], ⟨areaIndex (0, 1, 3), false, ((mkRat (179833) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [284, 29, 30], ⟨areaIndex (0, 2, 4), false, ((mkRat (826749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [272, 8, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (68389) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [291, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (340383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 292, 299], ⟨areaIndex (0, 4, 8), true, ((mkRat (120729) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [27, 294, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (170413) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [291, 300, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (489311) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [26, 27, 295], ⟨areaIndex (4, 7, 8), true, ((mkRat (345141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [301, 15, 9, 279, 8, 289], ⟨areaIndex (3, 4, 6), true, ((mkRat (18573) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [32, 297, 296, 9, 2, 289, 306], ⟨areaIndex (1, 4, 6), true, ((mkRat (13451) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 27, 299, 292, 10, 288, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (39723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [35, 27, 299, 292, 298, 308], ⟨areaIndex (7, 8, 9), true, ((mkRat (159291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [38, 309, 20, 18, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (156381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [41, 27, 300, 291, 10, 34, 287], ⟨areaIndex (0, 7, 9), false, ((mkRat (46809) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 302 (0, 2, 4) true, [((mkRat (826749) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 10 (0, 3, 7) true, [((mkRat (-279) 1000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 303 (0, 3, 8) true, [((mkRat (-68389) 100000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 301 (0, 1, 3) false, [((mkRat (179833) 250000), []), (-1, [0])]⟩,
    ⟨.endpoint 305 (0, 4, 8) false, [((mkRat (-120729) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 284 (2, 3, 4) true, [((mkRat (157123) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 307 (3, 4, 8) false, [((mkRat (-1489311) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 289 (1, 3, 4) true, [((mkRat (127633) 250000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 308 (4, 7, 8) true, [((mkRat (-345141) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 306 (1, 4, 8) false, [((mkRat (-170413) 500000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 309 (3, 4, 6) true, [((mkRat (81427) 100000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 310 (1, 4, 6) false, [((mkRat (-13451) 62500), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 23 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 285 (4, 6, 8) true, [((mkRat (-224731) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 313 (0, 1, 6) false, [((mkRat (-156381) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 311 (3, 7, 9) true, [((mkRat (-39723) 250000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 293 (4, 8, 9) false, [((mkRat (94437) 500000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 291 (3, 4, 9) false, [((mkRat (-579997) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 14 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 299 (0, 8, 9) true, [((mkRat (-112433) 500000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 15 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 17 (1, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 10]), (1, [0, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 7) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2937) 5000), (mkRat (7769) 10000)), ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 308, (mkRat (345141) 1000000)⟩, ⟨.record 305, (mkRat (120729) 200000)⟩, ⟨.record 10, (mkRat (279) 1000)⟩, ⟨.record 40, (mkRat (11500019431) 25000000000)⟩, ⟨.record 8, (mkRat (189421607373) 200000000000)⟩, ⟨.record 34, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 30, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-17413929) 6250000), []), ((mkRat (17413929) 6250000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-17413929) 6250000), [3, 9]), ((mkRat (17413929) 6250000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 9, 0), true, ((mkRat (3049) 10000), (mkRat (3991) 10000), (mkRat (2371) 5000)), ⟨.record 24, (mkRat (93) 1000)⟩, ⟨.record 312, (mkRat (159291) 1000000)⟩, ⟨.record 299, (mkRat (112433) 500000)⟩, ⟨.record 10, (mkRat (279) 1000)⟩, ⟨.record 42, (mkRat (64563032287) 200000000000)⟩, ⟨.record 304, (mkRat (340383) 500000)⟩, ⟨.record 314, (mkRat (46809) 62500)⟩⟩, false, ⟨.record 33, (mkRat (104117748943) 125000000000)⟩⟩, [((mkRat (-104117748943) 125000000000), [2, 8]), ((mkRat (34703881) 25000000), [2, 12]), ((mkRat (34703881) 25000000), [8, 13]), ((mkRat (104117748943) 125000000000), [9]), ((mkRat (-34703881) 25000000), [9, 12]), ((mkRat (-34703881) 25000000), [13])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (826749) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (44999) 125000))⟩,
    ⟨3, 11, true, ((mkRat (183649) 250000))⟩,
    ⟨4, 0, false, ((mkRat (179833) 250000))⟩,
    ⟨5, 10, true, ((mkRat (674289) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (64643) 500000))⟩,
    ⟨7, 1, false, ((mkRat (195127) 250000))⟩,
    ⟨8, 8, true, ((mkRat (884593) 1000000))⟩,
    ⟨8, 9, true, ((mkRat (194881) 500000))⟩,
    ⟨8, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨9, 10, true, ((mkRat (337767) 500000))⟩,
    ⟨9, 11, true, ((mkRat (85421) 100000))⟩,
    ⟨10, 0, false, ((mkRat (125913) 200000))⟩,
    ⟨11, 9, false, ((mkRat (498313) 1000000))⟩,
    ⟨11, 10, true, ((mkRat (69487) 100000))⟩,
    ⟨11, 11, true, ((mkRat (112641) 125000))⟩,
    ⟨12, 0, false, ((mkRat (261583) 500000))⟩,
    ⟨13, 7, false, ((mkRat (902967) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (773) 3125))⟩,
    ⟨15, 7, true, ((mkRat (119153) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (95501) 125000))⟩,
    ⟨17, 7, false, ((mkRat (13867) 40000))⟩,
    ⟨18, 6, true, ((mkRat (9341) 31250))⟩,
    ⟨19, 12, false, ((mkRat (596803) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (432409) 500000))⟩,
    ⟨21, 13, true, ((mkRat (259251) 500000))⟩,
    ⟨22, 12, true, ((mkRat (219649) 500000))⟩,
    ⟨22, 13, true, ((mkRat (702781) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (449003) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (149081) 200000))⟩,
    ⟨24, 6, true, ((mkRat (398147) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (81313) 250000))⟩,
    ⟨25, 10, true, ((mkRat (72787) 100000))⟩,
    ⟨25, 12, false, ((mkRat (267389) 500000))⟩,
    ⟨25, 13, true, ((mkRat (770239) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (314809) 1000000))⟩,
    ⟨27, 13, true, ((mkRat (396913) 500000))⟩,
    ⟨28, 6, true, ((mkRat (406683) 1000000))⟩,
    ⟨29, 7, true, ((mkRat (135389) 1000000))⟩,
    ⟨30, 2, false, ((mkRat (102137) 500000))⟩,
    ⟨30, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨31, 1, true, ((mkRat (411489) 1000000))⟩,
    ⟨31, 9, true, ((mkRat (459849) 1000000))⟩,
    ⟨32, 8, true, ((mkRat (907501) 1000000))⟩,
    ⟨33, 8, true, ((mkRat (91861) 100000))⟩,
    ⟨0, 1, true, ((mkRat (45527) 100000))⟩,
    ⟨0, 2, true, ((mkRat (119153) 1000000))⟩,
    ⟨6, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (177763) 1000000))⟩,
    ⟨34, 1, false, ((mkRat (780299) 1000000))⟩,
    ⟨7, 1, false, ((mkRat (744201) 1000000))⟩,
    ⟨8, 2, false, ((mkRat (31313) 200000))⟩,
    ⟨8, 8, true, ((mkRat (49349) 50000))⟩,
    ⟨8, 9, true, ((mkRat (460901) 1000000))⟩,
    ⟨8, 10, false, ((mkRat (754721) 1000000))⟩,
    ⟨9, 2, false, ((mkRat (151913) 1000000))⟩,
    ⟨9, 3, false, ((mkRat (199221) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (733263) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (977013) 1000000))⟩],
    [((mkRat (410543) 1000000), (mkRat (261583) 500000)), ((mkRat (45527) 100000), (mkRat (744201) 1000000)), ((mkRat (119153) 1000000), (mkRat (151913) 1000000)), ((mkRat (177763) 1000000), (mkRat (199221) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (49349) 50000), 1), ((mkRat (460901) 1000000), (mkRat (498313) 1000000)), ((mkRat (733263) 1000000), (mkRat (754721) 1000000)), ((mkRat (977013) 1000000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]⟩⟩

def ppmp_node_rppmpmEnd : CoordinateLeaf := ⟨ppmp_node_rppmpmStage0, 11⟩

def ppmp_node_rppmpmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rppmpmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmpmStage0SignData1 : List SignStep := (ppmp_node_rppmpmStage0.signs.drop 0).take 8
def ppmp_node_rppmpmStage0Facts1 : List SFact := ppmp_node_rppmpmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmpmStage0Facts0
theorem ppmp_node_rppmpmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts0 ppmp_node_rppmpmStage0SignData1 = some ppmp_node_rppmpmStage0Facts1 := by
  decide +kernel

def ppmp_node_rppmpmStage0SignData2 : List SignStep := (ppmp_node_rppmpmStage0.signs.drop 8).take 8
def ppmp_node_rppmpmStage0Facts2 : List SFact := ppmp_node_rppmpmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmpmStage0Facts1
theorem ppmp_node_rppmpmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts1 ppmp_node_rppmpmStage0SignData2 = some ppmp_node_rppmpmStage0Facts2 := by
  decide +kernel

def ppmp_node_rppmpmStage0SignData3 : List SignStep := (ppmp_node_rppmpmStage0.signs.drop 16).take 6
def ppmp_node_rppmpmStage0Facts3 : List SFact := ppmp_node_rppmpmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmpmStage0Facts2
theorem ppmp_node_rppmpmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts2 ppmp_node_rppmpmStage0SignData3 = some ppmp_node_rppmpmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts0 ppmp_node_rppmpmStage0.signs = some ppmp_node_rppmpmStage0Facts3 := by
  let chunks := ppmp_node_rppmpmStage0SignData1 ++ (ppmp_node_rppmpmStage0SignData2 ++ (ppmp_node_rppmpmStage0SignData3))
  have hSteps : chunks = ppmp_node_rppmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts0 steps = some ppmp_node_rppmpmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rppmpmStage0Signs1_checked (replaySigns_compose ppmp_node_rppmpmStage0Signs2_checked (ppmp_node_rppmpmStage0Signs3_checked)))

theorem ppmp_node_rppmpmStage0Seeds0_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds1_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds2_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds3_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds4_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds5_checked :
    (listSlice ppmp_node_rppmpmStage0.area.seeds (40,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Seeds_checked : ppmp_node_rppmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmpmStage0Seeds0_checked, ppmp_node_rppmpmStage0Seeds1_checked, ppmp_node_rppmpmStage0Seeds2_checked, ppmp_node_rppmpmStage0Seeds3_checked, ppmp_node_rppmpmStage0Seeds4_checked, ppmp_node_rppmpmStage0Seeds5_checked]

def ppmp_node_rppmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨18, true, ((mkRat (99817897401) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨379, false, ((mkRat (64563032287) 200000000000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨124, true, ((mkRat (22787) 125000))⟩,
    ⟨134, true, ((mkRat (385893) 1000000))⟩,
    ⟨48, true, ((mkRat (440343) 1000000))⟩,
    ⟨348, true, ((mkRat (175413) 500000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨149, true, ((mkRat (10773) 100000))⟩,
    ⟨78, true, ((mkRat (74557) 250000))⟩,
    ⟨138, true, ((mkRat (137161) 500000))⟩,
    ⟨178, true, ((mkRat (184713) 1000000))⟩,
    ⟨389, true, ((mkRat (3187) 25000))⟩,
    ⟨789, true, ((mkRat (591) 6250))⟩,
    ⟨16, true, ((mkRat (13711) 100000))⟩,
    ⟨89, true, ((mkRat (209559) 1000000))⟩,
    ⟨389, true, ((mkRat (156421) 1000000))⟩,
    ⟨13, false, ((mkRat (822907) 1000000))⟩,
    ⟨38, true, ((mkRat (272969) 500000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨48, true, ((mkRat (537543) 1000000))⟩,
    ⟨148, true, ((mkRat (29373) 100000))⟩,
    ⟨348, true, ((mkRat (370239) 1000000))⟩,
    ⟨478, true, ((mkRat (3507) 12500))⟩,
    ⟨346, true, ((mkRat (150647) 1000000))⟩,
    ⟨349, false, ((mkRat (26897) 100000))⟩,
    ⟨389, true, ((mkRat (170691) 1000000))⟩,
    ⟨789, true, ((mkRat (57533) 500000))⟩,
    ⟨49, false, ((mkRat (13323) 31250))⟩,
    ⟨79, true, ((mkRat (185873) 500000))⟩,
    ⟨16, true, ((mkRat (152703) 1000000))⟩,
    ⟨49, true, ((mkRat (379) 1600))⟩,
    ⟨149, true, ((mkRat (22097) 200000))⟩,
    ⟨38, true, ((mkRat (14051) 25000))⟩,
    ⟨39, true, ((mkRat (329823) 500000))⟩,
    ⟨48, true, ((mkRat (269717) 500000))⟩,
    ⟨148, true, ((mkRat (59297) 200000))⟩,
    ⟨348, true, ((mkRat (384509) 1000000))⟩,
    ⟨478, true, ((mkRat (150533) 500000))⟩,
    ⟨347, true, ((mkRat (205787) 1000000))⟩,
    ⟨134, true, ((mkRat (420963) 1000000))⟩,
    ⟨348, true, ((mkRat (407321) 1000000))⟩,
    ⟨349, true, ((mkRat (28137) 200000))⟩,
    ⟨49, true, ((mkRat (253817) 1000000))⟩,
    ⟨149, true, ((mkRat (125167) 1000000))⟩,
    ⟨389, true, ((mkRat (42609) 200000))⟩,
    ⟨789, true, ((mkRat (31701) 250000))⟩,
    ⟨78, true, ((mkRat (378561) 1000000))⟩,
    ⟨89, true, ((mkRat (110817) 500000))⟩,
    ⟨13, false, ((mkRat (787837) 1000000))⟩,
    ⟨38, true, ((mkRat (602433) 1000000))⟩,
    ⟨49, true, ((mkRat (254851) 1000000))⟩,
    ⟨39, true, ((mkRat (661457) 1000000))⟩,
    ⟨48, true, ((mkRat (113897) 200000))⟩,
    ⟨148, true, ((mkRat (311167) 1000000))⟩,
    ⟨348, true, ((mkRat (44673) 100000))⟩,
    ⟨478, true, ((mkRat (78201) 250000))⟩,
    ⟨346, true, ((mkRat (161493) 1000000))⟩,
    ⟨349, false, ((mkRat (64649) 250000))⟩,
    ⟨789, true, ((mkRat (139009) 1000000))⟩,
    ⟨16, true, ((mkRat (1923) 12500))⟩,
    ⟨49, true, ((mkRat (130181) 500000))⟩,
    ⟨149, true, ((mkRat (32091) 250000))⟩,
    ⟨48, true, ((mkRat (143749) 250000))⟩,
    ⟨148, true, ((mkRat (78591) 250000))⟩,
    ⟨478, true, ((mkRat (325009) 1000000))⟩,
    ⟨347, true, ((mkRat (224073) 1000000))⟩,
    ⟨134, true, ((mkRat (56397) 125000))⟩,
    ⟨348, true, ((mkRat (112243) 250000))⟩,
    ⟨349, true, ((mkRat (150549) 1000000))⟩,
    ⟨49, true, ((mkRat (270341) 1000000))⟩,
    ⟨149, true, ((mkRat (13821) 100000))⟩,
    ⟨78, true, ((mkRat (6029) 15625))⟩,
    ⟨789, true, ((mkRat (35877) 250000))⟩,
    ⟨389, true, ((mkRat (27819) 125000))⟩,
    ⟨78, true, ((mkRat (414217) 1000000))⟩,
    ⟨89, true, ((mkRat (3484) 15625))⟩,
    ⟨13, false, ((mkRat (94703) 125000))⟩,
    ⟨38, true, ((mkRat (161021) 250000))⟩,
    ⟨39, true, ((mkRat (671321) 1000000))⟩,
    ⟨48, true, ((mkRat (586317) 1000000))⟩,
    ⟨148, true, ((mkRat (32421) 100000))⟩,
    ⟨348, true, ((mkRat (466101) 1000000))⟩,
    ⟨478, true, ((mkRat (82377) 250000))⟩,
    ⟨346, true, ((mkRat (85821) 500000))⟩,
    ⟨349, false, ((mkRat (257443) 1000000))⟩,
    ⟨789, true, ((mkRat (148929) 1000000))⟩,
    ⟨16, true, ((mkRat (19363) 125000))⟩,
    ⟨49, true, ((mkRat (13649) 50000))⟩,
    ⟨149, true, ((mkRat (17563) 125000))⟩,
    ⟨48, true, ((mkRat (147239) 250000))⟩,
    ⟨148, true, ((mkRat (40813) 125000))⟩,
    ⟨478, true, ((mkRat (334929) 1000000))⟩,
    ⟨347, true, ((mkRat (114883) 500000))⟩,
    ⟨134, true, ((mkRat (468861) 1000000))⟩,
    ⟨349, true, ((mkRat (77527) 500000))⟩,
    ⟨49, true, ((mkRat (138851) 500000))⟩,
    ⟨149, true, ((mkRat (72931) 500000))⟩,
    ⟨78, true, ((mkRat (41871) 100000))⟩,
    ⟨789, true, ((mkRat (37773) 250000))⟩,
    ⟨389, true, ((mkRat (113767) 500000))⟩,
    ⟨78, true, ((mkRat (433777) 1000000))⟩,
    ⟨89, true, ((mkRat (223679) 1000000))⟩,
    ⟨13, false, ((mkRat (739939) 1000000))⟩,
    ⟨38, true, ((mkRat (661213) 1000000))⟩,
    ⟨39, true, ((mkRat (337913) 500000))⟩,
    ⟨48, true, ((mkRat (594381) 1000000))⟩,
    ⟨148, true, ((mkRat (165931) 500000))⟩,
    ⟨348, true, ((mkRat (118897) 250000))⟩,
    ⟨478, true, ((mkRat (84273) 250000))⟩,
    ⟨346, true, ((mkRat (177967) 1000000))⟩,
    ⟨349, false, ((mkRat (256839) 1000000))⟩,
    ⟨789, true, ((mkRat (19239) 125000))⟩,
    ⟨16, true, ((mkRat (155567) 1000000))⟩,
    ⟨49, true, ((mkRat (69751) 250000))⟩,
    ⟨149, true, ((mkRat (36787) 250000))⟩,
    ⟨48, true, ((mkRat (595683) 1000000))⟩,
    ⟨148, true, ((mkRat (83287) 250000))⟩,
    ⟨478, true, ((mkRat (42489) 125000))⟩,
    ⟨347, true, ((mkRat (116277) 500000))⟩,
    ⟨134, true, ((mkRat (478403) 1000000))⟩,
    ⟨349, true, ((mkRat (157277) 1000000))⟩,
    ⟨49, true, ((mkRat (140683) 500000))⟩,
    ⟨149, true, ((mkRat (18747) 125000))⟩,
    ⟨789, true, ((mkRat (154751) 1000000))⟩,
    ⟨389, true, ((mkRat (229939) 1000000))⟩,
    ⟨78, true, ((mkRat (442327) 1000000))⟩,
    ⟨89, true, ((mkRat (112009) 500000))⟩,
    ⟨389, true, ((mkRat (115471) 500000))⟩,
    ⟨13, false, ((mkRat (730397) 1000000))⟩,
    ⟨38, true, ((mkRat (6707) 10000))⟩,
    ⟨39, true, ((mkRat (678049) 1000000))⟩,
    ⟨48, true, ((mkRat (37399) 62500))⟩,
    ⟨148, true, ((mkRat (41997) 125000))⟩,
    ⟨348, true, ((mkRat (481219) 1000000))⟩,
    ⟨478, true, ((mkRat (340751) 1000000))⟩,
    ⟨346, true, ((mkRat (181507) 1000000))⟩,
    ⟨349, false, ((mkRat (64137) 250000))⟩,
    ⟨789, true, ((mkRat (39053) 250000))⟩,
    ⟨16, true, ((mkRat (77969) 500000))⟩,
    ⟨49, true, ((mkRat (35253) 125000))⟩,
    ⟨149, true, ((mkRat (30133) 200000))⟩,
    ⟨48, true, ((mkRat (299521) 500000))⟩,
    ⟨148, true, ((mkRat (67333) 200000))⟩,
    ⟨478, true, ((mkRat (85553) 250000))⟩,
    ⟨347, true, ((mkRat (234209) 1000000))⟩,
    ⟨134, true, ((mkRat (483529) 1000000))⟩,
    ⟨349, true, ((mkRat (158479) 1000000))⟩,
    ⟨49, true, ((mkRat (141649) 500000))⟩,
    ⟨149, true, ((mkRat (152197) 1000000))⟩,
    ⟨789, true, ((mkRat (156647) 1000000))⟩,
    ⟨389, true, ((mkRat (11559) 50000))⟩,
    ⟨78, true, ((mkRat (55871) 125000))⟩,
    ⟨89, true, ((mkRat (224193) 1000000))⟩,
    ⟨389, true, ((mkRat (58303) 250000))⟩,
    ⟨13, false, ((mkRat (725271) 1000000))⟩,
    ⟨38, true, ((mkRat (676331) 1000000))⟩,
    ⟨48, true, ((mkRat (600491) 1000000))⟩,
    ⟨148, true, ((mkRat (338197) 1000000))⟩,
    ⟨348, true, ((mkRat (484691) 1000000))⟩,
    ⟨478, true, ((mkRat (342647) 1000000))⟩,
    ⟨346, true, ((mkRat (183447) 1000000))⟩,
    ⟨349, false, ((mkRat (128199) 500000))⟩,
    ⟨789, true, ((mkRat (15743) 100000))⟩,
    ⟨16, true, ((mkRat (156141) 1000000))⟩,
    ⟨49, true, ((mkRat (141827) 500000))⟩,
    ⟨149, true, ((mkRat (152573) 1000000))⟩,
    ⟨48, true, ((mkRat (600847) 1000000))⟩,
    ⟨148, true, ((mkRat (338573) 1000000))⟩,
    ⟨478, true, ((mkRat (34343) 100000))⟩,
    ⟨347, true, ((mkRat (23523) 100000))⟩,
    ⟨134, true, ((mkRat (486361) 1000000))⟩,
    ⟨349, true, ((mkRat (15917) 100000))⟩,
    ⟨49, true, ((mkRat (8887) 31250))⟩,
    ⟨149, true, ((mkRat (30687) 200000))⟩,
    ⟨789, true, ((mkRat (4927) 31250))⟩,
    ⟨78, true, ((mkRat (224833) 500000))⟩,
    ⟨89, true, ((mkRat (1403) 6250))⟩,
    ⟨389, true, ((mkRat (234507) 1000000))⟩,
    ⟨13, false, ((mkRat (722439) 1000000))⟩,
    ⟨38, true, ((mkRat (679803) 1000000))⟩,
    ⟨48, true, ((mkRat (75233) 125000))⟩,
    ⟨148, true, ((mkRat (67887) 200000))⟩,
    ⟨348, true, ((mkRat (486677) 1000000))⟩,
    ⟨478, true, ((mkRat (21479) 62500))⟩,
    ⟨346, true, ((mkRat (184531) 1000000))⟩,
    ⟨349, false, ((mkRat (256151) 1000000))⟩,
    ⟨789, true, ((mkRat (79099) 500000))⟩,
    ⟨16, true, ((mkRat (31251) 200000))⟩,
    ⟨49, true, ((mkRat (56927) 200000))⟩,
    ⟨149, true, ((mkRat (153647) 1000000))⟩,
    ⟨48, true, ((mkRat (120423) 200000))⟩,
    ⟨148, true, ((mkRat (339647) 1000000))⟩,
    ⟨478, true, ((mkRat (172099) 500000))⟩,
    ⟨347, true, ((mkRat (235813) 1000000))⟩,
    ⟨134, true, ((mkRat (487959) 1000000))⟩,
    ⟨349, true, ((mkRat (79789) 500000))⟩,
    ⟨49, true, ((mkRat (285077) 1000000))⟩,
    ⟨149, true, ((mkRat (4817) 31250))⟩,
    ⟨789, true, ((mkRat (79179) 500000))⟩,
    ⟨78, true, ((mkRat (451611) 1000000))⟩,
    ⟨89, true, ((mkRat (224663) 1000000))⟩,
    ⟨389, true, ((mkRat (117681) 500000))⟩,
    ⟨13, false, ((mkRat (720841) 1000000))⟩,
    ⟨38, true, ((mkRat (681789) 1000000))⟩,
    ⟨48, true, ((mkRat (30137) 50000))⟩,
    ⟨148, true, ((mkRat (21259) 62500))⟩,
    ⟨348, true, ((mkRat (24397) 50000))⟩,
    ⟨478, true, ((mkRat (172179) 500000))⟩,
    ⟨346, true, ((mkRat (92573) 500000))⟩,
    ⟨349, false, ((mkRat (127997) 500000))⟩,
    ⟨789, true, ((mkRat (15873) 100000))⟩,
    ⟨16, true, ((mkRat (977) 6250))⟩,
    ⟨49, true, ((mkRat (285231) 1000000))⟩,
    ⟨149, true, ((mkRat (154267) 1000000))⟩,
    ⟨48, true, ((mkRat (301447) 500000))⟩,
    ⟨148, true, ((mkRat (340267) 1000000))⟩,
    ⟨478, true, ((mkRat (34473) 100000))⟩,
    ⟨347, true, ((mkRat (29523) 125000))⟩,
    ⟨134, true, ((mkRat (7639) 15625))⟩,
    ⟨349, true, ((mkRat (159831) 1000000))⟩,
    ⟨49, true, ((mkRat (57101) 200000))⟩,
    ⟨149, true, ((mkRat (30913) 200000))⟩,
    ⟨789, true, ((mkRat (158841) 1000000))⟩,
    ⟨78, true, ((mkRat (90553) 200000))⟩,
    ⟨89, true, ((mkRat (224783) 1000000))⟩,
    ⟨389, true, ((mkRat (235947) 1000000))⟩,
    ⟨13, false, ((mkRat (22497) 31250))⟩,
    ⟨38, true, ((mkRat (170763) 250000))⟩,
    ⟨48, true, ((mkRat (75411) 125000))⟩,
    ⟨148, true, ((mkRat (68113) 200000))⟩,
    ⟨348, true, ((mkRat (244389) 500000))⟩,
    ⟨478, true, ((mkRat (344841) 1000000))⟩,
    ⟨346, true, ((mkRat (46377) 250000))⟩,
    ⟨469, true, ((mkRat (172623) 1000000))⟩,
    ⟨689, true, ((mkRat (183839) 1000000))⟩,
    ⟨349, false, ((mkRat (255891) 1000000))⟩,
    ⟨789, true, ((mkRat (4971) 31250))⟩,
    ⟨16, true, ((mkRat (78179) 500000))⟩,
    ⟨49, true, ((mkRat (285603) 1000000))⟩,
    ⟨149, true, ((mkRat (154639) 1000000))⟩,
    ⟨48, true, ((mkRat (301693) 500000))⟩,
    ⟨148, true, ((mkRat (340639) 1000000))⟩,
    ⟨234, true, ((mkRat (92877) 250000))⟩,
    ⟨468, true, ((mkRat (224731) 500000))⟩,
    ⟨478, true, ((mkRat (21567) 62500))⟩,
    ⟨78, false, ((mkRat (398553) 500000))⟩,
    ⟨347, true, ((mkRat (236431) 1000000))⟩,
    ⟨134, true, ((mkRat (122367) 250000))⟩,
    ⟨46, true, ((mkRat (326091) 1000000))⟩,
    ⟨349, true, ((mkRat (79997) 500000))⟩,
    ⟨49, true, ((mkRat (285779) 1000000))⟩,
    ⟨489, false, ((mkRat (94437) 500000))⟩,
    ⟨149, true, ((mkRat (77413) 500000))⟩,
    ⟨789, true, ((mkRat (159141) 1000000))⟩,
    ⟨68, true, ((mkRat (234509) 1000000))⟩,
    ⟨368, true, ((mkRat (177053) 1000000))⟩,
    ⟨78, true, ((mkRat (226753) 500000))⟩,
    ⟨89, true, ((mkRat (112433) 500000))⟩,
    ⟨389, true, ((mkRat (236317) 1000000))⟩,
    ⟨13, false, ((mkRat (179833) 250000))⟩,
    ⟨24, false, ((mkRat (826749) 1000000))⟩,
    ⟨38, true, ((mkRat (68389) 100000))⟩,
    ⟨39, true, ((mkRat (340383) 500000))⟩,
    ⟨48, true, ((mkRat (120729) 200000))⟩,
    ⟨148, true, ((mkRat (170413) 500000))⟩,
    ⟨348, true, ((mkRat (489311) 1000000))⟩,
    ⟨478, true, ((mkRat (345141) 1000000))⟩,
    ⟨346, true, ((mkRat (18573) 100000))⟩,
    ⟨146, true, ((mkRat (13451) 62500))⟩,
    ⟨379, true, ((mkRat (39723) 250000))⟩,
    ⟨789, true, ((mkRat (159291) 1000000))⟩,
    ⟨16, true, ((mkRat (156381) 1000000))⟩,
    ⟨79, false, ((mkRat (46809) 62500))⟩]
theorem ppmp_node_rppmpmStage0Records_eq : ppmp_node_rppmpmStage0Records = ppmp_node_rppmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmpmStage0Area0_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area1_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area2_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area3_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area4_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area5_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area6_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area7_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area8_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area9_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area10_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area11_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area12_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area13_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area14_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area15_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area16_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area17_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area18_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area19_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area20_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area21_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area22_checked :
    ppmp_node_rppmpmStage0.area.checkSlice .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records (264,8) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Area_checked :
    ppmp_node_rppmpmStage0.area.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 8)] ppmp_node_rppmpmStage0Records_eq (by decide +kernel) ppmp_node_rppmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmpmStage0Area0_checked, ppmp_node_rppmpmStage0Area1_checked, ppmp_node_rppmpmStage0Area2_checked, ppmp_node_rppmpmStage0Area3_checked, ppmp_node_rppmpmStage0Area4_checked, ppmp_node_rppmpmStage0Area5_checked, ppmp_node_rppmpmStage0Area6_checked, ppmp_node_rppmpmStage0Area7_checked, ppmp_node_rppmpmStage0Area8_checked, ppmp_node_rppmpmStage0Area9_checked, ppmp_node_rppmpmStage0Area10_checked, ppmp_node_rppmpmStage0Area11_checked, ppmp_node_rppmpmStage0Area12_checked, ppmp_node_rppmpmStage0Area13_checked, ppmp_node_rppmpmStage0Area14_checked, ppmp_node_rppmpmStage0Area15_checked, ppmp_node_rppmpmStage0Area16_checked, ppmp_node_rppmpmStage0Area17_checked, ppmp_node_rppmpmStage0Area18_checked, ppmp_node_rppmpmStage0Area19_checked, ppmp_node_rppmpmStage0Area20_checked, ppmp_node_rppmpmStage0Area21_checked, ppmp_node_rppmpmStage0Area22_checked]

theorem ppmp_node_rppmpmStage0Factors0_checked :
    (listSlice ppmp_node_rppmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Factors1_checked :
    (listSlice ppmp_node_rppmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Factors2_checked :
    (listSlice ppmp_node_rppmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Factors3_checked :
    (listSlice ppmp_node_rppmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Factors4_checked :
    (listSlice ppmp_node_rppmpmStage0.coordinate.factors (32,3)).all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Factors_checked : ppmp_node_rppmpmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmpmStage0Factors0_checked, ppmp_node_rppmpmStage0Factors1_checked, ppmp_node_rppmpmStage0Factors2_checked, ppmp_node_rppmpmStage0Factors3_checked, ppmp_node_rppmpmStage0Factors4_checked]

def ppmp_node_rppmpmStage0CutData1 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rppmpmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (826749) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (183649) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmpmStage0Cut1_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0CutData1 = some ppmp_node_rppmpmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData2 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rppmpmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (179833) 250000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (44999) 125000), (mkRat (613113) 1000000)), ((mkRat (674289) 1000000), (mkRat (817307) 1000000)), ((mkRat (183649) 250000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmpmStage0Cut2_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox1 ppmp_node_rppmpmStage0CutData2 = some ppmp_node_rppmpmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData3 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rppmpmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (179833) 250000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (613113) 1000000)), ((mkRat (337767) 500000), (mkRat (408623) 500000)), ((mkRat (85421) 100000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmpmStage0Cut3_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox2 ppmp_node_rppmpmStage0CutData3 = some ppmp_node_rppmpmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData4 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rppmpmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (69487) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmpmStage0Cut4_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox3 ppmp_node_rppmpmStage0CutData4 = some ppmp_node_rppmpmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData5 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rppmpmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (773) 3125), (mkRat (95501) 125000)), ((mkRat (119153) 1000000), (mkRat (13867) 40000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (69487) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmpmStage0Cut5_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox4 ppmp_node_rppmpmStage0CutData5 = some ppmp_node_rppmpmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData6 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rppmpmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (9341) 31250), (mkRat (95501) 125000)), ((mkRat (119153) 1000000), (mkRat (13867) 40000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (69487) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (219649) 500000), (mkRat (596803) 1000000)), ((mkRat (259251) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut6_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox5 ppmp_node_rppmpmStage0CutData6 = some ppmp_node_rppmpmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData7 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rppmpmStage0CutBox7 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (398147) 1000000), (mkRat (95501) 125000)), ((mkRat (119153) 1000000), (mkRat (81313) 250000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (69487) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (596803) 1000000)), ((mkRat (149081) 200000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut7_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox6 ppmp_node_rppmpmStage0CutData7 = some ppmp_node_rppmpmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData8 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rppmpmStage0CutBox8 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (99601) 250000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (64643) 500000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (398147) 1000000), (mkRat (95501) 125000)), ((mkRat (119153) 1000000), (mkRat (314809) 1000000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (72787) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut8_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox7 ppmp_node_rppmpmStage0CutData8 = some ppmp_node_rppmpmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData9 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rppmpmStage0CutBox9 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (411489) 1000000), (mkRat (195127) 250000)), ((mkRat (104233) 1000000), (mkRat (102137) 500000)), ((mkRat (64643) 500000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (884593) 1000000), 1), ((mkRat (194881) 500000), (mkRat (498313) 1000000)), ((mkRat (72787) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut9_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox8 ppmp_node_rppmpmStage0CutData9 = some ppmp_node_rppmpmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData10 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rppmpmStage0CutBox10 : Box := [((mkRat (410441) 1000000), (mkRat (261583) 500000)), ((mkRat (45527) 100000), (mkRat (195127) 250000)), ((mkRat (119153) 1000000), (mkRat (102137) 500000)), ((mkRat (64643) 500000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (91861) 100000), 1), ((mkRat (459849) 1000000), (mkRat (498313) 1000000)), ((mkRat (72787) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut10_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox9 ppmp_node_rppmpmStage0CutData10 = some ppmp_node_rppmpmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData11 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rppmpmStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (261583) 500000)), ((mkRat (45527) 100000), (mkRat (744201) 1000000)), ((mkRat (119153) 1000000), (mkRat (31313) 200000)), ((mkRat (177763) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (91861) 100000), 1), ((mkRat (459849) 1000000), (mkRat (498313) 1000000)), ((mkRat (72787) 100000), (mkRat (408623) 500000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut11_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox10 ppmp_node_rppmpmStage0CutData11 = some ppmp_node_rppmpmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData12 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rppmpmStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (261583) 500000)), ((mkRat (45527) 100000), (mkRat (744201) 1000000)), ((mkRat (119153) 1000000), (mkRat (151913) 1000000)), ((mkRat (177763) 1000000), (mkRat (199221) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (49349) 50000), 1), ((mkRat (460901) 1000000), (mkRat (498313) 1000000)), ((mkRat (72787) 100000), (mkRat (754721) 1000000)), ((mkRat (112641) 125000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut12_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox11 ppmp_node_rppmpmStage0CutData12 = some ppmp_node_rppmpmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rppmpmStage0CutData13 : List Cut := (ppmp_node_rppmpmStage0.coordinate.updates.drop 60).take 2
def ppmp_node_rppmpmStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (261583) 500000)), ((mkRat (45527) 100000), (mkRat (744201) 1000000)), ((mkRat (119153) 1000000), (mkRat (151913) 1000000)), ((mkRat (177763) 1000000), (mkRat (199221) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (406683) 1000000), (mkRat (95501) 125000)), ((mkRat (135389) 1000000), (mkRat (314809) 1000000)), ((mkRat (49349) 50000), 1), ((mkRat (460901) 1000000), (mkRat (498313) 1000000)), ((mkRat (733263) 1000000), (mkRat (754721) 1000000)), ((mkRat (977013) 1000000), 1), ((mkRat (449003) 1000000), (mkRat (267389) 500000)), ((mkRat (396913) 500000), (mkRat (432409) 500000))]
theorem ppmp_node_rppmpmStage0Cut13_checked : fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0CutBox12 ppmp_node_rppmpmStage0CutData13 = some ppmp_node_rppmpmStage0CutBox13 := by
  decide +kernel

theorem ppmp_node_rppmpmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0.coordinate.updates = some ppmp_node_rppmpmStage0.coordinate.final := by
  let chunks := ppmp_node_rppmpmStage0CutData1 ++ (ppmp_node_rppmpmStage0CutData2 ++ (ppmp_node_rppmpmStage0CutData3 ++ (ppmp_node_rppmpmStage0CutData4 ++ (ppmp_node_rppmpmStage0CutData5 ++ (ppmp_node_rppmpmStage0CutData6 ++ (ppmp_node_rppmpmStage0CutData7 ++ (ppmp_node_rppmpmStage0CutData8 ++ (ppmp_node_rppmpmStage0CutData9 ++ (ppmp_node_rppmpmStage0CutData10 ++ (ppmp_node_rppmpmStage0CutData11 ++ (ppmp_node_rppmpmStage0CutData12 ++ (ppmp_node_rppmpmStage0CutData13))))))))))))
  have hUpdates : chunks = ppmp_node_rppmpmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppmpmStage0CutBox13 = ppmp_node_rppmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0Input updates = some ppmp_node_rppmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppmpmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rppmpmStage0Cut12_checked (ppmp_node_rppmpmStage0Cut13_checked))))))))))))))

theorem ppmp_node_rppmpmStage0Coordinate_checked :
    ppmp_node_rppmpmStage0.coordinate.check .ppmp ppmp_node_rppmpmStage0Input ppmp_node_rppmpmStage0Facts3 ppmp_node_rppmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppmpmStage0Factors_checked ppmp_node_rppmpmStage0Cuts_checked

theorem ppmp_node_rppmpmStage0_checked : ppmp_node_rppmpmStage0.check .ppmp ppmp_node_rppmpmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppmpmStage0Signs_checked ppmp_node_rppmpmStage0Area_checked (ppmp_node_rppmpmStage0Records_eq ▸ ppmp_node_rppmpmStage0Coordinate_checked)

theorem ppmp_node_rppmpmEnd_checked : ppmp_node_rppmpmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rppmpmStage0_checked
  decide +kernel

def ppmp_node_rppmpm : Branch :=
  .coordinateEnd ppmp_node_rppmpmEnd

theorem ppmp_node_rppmpm_checked : ppmp_node_rppmpm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rppmpmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rppmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
