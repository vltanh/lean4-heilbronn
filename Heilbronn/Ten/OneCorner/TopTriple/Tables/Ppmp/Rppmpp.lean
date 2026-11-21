module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rppmpp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rppmppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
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
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (318872542563) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (99817897401) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (547038425103) 1000000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (892231) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (309533927021) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (215371053337) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (82358502983) 250000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (721139) 1000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (1, 2, 4) 6), [41, 23, 17], ⟨areaIndex (1, 4, 6), false, ((mkRat (108267) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [46, 29, 20], ⟨areaIndex (1, 4, 9), false, ((mkRat (13503) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 7⟩), [9, 3, 1, 14, 36], ⟨areaIndex (0, 1, 6), true, ((mkRat (127439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 14, 9, 12, 36], ⟨areaIndex (0, 4, 6), true, ((mkRat (11081) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 11, 25, 5, 36], ⟨areaIndex (2, 3, 8), true, ((mkRat (20319) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 10, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (87389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 19, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (385893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 19, 8, 43], ⟨areaIndex (0, 4, 8), true, ((mkRat (440343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [57, 59, 27, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (175413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [57, 13, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (60409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [61, 19, 29, 58, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (10773) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [22, 12, 57, 7, 36], ⟨areaIndex (2, 4, 7), true, ((mkRat (203143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 12, 27, 10, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (74557) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [22, 27, 63, 25, 50], ⟨areaIndex (2, 7, 8), true, ((mkRat (24369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [60, 4, 19, 11, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (137161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [27, 4, 19, 64, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (184713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 9⟩), [60, 20, 29, 66, 46], ⟨areaIndex (3, 8, 9), true, ((mkRat (3187) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 4, 7, 9⟩), [27, 20, 29, 67, 46], ⟨areaIndex (7, 8, 9), true, ((mkRat (591) 6250))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [27, 9, 25, 55, 60, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (183341) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [16, 14, 23, 3, 17, 12, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (52531) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [58, 64, 60, 3, 19, 10, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (78347) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [57, 6, 12, 21, 10, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (102573) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [60, 17, 19, 21, 72, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (133107) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 65, 60, 7, 59, 22, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (243491) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 1 2 4 6), [23, 72, 71, 56, 17, 60, 41], ⟨areaIndex (3, 6, 8), true, ((mkRat (26853) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 26, 58, 70, 2, 76, 35], ⟨areaIndex (1, 6, 8), true, ((mkRat (199731) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 68, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (209559) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 69, 57, 78, 10, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (156421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [60, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (272969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [61, 8, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (29373) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 81, 78], ⟨areaIndex (0, 4, 8), true, ((mkRat (537543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 71], ⟨areaIndex (1, 2, 4), true, ((mkRat (99031) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [74, 17, 77], ⟨areaIndex (1, 2, 8), true, ((mkRat (212919) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 62, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (29373) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [61, 79, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (370239) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 69], ⟨areaIndex (4, 7, 8), true, ((mkRat (3507) 12500))⟩⟩,
    ⟨.relation (.anchorQuad true), [83], ⟨areaIndex (2, 3, 4), false, ((mkRat (150969) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [32, 23, 55, 6, 10, 22, 57], ⟨areaIndex (3, 6, 7), true, ((mkRat (120911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [32, 23, 55, 6, 80, 56, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (175911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 73, 14, 6, 4, 84, 67], ⟨areaIndex (1, 6, 8), true, ((mkRat (228503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 89, 14, 9, 31, 48], ⟨areaIndex (2, 3, 6), false, ((mkRat (15271) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 4, 8, true⟩, [36, 89, 14, 9, 82, 86, 87], ⟨areaIndex (4, 6, 8), true, ((mkRat (354619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 78, 81, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (26897) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [40, 29, 78, 81, 80, 86], ⟨areaIndex (3, 8, 9), true, ((mkRat (170691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 78, 81, 64, 87], ⟨areaIndex (7, 8, 9), true, ((mkRat (57533) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 4, false⟩, [46, 29, 20, 62, 2, 40], ⟨areaIndex (0, 4, 9), false, ((mkRat (13323) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 0, 7, false⟩, [46, 29, 20, 62, 3, 12, 64], ⟨areaIndex (0, 7, 9), true, ((mkRat (185873) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 4, false⟩, [46, 29, 20, 62, 83, 49], ⟨areaIndex (2, 4, 9), false, ((mkRat (346251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 95, 61, 8, 82], ⟨areaIndex (0, 4, 9), true, ((mkRat (379) 1600))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 95, 61, 58, 85], ⟨areaIndex (1, 4, 9), true, ((mkRat (22097) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 8, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (66) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 8) true .box), ((mkRat (59332811023) 62500000000))⟩, ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 8) false .box), ((mkRat (80752424081) 125000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 8), areaIndex (0, 3, 8), (mkRat (1156) 625)⟩, [8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (14051) 25000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [8, 36], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 3, 7, 9, 4), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 3, 7) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 7, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 3, 9) true .box), ((mkRat (104117748943) 125000000000))⟩, ⟨.seed (.floor (0, 4, 9) false), ((mkRat (16835285477) 100000000000))⟩, ⟨.seed (.cap (3, 4, 9) false .box), ((mkRat (3308914153) 6250000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 4, 9), areaIndex (0, 3, 9), (mkRat (1404662045321) 1000000000000)⟩, [8, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (329823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [89, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (306911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 100, 78], ⟨areaIndex (0, 4, 8), true, ((mkRat (269717) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [74, 17, 91], ⟨areaIndex (1, 2, 8), true, ((mkRat (45461) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 101, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (59297) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [61, 95, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (384509) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 96], ⟨areaIndex (4, 7, 8), true, ((mkRat (150533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [102, 2, 106, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (276407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 14, 9, 103, 36], ⟨areaIndex (0, 4, 6), true, ((mkRat (283403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [22, 8, 57, 5, 36], ⟨areaIndex (2, 3, 4), true, ((mkRat (24507) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [88, 36, 57, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (322151) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [109, 105, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (54273) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [109, 2, 108, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (420963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [115, 106, 110, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (413591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [115, 100, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (71719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [118, 106, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (64029) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [118, 108, 29, 116, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (12643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [25, 103, 110, 105, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (337257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [22, 110, 75, 25, 50], ⟨areaIndex (2, 7, 8), true, ((mkRat (22019) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [110, 111, 108, 121, 40], ⟨areaIndex (1, 7, 8), true, ((mkRat (243629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [118, 78, 29, 104, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (107199) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [28, 78, 29, 98, 97], ⟨areaIndex (7, 8, 9), true, ((mkRat (31701) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [110, 9, 25, 112, 117, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (201781) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [83, 14, 23, 3, 17, 103, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (2953) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [83, 14, 23, 3, 17, 103, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (74603) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 7), [115, 0, 103, 15, 105, 83, 35], ⟨areaIndex (1, 2, 7), true, ((mkRat (348771) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [115, 54, 103, 18, 105, 127, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (164557) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 123, 115, 111, 105, 108, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (392507) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 92, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (2761) 25000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [115, 132, 103, 21, 105, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (58211) 500000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [117, 17, 108, 21, 131, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (155597) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 122, 117, 128, 106, 22, 37], ⟨areaIndex (2, 4, 7), true, ((mkRat (292691) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [105, 29, 25, 119, 102, 28, 94], ⟨areaIndex (0, 7, 8), true, ((mkRat (389007) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [129, 29, 122, 120, 107, 28, 99], ⟨areaIndex (1, 7, 8), true, ((mkRat (255981) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [129, 29, 122, 120, 107, 28, 47], ⟨areaIndex (2, 4, 9), true, ((mkRat (32023) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 93, 116, 126, 2, 90, 35], ⟨areaIndex (1, 6, 8), true, ((mkRat (9973) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 124, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (8873) 40000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [15, 29, 113, 20, 83, 124, 43], ⟨areaIndex (2, 8, 9), true, ((mkRat (195913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (608703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [118, 8, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (64401) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [118, 8, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (66421) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 143, 140], ⟨areaIndex (0, 4, 8), true, ((mkRat (572429) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 127], ⟨areaIndex (1, 2, 4), true, ((mkRat (2639) 6250))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [133, 17, 130], ⟨areaIndex (1, 2, 7), true, ((mkRat (373979) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [134, 17, 139], ⟨areaIndex (1, 2, 8), true, ((mkRat (248961) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 120, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (31243) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [138, 141, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (83401) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [118, 124, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (112709) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 125], ⟨areaIndex (4, 7, 8), true, ((mkRat (78201) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [146], ⟨areaIndex (2, 3, 4), false, ((mkRat (3611) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [32, 23, 112, 132, 105, 22, 115], ⟨areaIndex (3, 6, 7), true, ((mkRat (4083) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 133, 14, 132, 111, 148, 137], ⟨areaIndex (1, 6, 8), true, ((mkRat (301459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 154, 14, 9, 31, 114], ⟨areaIndex (2, 3, 6), false, ((mkRat (47579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 140, 143, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (4038) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 140, 143, 136, 152], ⟨areaIndex (7, 8, 9), true, ((mkRat (7019) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 4, false⟩, [46, 29, 20, 120, 146, 49], ⟨areaIndex (2, 4, 9), false, ((mkRat (13637) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 124, 118, 8, 145], ⟨areaIndex (0, 4, 9), true, ((mkRat (131721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 124, 118, 116, 149], ⟨areaIndex (1, 4, 9), true, ((mkRat (129971) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [154, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (19791) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 160, 140], ⟨areaIndex (0, 4, 8), true, ((mkRat (578267) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [134, 17, 155], ⟨areaIndex (1, 2, 8), true, ((mkRat (68757) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 161, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (315971) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 158], ⟨areaIndex (4, 7, 8), true, ((mkRat (16319) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [142, 2, 163, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (37111) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [153, 36, 115, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (303321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [22, 142, 25, 5, 36], ⟨areaIndex (2, 3, 8), true, ((mkRat (61313) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [151, 162, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (243163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [169, 116, 151, 15, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (211223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [171, 25, 22, 151, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (2677) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [151, 2, 165, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (113427) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [170, 163, 166, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (462411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [170, 163, 166, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (139231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [170, 160, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (15643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [176, 163, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (17273) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [176, 165, 29, 173, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (5673) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 8⟩), [22, 166, 135, 25, 50], ⟨areaIndex (2, 7, 8), true, ((mkRat (125159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [25, 163, 166, 142, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (390773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [166, 140, 29, 180, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (144603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [179, 165, 166, 164, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (75947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 7⟩), [172, 166, 150, 25, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (63827) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [176, 140, 29, 144, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (5657) 25000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [166, 9, 25, 112, 174, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (216769) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [146, 14, 23, 3, 17, 175, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (30543) 125000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 182, 170, 167, 162, 165, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (59117) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 156, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (56289) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [170, 188, 175, 21, 162, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (30699) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [174, 17, 165, 21, 187, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (176587) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [162, 29, 25, 177, 142, 28, 157], ⟨areaIndex (0, 7, 8), true, ((mkRat (54057) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 172, 178, 164, 176, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (155943) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [147, 29, 183, 178, 164, 28, 159], ⟨areaIndex (1, 7, 8), true, ((mkRat (305169) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 192, 172, 28, 157], ⟨areaIndex (2, 7, 8), true, ((mkRat (17219) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 184, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (111751) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 181, 170, 195, 162, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (9079) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [174, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (657523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [176, 8, 97], ⟨areaIndex (0, 3, 9), true, ((mkRat (338601) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 177, 195], ⟨areaIndex (0, 4, 8), true, ((mkRat (59287) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 186], ⟨areaIndex (1, 2, 4), true, ((mkRat (53793) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [190, 17, 155], ⟨areaIndex (1, 2, 8), true, ((mkRat (285523) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 178, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (13113) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [176, 196, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (95281) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 181], ⟨areaIndex (4, 7, 8), true, ((mkRat (330603) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [200], ⟨areaIndex (2, 3, 4), false, ((mkRat (71207) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 189, 14, 188, 167, 201, 193], ⟨areaIndex (1, 6, 8), true, ((mkRat (863) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 190, 185, 188, 162, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (27453) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 207, 14, 9, 8, 175], ⟨areaIndex (0, 4, 6), true, ((mkRat (287169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 207, 14, 9, 31, 168], ⟨areaIndex (2, 3, 6), false, ((mkRat (225799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 195, 177, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (256991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 195, 177, 191, 204], ⟨areaIndex (7, 8, 9), true, ((mkRat (151741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 196, 176, 8, 199], ⟨areaIndex (0, 4, 9), true, ((mkRat (8747) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 196, 176, 173, 202], ⟨areaIndex (1, 4, 9), true, ((mkRat (18087) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [207, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (64653) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 212, 195], ⟨areaIndex (0, 4, 8), true, ((mkRat (298203) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [190, 17, 206], ⟨areaIndex (1, 2, 8), true, ((mkRat (614787) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 213, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (41337) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 211], ⟨areaIndex (4, 7, 8), true, ((mkRat (337741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [214, 2, 175, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (318941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [197, 2, 215, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (308993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [205, 36, 170, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (18513) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [203, 214, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (7969) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [172, 173, 203, 15, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (1441) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [223, 25, 22, 203, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (142929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [203, 2, 217, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (95083) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [222, 215, 218, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (242637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [222, 215, 218, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (365287) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [222, 212, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (32791) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [228, 215, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (287707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [228, 217, 29, 225, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (9523) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [218, 195, 29, 191, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (76931) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [194, 217, 218, 216, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (351101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [228, 195, 29, 198, 97], ⟨areaIndex (3, 8, 9), true, ((mkRat (116837) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [218, 9, 25, 208, 226, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (224449) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [200, 14, 23, 219, 17, 227, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (50317) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 232, 222, 220, 214, 217, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (532841) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 209, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (23319) 200000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [222, 237, 227, 21, 214, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (16129) 125000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [226, 17, 217, 21, 236, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (38069) 200000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [214, 29, 25, 229, 197, 28, 210], ⟨areaIndex (0, 7, 8), true, ((mkRat (459043) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 224, 230, 216, 228, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (35367) 200000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 241, 224, 28, 210], ⟨areaIndex (2, 7, 8), true, ((mkRat (149371) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 233, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (44909) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 231, 222, 243, 214, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (239619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [226, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (340193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 229, 243], ⟨areaIndex (0, 4, 8), true, ((mkRat (151313) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 235], ⟨areaIndex (1, 2, 4), true, ((mkRat (87517) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [239, 17, 206], ⟨areaIndex (1, 2, 8), true, ((mkRat (125709) 200000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 230, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (5287) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [228, 244, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (248287) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 231], ⟨areaIndex (4, 7, 8), true, ((mkRat (169931) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [247], ⟨areaIndex (2, 3, 4), false, ((mkRat (112483) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 238, 14, 237, 220, 248, 232], ⟨areaIndex (1, 6, 8), true, ((mkRat (372293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 239, 234, 237, 214, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (142123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 254, 14, 9, 8, 227], ⟨areaIndex (0, 4, 6), true, ((mkRat (4581) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 254, 14, 9, 31, 221], ⟨areaIndex (2, 3, 6), false, ((mkRat (220961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 243, 229, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (51219) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 243, 229, 240, 251], ⟨areaIndex (7, 8, 9), true, ((mkRat (39563) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 244, 228, 8, 246], ⟨areaIndex (0, 4, 9), true, ((mkRat (9061) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 244, 228, 225, 249], ⟨areaIndex (1, 4, 9), true, ((mkRat (30863) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [254, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (328123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 259, 243], ⟨areaIndex (0, 4, 8), true, ((mkRat (607497) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [239, 17, 253], ⟨areaIndex (1, 2, 8), true, ((mkRat (327819) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 260, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (68063) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 258], ⟨areaIndex (4, 7, 8), true, ((mkRat (86063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [261, 2, 227, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [245, 2, 262, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (315739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [252, 36, 222, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (9093) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [250, 261, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (264417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [224, 225, 250, 15, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (245859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [270, 25, 22, 250, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (1501) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [250, 2, 264, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (19601) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [269, 262, 265, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (500399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [269, 262, 265, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (376673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [269, 259, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (84697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [275, 262, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (295637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [275, 264, 29, 272, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (159777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [265, 243, 29, 240, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (159563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [242, 264, 265, 263, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (383473) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [265, 9, 25, 255, 273, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (5751) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [247, 14, 23, 266, 17, 274, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (25919) 100000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 279, 269, 267, 261, 264, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (287043) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 256, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (118201) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [269, 283, 274, 21, 261, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (33291) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [273, 17, 264, 21, 282, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (99829) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [261, 29, 25, 276, 245, 28, 257], ⟨areaIndex (0, 7, 8), true, ((mkRat (118399) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 271, 277, 263, 275, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (599) 3125))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 287, 271, 28, 257], ⟨areaIndex (2, 7, 8), true, ((mkRat (2467) 15625))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 244, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (28173) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 278, 269, 289, 261, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (62009) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [273, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (695511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 276, 289], ⟨areaIndex (0, 4, 8), true, ((mkRat (614021) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 281], ⟨areaIndex (1, 2, 4), true, ((mkRat (44519) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [285, 17, 253], ⟨areaIndex (1, 2, 8), true, ((mkRat (664951) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 277, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (345777) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [275, 290, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (51043) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 278], ⟨areaIndex (4, 7, 8), true, ((mkRat (345563) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [293], ⟨areaIndex (2, 3, 4), false, ((mkRat (55481) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 284, 14, 283, 267, 294, 279], ⟨areaIndex (1, 6, 8), true, ((mkRat (194871) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 285, 280, 283, 261, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (72807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 300, 14, 9, 8, 274], ⟨areaIndex (0, 4, 6), true, ((mkRat (74291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 300, 14, 9, 31, 268], ⟨areaIndex (2, 3, 6), false, ((mkRat (108749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 289, 276, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (2043) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 289, 276, 286, 297], ⟨areaIndex (7, 8, 9), true, ((mkRat (8107) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 290, 275, 8, 292], ⟨areaIndex (0, 4, 9), true, ((mkRat (297347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 290, 275, 272, 295], ⟨areaIndex (1, 4, 9), true, ((mkRat (16121) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [300, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (165807) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 305, 289], ⟨areaIndex (0, 4, 8), true, ((mkRat (615731) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [285, 17, 299], ⟨areaIndex (1, 2, 8), true, ((mkRat (853) 1250))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 306, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (34721) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 304], ⟨areaIndex (4, 7, 8), true, ((mkRat (17407) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [307, 2, 274, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (343433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [291, 2, 308, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (320573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [298, 36, 269, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (285779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [296, 307, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (271083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [271, 272, 296, 15, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (64283) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 282, 25, 15, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (31177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [296, 2, 310, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (250211) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [315, 308, 311, 8, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (127661) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [315, 308, 311, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (76877) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [315, 305, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (173443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [321, 308, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (60331) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [321, 310, 29, 318, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (82629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [311, 289, 29, 286, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (5091) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [288, 310, 311, 309, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (405457) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [311, 9, 25, 301, 319, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (116851) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [293, 14, 23, 312, 17, 320, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (132383) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 325, 315, 313, 307, 310, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (301289) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 302, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (119351) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 4 7), [315, 329, 320, 21, 307, 23, 35], ⟨areaIndex (2, 6, 7), true, ((mkRat (34013) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [319, 17, 310, 21, 328, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (206097) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [307, 29, 25, 322, 291, 28, 303], ⟨areaIndex (0, 7, 8), true, ((mkRat (241951) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 317, 323, 309, 321, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (40497) 200000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 333, 317, 28, 303], ⟨areaIndex (2, 7, 8), true, ((mkRat (263) 1600))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 290, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (56643) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 324, 315, 335, 307, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (253507) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [15, 29, 316, 20, 293, 336, 43], ⟨areaIndex (2, 8, 9), true, ((mkRat (123457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [319, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (176439) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 322, 335], ⟨areaIndex (0, 4, 8), true, ((mkRat (621227) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 327], ⟨areaIndex (1, 2, 4), true, ((mkRat (225383) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [331, 17, 299], ⟨areaIndex (1, 2, 8), true, ((mkRat (688839) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 323, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (175629) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [333, 337, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (542399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [321, 336, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (10399) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 324], ⟨areaIndex (4, 7, 8), true, ((mkRat (21807) 62500))⟩⟩,
    ⟨.relation (.anchorQuad true), [340], ⟨areaIndex (2, 3, 4), false, ((mkRat (274617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 330, 14, 329, 313, 341, 325], ⟨areaIndex (1, 6, 8), true, ((mkRat (4017) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 331, 326, 329, 307, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (148117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 348, 14, 9, 8, 320], ⟨areaIndex (0, 4, 6), true, ((mkRat (299859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 348, 14, 9, 31, 314], ⟨areaIndex (2, 3, 6), false, ((mkRat (107133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 335, 322, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (127177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 335, 322, 332, 345], ⟨areaIndex (7, 8, 9), true, ((mkRat (164969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [46, 29, 20, 323, 341, 343], ⟨areaIndex (2, 8, 9), true, ((mkRat (10043) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 336, 321, 8, 339], ⟨areaIndex (0, 4, 9), true, ((mkRat (303131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 336, 321, 318, 342], ⟨areaIndex (1, 4, 9), true, ((mkRat (33269) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [348, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (334117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 354, 335], ⟨areaIndex (0, 4, 8), true, ((mkRat (622703) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [331, 17, 347], ⟨areaIndex (1, 2, 8), true, ((mkRat (700797) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 355, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (70469) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [333, 353, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (1708) 3125))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 352], ⟨areaIndex (4, 7, 8), true, ((mkRat (350969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [356, 2, 320, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (175031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [338, 2, 357, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (12977) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [315, 1, 318, 356, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (140631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [346, 36, 315, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (281991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [344, 356, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (13789) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 328, 25, 15, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (161091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [344, 2, 359, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (508067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [366, 357, 361, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (78037) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [366, 354, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (176519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [370, 357, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (76623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [366, 359, 361, 368, 51], ⟨areaIndex (1, 4, 7), true, ((mkRat (85287) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [370, 359, 29, 368, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (33883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [361, 335, 29, 332, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (165589) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [334, 359, 361, 358, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (421381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [360, 20, 29, 358, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (127181) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [361, 9, 25, 349, 344, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (2367) 10000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [340, 14, 23, 362, 17, 369, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (268813) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 375, 366, 363, 356, 359, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (77923) 125000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 350, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (15053) 125000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [366, 17, 372, 21, 364, 23, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (138789) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [344, 17, 359, 21, 379, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (211071) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [356, 29, 25, 371, 338, 28, 351], ⟨areaIndex (0, 7, 8), true, ((mkRat (246137) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 367, 373, 358, 370, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (13167) 62500))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 384, 367, 28, 351], ⟨areaIndex (2, 7, 8), true, ((mkRat (42483) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 336, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (14209) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 374, 366, 386, 356, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (128833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [344, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (357531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 371, 386], ⟨areaIndex (0, 4, 8), true, ((mkRat (156709) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 378], ⟨areaIndex (1, 2, 4), true, ((mkRat (454813) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [382, 17, 347], ⟨areaIndex (1, 2, 8), true, ((mkRat (705771) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 373, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (71083) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [384, 376, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (279017) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [370, 387, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (105437) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 374], ⟨areaIndex (4, 7, 8), true, ((mkRat (351589) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [390], ⟨areaIndex (2, 3, 4), false, ((mkRat (545187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 381, 14, 380, 363, 391, 375], ⟨areaIndex (1, 6, 8), true, ((mkRat (410599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 382, 377, 380, 356, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (150039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 398, 14, 9, 8, 369], ⟨areaIndex (0, 4, 6), true, ((mkRat (150943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 398, 14, 9, 31, 365], ⟨areaIndex (2, 3, 6), false, ((mkRat (26491) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 386, 371, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (253691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 386, 371, 383, 395], ⟨areaIndex (7, 8, 9), true, ((mkRat (41793) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 7, 8, false⟩, [41, 23, 378, 17, 375, 385, 395], ⟨areaIndex (6, 7, 8), true, ((mkRat (46999) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [46, 29, 20, 373, 391, 393], ⟨areaIndex (2, 8, 9), true, ((mkRat (64429) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 387, 370, 8, 389], ⟨areaIndex (0, 4, 9), true, ((mkRat (307621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 387, 370, 368, 392], ⟨areaIndex (1, 4, 9), true, ((mkRat (85127) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [398, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (336039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 405, 386], ⟨areaIndex (0, 4, 8), true, ((mkRat (125593) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [382, 17, 397], ⟨areaIndex (1, 2, 8), true, ((mkRat (71467) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 406, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (178127) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [384, 404, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (140347) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 402], ⟨areaIndex (4, 7, 8), true, ((mkRat (88293) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [407, 2, 369, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (355051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [388, 2, 408, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (327481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [366, 1, 368, 407, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (11471) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [396, 36, 366, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (34907) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [394, 407, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (139697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 379, 25, 15, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (164893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [394, 2, 410, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (102777) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [417, 408, 412, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (789359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [417, 405, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (35787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [421, 408, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (155139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 8⟩), [417, 410, 412, 419, 51], ⟨areaIndex (1, 4, 7), true, ((mkRat (43501) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [421, 410, 29, 419, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (172653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [412, 386, 29, 383, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (167651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [385, 410, 412, 409, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (13561) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [411, 20, 29, 409, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (130107) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [412, 9, 25, 399, 394, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (119509) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [390, 14, 23, 413, 17, 420, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (135939) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 426, 417, 414, 407, 410, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (159939) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 400, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (303) 2500))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [417, 17, 423, 21, 415, 23, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (141287) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [394, 17, 410, 21, 430, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (107477) 500000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 3 8), [15, 412, 418, 423, 409, 417, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (440461) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [407, 29, 25, 422, 388, 28, 401], ⟨areaIndex (0, 7, 8), true, ((mkRat (62383) 125000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 418, 424, 409, 421, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (217047) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 436, 418, 28, 401], ⟨areaIndex (2, 7, 8), true, ((mkRat (174107) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 3 4 8), [8, 403, 394, 14, 408, 398, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (19267) 50000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 387, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (227931) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 425, 417, 439, 407, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (32609) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [394, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (722297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 422, 439], ⟨areaIndex (0, 4, 8), true, ((mkRat (631209) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 429], ⟨areaIndex (1, 2, 4), true, ((mkRat (228939) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [433, 17, 397], ⟨areaIndex (1, 2, 8), true, ((mkRat (718553) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 424, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (358653) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [436, 427, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (570261) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [421, 440, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (532807) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 425], ⟨areaIndex (4, 7, 8), true, ((mkRat (353651) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [443], ⟨areaIndex (2, 3, 4), false, ((mkRat (271061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 432, 14, 431, 414, 444, 426], ⟨areaIndex (1, 6, 8), true, ((mkRat (83511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 433, 428, 431, 407, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (2368) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 451, 14, 9, 8, 420], ⟨areaIndex (0, 4, 6), true, ((mkRat (303457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 451, 14, 9, 31, 416], ⟨areaIndex (2, 3, 6), false, ((mkRat (210241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [40, 29, 439, 422, 8, 51], ⟨areaIndex (3, 4, 9), false, ((mkRat (253187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 439, 422, 435, 448], ⟨areaIndex (7, 8, 9), true, ((mkRat (168911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [46, 29, 20, 424, 444, 446], ⟨areaIndex (2, 8, 9), true, ((mkRat (8213) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 440, 421, 8, 442], ⟨areaIndex (0, 4, 9), true, ((mkRat (311177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 440, 421, 419, 445], ⟨areaIndex (1, 4, 9), true, ((mkRat (86659) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [451, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (21097) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 457, 439], ⟨areaIndex (0, 4, 8), true, ((mkRat (158027) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [433, 17, 450], ⟨areaIndex (1, 2, 8), true, ((mkRat (725509) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 458, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (179659) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [436, 456, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (572863) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 455], ⟨areaIndex (4, 7, 8), true, ((mkRat (354911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [459, 2, 420, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (358919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [441, 2, 460, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (164939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [9, 466, 1, 428, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (67819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [417, 1, 419, 459, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (145517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [449, 36, 417, 5, 8], ⟨areaIndex (2, 3, 7), false, ((mkRat (277179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [447, 459, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (282233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 430, 25, 15, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (33577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [447, 2, 462, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (518439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [470, 460, 464, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (398239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [51, 39, 470, 460, 8], ⟨areaIndex (4, 7, 8), false, ((mkRat (237513) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [470, 457, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (36173) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [475, 460, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (156657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [434, 462, 464, 443, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (111203) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [475, 462, 29, 472, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (175231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [464, 439, 29, 435, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (169293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [437, 462, 464, 461, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (443813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [463, 20, 29, 461, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (52953) 200000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [464, 9, 25, 452, 447, 14, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (30103) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [443, 14, 23, 465, 17, 473, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (137133) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 480, 470, 466, 459, 462, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (163157) 250000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 453, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (761) 6250))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [470, 17, 477, 21, 468, 23, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (17959) 125000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [447, 17, 462, 21, 484, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (217997) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 2 3 8), [15, 464, 471, 477, 461, 470, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (225303) 500000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [459, 29, 25, 476, 441, 28, 454], ⟨areaIndex (0, 7, 8), true, ((mkRat (252193) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 471, 478, 461, 475, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (222153) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 2 3 7 8), [22, 29, 25, 490, 471, 28, 454], ⟨areaIndex (2, 7, 8), true, ((mkRat (44357) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [1, 438, 472, 14, 2, 451, 35], ⟨areaIndex (1, 6, 7), true, ((mkRat (13917) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 440, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (228383) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 479, 470, 493, 459, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (65853) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [472, 35, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (690361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [447, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (727919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 476, 493], ⟨areaIndex (0, 4, 8), true, ((mkRat (634697) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 483], ⟨areaIndex (1, 2, 4), true, ((mkRat (230133) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [486, 17, 492], ⟨areaIndex (1, 2, 7), true, ((mkRat (28709) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [487, 17, 450], ⟨areaIndex (1, 2, 8), true, ((mkRat (91069) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 478, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (361231) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [490, 481, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (289959) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [475, 494, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (537277) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 479], ⟨areaIndex (4, 7, 8), true, ((mkRat (355293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [495, 18, 9, 467, 476, 478, 475], ⟨areaIndex (4, 6, 9), true, ((mkRat (194939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 8, true⟩, [33, 486, 14, 485, 466, 500, 480], ⟨areaIndex (1, 6, 8), true, ((mkRat (211507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 487, 482, 485, 459, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (611) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 4, true⟩, [36, 507, 14, 9, 8, 473], ⟨areaIndex (0, 4, 6), true, ((mkRat (304701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 2, 3, true⟩, [36, 507, 14, 9, 31, 469], ⟨areaIndex (2, 3, 6), false, ((mkRat (208963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [36, 507, 14, 9, 493, 494, 479], ⟨areaIndex (6, 8, 9), true, ((mkRat (202701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [40, 29, 493, 476, 489, 504], ⟨areaIndex (7, 8, 9), true, ((mkRat (170281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 8, false⟩, [46, 29, 20, 478, 500, 502], ⟨areaIndex (2, 8, 9), true, ((mkRat (33353) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [51, 29, 494, 475, 8, 497], ⟨areaIndex (0, 4, 9), true, ((mkRat (314039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, true⟩, [51, 29, 494, 475, 472, 501], ⟨areaIndex (1, 4, 9), true, ((mkRat (87883) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 8, true⟩, [51, 29, 494, 475, 471, 49], ⟨areaIndex (2, 8, 9), false, ((mkRat (391261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [474, 511, 29, 28, 498, 499, 500], ⟨areaIndex (1, 2, 9), true, ((mkRat (512379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [507, 9, 14], ⟨areaIndex (0, 3, 7), true, ((mkRat (271) 800))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 513, 493], ⟨areaIndex (0, 4, 8), true, ((mkRat (317711) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [487, 17, 506], ⟨areaIndex (1, 2, 8), true, ((mkRat (734011) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 9), [29, 514, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (180883) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [490, 512, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (581977) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [29, 505, 510], ⟨areaIndex (4, 6, 8), true, ((mkRat (6133) 12500))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 29, 511], ⟨areaIndex (4, 7, 8), true, ((mkRat (356281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [517, 2, 473, 1, 35], ⟨areaIndex (0, 1, 7), true, ((mkRat (361983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [496, 2, 518, 1, 35], ⟨areaIndex (0, 1, 8), true, ((mkRat (16589) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [470, 1, 472, 517, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (294391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [503, 517, 25, 8, 37], ⟨areaIndex (3, 4, 7), true, ((mkRat (569) 2000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 4, 8⟩), [471, 472, 503, 15, 45], ⟨areaIndex (2, 3, 4), true, ((mkRat (141053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [22, 484, 25, 15, 44], ⟨areaIndex (2, 3, 8), true, ((mkRat (170237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [503, 2, 520, 8, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (20883) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [527, 518, 523, 8, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (160433) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [51, 39, 523, 8, 518], ⟨areaIndex (3, 4, 7), false, ((mkRat (457753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [527, 513, 28, 8, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (45607) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [533, 518, 29, 8, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (315779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [488, 520, 523, 498, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (226723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 8, 9⟩), [533, 520, 29, 530, 51], ⟨areaIndex (1, 4, 9), true, ((mkRat (35463) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [523, 493, 29, 489, 40], ⟨areaIndex (7, 8, 9), true, ((mkRat (170581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 7⟩), [491, 520, 523, 519, 49], ⟨areaIndex (1, 7, 8), true, ((mkRat (7057) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 9⟩), [521, 20, 29, 519, 46], ⟨areaIndex (2, 8, 9), true, ((mkRat (268357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 4, 8⟩), [515, 53, 490, 20, 516], ⟨areaIndex (4, 8, 9), false, ((mkRat (165901) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [523, 9, 25, 508, 503, 14, 532], ⟨areaIndex (0, 6, 8), true, ((mkRat (48689) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [498, 14, 23, 524, 17, 531, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (863) 3125))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [52, 33, 498, 14, 23, 524, 531], ⟨areaIndex (1, 2, 6), false, ((mkRat (50001) 250000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 538, 527, 525, 517, 520, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (331439) 500000))⟩⟩,
    ⟨.relation (.six 2 6 0 1 3 4), [1, 23, 8, 17, 30, 509, 43], ⟨areaIndex (0, 2, 6), true, ((mkRat (24437) 200000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 7), [527, 17, 535, 21, 526, 23, 43], ⟨areaIndex (2, 6, 7), true, ((mkRat (36421) 250000))⟩⟩,
    ⟨.relation (.six 2 6 1 3 4 8), [503, 17, 520, 21, 544, 23, 43], ⟨areaIndex (2, 6, 8), true, ((mkRat (11021) 50000))⟩⟩,
    ⟨.relation (.six 4 6 1 2 3 8), [15, 522, 529, 542, 544, 23, 42], ⟨areaIndex (3, 4, 6), true, ((mkRat (28503) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 8), [15, 29, 529, 536, 519, 533, 45], ⟨areaIndex (2, 4, 9), true, ((mkRat (226263) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 29, 8, 20, 2, 494, 43], ⟨areaIndex (0, 8, 9), true, ((mkRat (114371) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 537, 527, 550, 517, 29, 39], ⟨areaIndex (3, 8, 9), true, ((mkRat (132709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [530, 35, 30], ⟨areaIndex (0, 1, 3), false, ((mkRat (27469) 40000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [546, 33, 14], ⟨areaIndex (0, 2, 6), false, ((mkRat (61671) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [546, 545, 14], ⟨areaIndex (0, 2, 7), true, ((mkRat (360869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [503, 8, 40], ⟨areaIndex (0, 3, 8), true, ((mkRat (732389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [29, 534, 550], ⟨areaIndex (0, 4, 8), true, ((mkRat (637521) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [23, 17, 542], ⟨areaIndex (1, 2, 4), true, ((mkRat (5777) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [547, 17, 506], ⟨areaIndex (1, 2, 8), true, ((mkRat (368217) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 8, 9)), [29, 536, 20], ⟨areaIndex (1, 4, 8), true, ((mkRat (72663) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [549, 539, 29], ⟨areaIndex (2, 4, 8), true, ((mkRat (29381) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [533, 551, 29], ⟨areaIndex (3, 4, 8), true, ((mkRat (270423) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 29, 537], ⟨areaIndex (4, 7, 8), true, ((mkRat (356581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [34, 547, 541, 545, 517, 22, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (15371) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [40, 29, 550, 534, 517, 527, 25], ⟨areaIndex (3, 7, 9), true, ((mkRat (90821) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 9, 2, 3, false⟩, [46, 29, 20, 536, 15, 528, 529], ⟨areaIndex (2, 3, 9), true, ((mkRat (53807) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 554 (0, 2, 7) true, [((mkRat (-360869) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 517 (0, 3, 7) true, [((mkRat (-271) 800), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 555 (0, 3, 8) true, [((mkRat (-732389) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 552 (0, 1, 3) false, [((mkRat (27469) 40000), []), (-1, [0])]⟩,
    ⟨.endpoint 531 (0, 4, 7) false, [((mkRat (-160433) 200000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 556 (0, 4, 8) false, [((mkRat (-637521) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 22 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 560 (2, 4, 8) false, [((mkRat (-29381) 50000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 558 (1, 2, 8) true, [((mkRat (-368217) 500000), []), (-1, [0, 1]), (1, [0, 10]), (1, [1, 11])]⟩,
    ⟨.endpoint 557 (1, 2, 4) true, [((mkRat (-5777) 12500), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 25 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 561 (3, 4, 8) false, [((mkRat (-770423) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 530 (1, 3, 4) true, [((mkRat (19117) 40000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 562 (4, 7, 8) true, [((mkRat (-356581) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 535 (1, 4, 7) false, [((mkRat (-226723) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 559 (1, 4, 8) false, [((mkRat (-72663) 200000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 543 (1, 2, 6) true, [((mkRat (50001) 250000), []), (1, [0, 1]), (-1, [0, 6]), (-1, [1, 7])]⟩,
    ⟨.endpoint 548 (3, 4, 6) true, [((mkRat (71497) 100000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 542 (1, 4, 6) false, [((mkRat (-863) 3125), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 545 (0, 2, 6) true, [((mkRat (-24437) 200000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 553 (0, 2, 6) true, [((mkRat (61671) 200000), []), (-1, [1, 7])]⟩,
    ⟨.endpoint 563 (3, 6, 7) false, [((mkRat (-15371) 100000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 522 (4, 6, 8) true, [((mkRat (-6133) 12500), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 564 (3, 7, 9) true, [((mkRat (-90821) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 29 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 540 (4, 8, 9) false, [((mkRat (165901) 1000000), []), (1, [3, 11]), (-1, [3, 13]), (-1, [10]), (1, [10, 13]), (-1, [11, 12]), (1, [12])]⟩,
    ⟨.endpoint 533 (3, 4, 9) false, [((mkRat (-295607) 250000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 565 (2, 3, 9) true, [((mkRat (-53807) 250000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 28 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 14 (0, 6, 7) true, [((mkRat (-93) 1000), []), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 550 (0, 8, 9) true, [((mkRat (-114371) 500000), []), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (73573) 125000))⟩,
    ⟨1, 9, true, ((mkRat (50557) 125000))⟩,
    ⟨2, 9, true, ((mkRat (209871) 500000))⟩,
    ⟨3, 11, true, ((mkRat (156619) 200000))⟩,
    ⟨4, 0, false, ((mkRat (27469) 40000))⟩,
    ⟨5, 8, true, ((mkRat (84253) 100000))⟩,
    ⟨6, 10, true, ((mkRat (712829) 1000000))⟩,
    ⟨7, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨7, 3, true, ((mkRat (5417) 40000))⟩,
    ⟨8, 1, false, ((mkRat (26621) 31250))⟩,
    ⟨9, 10, true, ((mkRat (144609) 200000))⟩,
    ⟨9, 11, true, ((mkRat (791989) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (440571) 500000))⟩,
    ⟨11, 0, false, ((mkRat (311627) 500000))⟩,
    ⟨11, 1, true, ((mkRat (626163) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (938297) 1000000))⟩,
    ⟨12, 9, true, ((mkRat (440027) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨13, 2, false, ((mkRat (206763) 1000000))⟩,
    ⟨13, 3, false, ((mkRat (213467) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (184801) 250000))⟩,
    ⟨13, 11, true, ((mkRat (919143) 1000000))⟩,
    ⟨14, 0, false, ((mkRat (289673) 500000))⟩,
    ⟨15, 3, false, ((mkRat (11279) 62500))⟩,
    ⟨15, 9, false, ((mkRat (477017) 1000000))⟩,
    ⟨15, 10, true, ((mkRat (772207) 1000000))⟩,
    ⟨15, 11, true, ((mkRat (968587) 1000000))⟩,
    ⟨16, 0, false, ((mkRat (142503) 250000))⟩,
    ⟨17, 0, false, ((mkRat (23669) 50000))⟩,
    ⟨18, 7, false, ((mkRat (714907) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (376213) 500000))⟩,
    ⟨20, 6, true, ((mkRat (374687) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (143431) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (123113) 250000))⟩,
    ⟨23, 6, false, ((mkRat (587671) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (140199) 500000))⟩,
    ⟨25, 2, false, ((mkRat (47661) 250000))⟩,
    ⟨25, 12, false, ((mkRat (256371) 500000))⟩,
    ⟨26, 13, false, ((mkRat (863601) 1000000))⟩,
    ⟨27, 13, true, ((mkRat (351) 500))⟩,
    ⟨28, 12, true, ((mkRat (47073) 100000))⟩,
    ⟨28, 13, true, ((mkRat (820073) 1000000))⟩,
    ⟨29, 1, false, ((mkRat (166023) 200000))⟩,
    ⟨30, 3, false, ((mkRat (31229) 200000))⟩,
    ⟨30, 9, false, ((mkRat (57911) 125000))⟩,
    ⟨30, 12, true, ((mkRat (497069) 1000000))⟩,
    ⟨30, 13, true, ((mkRat (852669) 1000000))⟩,
    ⟨31, 6, true, ((mkRat (491229) 1000000))⟩,
    ⟨31, 7, false, ((mkRat (3821) 20000))⟩],
    [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (166023) 200000)), ((mkRat (104233) 1000000), (mkRat (47661) 250000)), ((mkRat (5417) 40000), (mkRat (31229) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (491229) 1000000), (mkRat (587671) 1000000)), ((mkRat (143431) 1000000), (mkRat (3821) 20000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (57911) 125000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (497069) 1000000), (mkRat (256371) 500000)), ((mkRat (852669) 1000000), (mkRat (863601) 1000000))]⟩⟩

def ppmp_node_rppmppEnd : CoordinateLeaf := ⟨ppmp_node_rppmppStage0, 32⟩

def ppmp_node_rppmppStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rppmppStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp))))))

def ppmp_node_rppmppStage0SignData1 : List SignStep := (ppmp_node_rppmppStage0.signs.drop 0).take 8
def ppmp_node_rppmppStage0Facts1 : List SFact := ppmp_node_rppmppStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rppmppStage0Facts0
theorem ppmp_node_rppmppStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts0 ppmp_node_rppmppStage0SignData1 = some ppmp_node_rppmppStage0Facts1 := by
  decide +kernel

def ppmp_node_rppmppStage0SignData2 : List SignStep := (ppmp_node_rppmppStage0.signs.drop 8).take 8
def ppmp_node_rppmppStage0Facts2 : List SFact := ppmp_node_rppmppStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rppmppStage0Facts1
theorem ppmp_node_rppmppStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts1 ppmp_node_rppmppStage0SignData2 = some ppmp_node_rppmppStage0Facts2 := by
  decide +kernel

def ppmp_node_rppmppStage0SignData3 : List SignStep := (ppmp_node_rppmppStage0.signs.drop 16).take 8
def ppmp_node_rppmppStage0Facts3 : List SFact := ppmp_node_rppmppStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rppmppStage0Facts2
theorem ppmp_node_rppmppStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts2 ppmp_node_rppmppStage0SignData3 = some ppmp_node_rppmppStage0Facts3 := by
  decide +kernel

def ppmp_node_rppmppStage0SignData4 : List SignStep := (ppmp_node_rppmppStage0.signs.drop 24).take 1
def ppmp_node_rppmppStage0Facts4 : List SFact := ppmp_node_rppmppStage0SignData4.reverse.flatMap SignStep.facts ++ ppmp_node_rppmppStage0Facts3
theorem ppmp_node_rppmppStage0Signs4_checked :
    replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts3 ppmp_node_rppmppStage0SignData4 = some ppmp_node_rppmppStage0Facts4 := by
  decide +kernel

theorem ppmp_node_rppmppStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts0 ppmp_node_rppmppStage0.signs = some ppmp_node_rppmppStage0Facts4 := by
  let chunks := ppmp_node_rppmppStage0SignData1 ++ (ppmp_node_rppmppStage0SignData2 ++ (ppmp_node_rppmppStage0SignData3 ++ (ppmp_node_rppmppStage0SignData4)))
  have hSteps : chunks = ppmp_node_rppmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts0 steps = some ppmp_node_rppmppStage0Facts4)
    hSteps (replaySigns_compose ppmp_node_rppmppStage0Signs1_checked (replaySigns_compose ppmp_node_rppmppStage0Signs2_checked (replaySigns_compose ppmp_node_rppmppStage0Signs3_checked (ppmp_node_rppmppStage0Signs4_checked))))

theorem ppmp_node_rppmppStage0Seeds0_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds1_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds2_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds3_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds4_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds5_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds6_checked :
    (listSlice ppmp_node_rppmppStage0.area.seeds (48,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Seeds_checked : ppmp_node_rppmppStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmppStage0Seeds0_checked, ppmp_node_rppmppStage0Seeds1_checked, ppmp_node_rppmppStage0Seeds2_checked, ppmp_node_rppmppStage0Seeds3_checked, ppmp_node_rppmppStage0Seeds4_checked, ppmp_node_rppmppStage0Seeds5_checked, ppmp_node_rppmppStage0Seeds6_checked]

def ppmp_node_rppmppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (318872542563) 1000000000000))⟩,
    ⟨18, true, ((mkRat (99817897401) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨24, false, ((mkRat (892231) 1000000))⟩,
    ⟨27, false, ((mkRat (547038425103) 1000000000000))⟩,
    ⟨28, false, ((mkRat (892231) 1000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨124, false, ((mkRat (309533927021) 500000000000))⟩,
    ⟨128, false, ((mkRat (215371053337) 250000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨237, false, ((mkRat (82358502983) 250000000000))⟩,
    ⟨248, false, ((mkRat (721139) 1000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨146, false, ((mkRat (108267) 250000))⟩,
    ⟨149, false, ((mkRat (13503) 50000))⟩,
    ⟨16, true, ((mkRat (127439) 1000000))⟩,
    ⟨46, true, ((mkRat (11081) 40000))⟩,
    ⟨238, true, ((mkRat (20319) 200000))⟩,
    ⟨347, true, ((mkRat (87389) 500000))⟩,
    ⟨134, true, ((mkRat (385893) 1000000))⟩,
    ⟨48, true, ((mkRat (440343) 1000000))⟩,
    ⟨348, true, ((mkRat (175413) 500000))⟩,
    ⟨349, true, ((mkRat (60409) 500000))⟩,
    ⟨149, true, ((mkRat (10773) 100000))⟩,
    ⟨247, true, ((mkRat (203143) 1000000))⟩,
    ⟨78, true, ((mkRat (74557) 250000))⟩,
    ⟨278, true, ((mkRat (24369) 250000))⟩,
    ⟨138, true, ((mkRat (137161) 500000))⟩,
    ⟨178, true, ((mkRat (184713) 1000000))⟩,
    ⟨389, true, ((mkRat (3187) 25000))⟩,
    ⟨789, true, ((mkRat (591) 6250))⟩,
    ⟨68, true, ((mkRat (183341) 1000000))⟩,
    ⟨146, true, ((mkRat (52531) 250000))⟩,
    ⟨138, true, ((mkRat (78347) 250000))⟩,
    ⟨267, true, ((mkRat (102573) 1000000))⟩,
    ⟨268, true, ((mkRat (133107) 1000000))⟩,
    ⟨247, true, ((mkRat (243491) 1000000))⟩,
    ⟨368, true, ((mkRat (26853) 200000))⟩,
    ⟨168, true, ((mkRat (199731) 1000000))⟩,
    ⟨89, true, ((mkRat (209559) 1000000))⟩,
    ⟨389, true, ((mkRat (156421) 1000000))⟩,
    ⟨38, true, ((mkRat (272969) 500000))⟩,
    ⟨49, true, ((mkRat (29373) 125000))⟩,
    ⟨48, true, ((mkRat (537543) 1000000))⟩,
    ⟨124, true, ((mkRat (99031) 250000))⟩,
    ⟨128, true, ((mkRat (212919) 500000))⟩,
    ⟨148, true, ((mkRat (29373) 100000))⟩,
    ⟨348, true, ((mkRat (370239) 1000000))⟩,
    ⟨478, true, ((mkRat (3507) 12500))⟩,
    ⟨234, false, ((mkRat (150969) 250000))⟩,
    ⟨367, true, ((mkRat (120911) 1000000))⟩,
    ⟨368, true, ((mkRat (175911) 1000000))⟩,
    ⟨168, true, ((mkRat (228503) 1000000))⟩,
    ⟨236, false, ((mkRat (15271) 62500))⟩,
    ⟨468, true, ((mkRat (354619) 1000000))⟩,
    ⟨349, false, ((mkRat (26897) 100000))⟩,
    ⟨389, true, ((mkRat (170691) 1000000))⟩,
    ⟨789, true, ((mkRat (57533) 500000))⟩,
    ⟨49, false, ((mkRat (13323) 31250))⟩,
    ⟨79, true, ((mkRat (185873) 500000))⟩,
    ⟨249, false, ((mkRat (346251) 1000000))⟩,
    ⟨49, true, ((mkRat (379) 1600))⟩,
    ⟨149, true, ((mkRat (22097) 200000))⟩,
    ⟨38, true, ((mkRat (14051) 25000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨39, true, ((mkRat (329823) 500000))⟩,
    ⟨37, true, ((mkRat (306911) 1000000))⟩,
    ⟨48, true, ((mkRat (269717) 500000))⟩,
    ⟨128, true, ((mkRat (45461) 100000))⟩,
    ⟨148, true, ((mkRat (59297) 200000))⟩,
    ⟨348, true, ((mkRat (384509) 1000000))⟩,
    ⟨478, true, ((mkRat (150533) 500000))⟩,
    ⟨18, true, ((mkRat (276407) 1000000))⟩,
    ⟨46, true, ((mkRat (283403) 1000000))⟩,
    ⟨234, true, ((mkRat (24507) 125000))⟩,
    ⟨237, false, ((mkRat (322151) 1000000))⟩,
    ⟨347, true, ((mkRat (54273) 250000))⟩,
    ⟨134, true, ((mkRat (420963) 1000000))⟩,
    ⟨348, true, ((mkRat (413591) 1000000))⟩,
    ⟨349, true, ((mkRat (71719) 500000))⟩,
    ⟨49, true, ((mkRat (64029) 250000))⟩,
    ⟨149, true, ((mkRat (12643) 100000))⟩,
    ⟨78, true, ((mkRat (337257) 1000000))⟩,
    ⟨278, true, ((mkRat (22019) 200000))⟩,
    ⟨178, true, ((mkRat (243629) 1000000))⟩,
    ⟨389, true, ((mkRat (107199) 500000))⟩,
    ⟨789, true, ((mkRat (31701) 250000))⟩,
    ⟨68, true, ((mkRat (201781) 1000000))⟩,
    ⟨146, true, ((mkRat (2953) 12500))⟩,
    ⟨27, true, ((mkRat (74603) 250000))⟩,
    ⟨127, true, ((mkRat (348771) 1000000))⟩,
    ⟨167, true, ((mkRat (164557) 1000000))⟩,
    ⟨138, true, ((mkRat (392507) 1000000))⟩,
    ⟨26, true, ((mkRat (2761) 25000))⟩,
    ⟨267, true, ((mkRat (58211) 500000))⟩,
    ⟨268, true, ((mkRat (155597) 1000000))⟩,
    ⟨247, true, ((mkRat (292691) 1000000))⟩,
    ⟨78, true, ((mkRat (389007) 1000000))⟩,
    ⟨178, true, ((mkRat (255981) 1000000))⟩,
    ⟨249, true, ((mkRat (32023) 250000))⟩,
    ⟨168, true, ((mkRat (9973) 40000))⟩,
    ⟨89, true, ((mkRat (8873) 40000))⟩,
    ⟨289, true, ((mkRat (195913) 1000000))⟩,
    ⟨38, true, ((mkRat (608703) 1000000))⟩,
    ⟨49, true, ((mkRat (64401) 250000))⟩,
    ⟨39, true, ((mkRat (66421) 100000))⟩,
    ⟨48, true, ((mkRat (572429) 1000000))⟩,
    ⟨124, true, ((mkRat (2639) 6250))⟩,
    ⟨127, true, ((mkRat (373979) 1000000))⟩,
    ⟨128, true, ((mkRat (248961) 500000))⟩,
    ⟨148, true, ((mkRat (31243) 100000))⟩,
    ⟨248, true, ((mkRat (83401) 200000))⟩,
    ⟨348, true, ((mkRat (112709) 250000))⟩,
    ⟨478, true, ((mkRat (78201) 250000))⟩,
    ⟨234, false, ((mkRat (3611) 6250))⟩,
    ⟨367, true, ((mkRat (4083) 31250))⟩,
    ⟨168, true, ((mkRat (301459) 1000000))⟩,
    ⟨236, false, ((mkRat (47579) 200000))⟩,
    ⟨349, false, ((mkRat (4038) 15625))⟩,
    ⟨789, true, ((mkRat (7019) 50000))⟩,
    ⟨249, false, ((mkRat (13637) 40000))⟩,
    ⟨49, true, ((mkRat (131721) 500000))⟩,
    ⟨149, true, ((mkRat (129971) 1000000))⟩,
    ⟨37, true, ((mkRat (19791) 62500))⟩,
    ⟨48, true, ((mkRat (578267) 1000000))⟩,
    ⟨128, true, ((mkRat (68757) 125000))⟩,
    ⟨148, true, ((mkRat (315971) 1000000))⟩,
    ⟨478, true, ((mkRat (16319) 50000))⟩,
    ⟨18, true, ((mkRat (37111) 125000))⟩,
    ⟨237, false, ((mkRat (303321) 1000000))⟩,
    ⟨238, true, ((mkRat (61313) 500000))⟩,
    ⟨347, true, ((mkRat (243163) 1000000))⟩,
    ⟨234, true, ((mkRat (211223) 1000000))⟩,
    ⟨238, true, ((mkRat (2677) 20000))⟩,
    ⟨134, true, ((mkRat (113427) 250000))⟩,
    ⟨348, true, ((mkRat (462411) 1000000))⟩,
    ⟨47, true, ((mkRat (139231) 200000))⟩,
    ⟨349, true, ((mkRat (15643) 100000))⟩,
    ⟨49, true, ((mkRat (17273) 62500))⟩,
    ⟨149, true, ((mkRat (5673) 40000))⟩,
    ⟨278, true, ((mkRat (125159) 1000000))⟩,
    ⟨78, true, ((mkRat (390773) 1000000))⟩,
    ⟨789, true, ((mkRat (144603) 1000000))⟩,
    ⟨178, true, ((mkRat (75947) 250000))⟩,
    ⟨278, true, ((mkRat (63827) 500000))⟩,
    ⟨389, true, ((mkRat (5657) 25000))⟩,
    ⟨68, true, ((mkRat (216769) 1000000))⟩,
    ⟨146, true, ((mkRat (30543) 125000))⟩,
    ⟨138, true, ((mkRat (59117) 125000))⟩,
    ⟨26, true, ((mkRat (56289) 500000))⟩,
    ⟨267, true, ((mkRat (30699) 250000))⟩,
    ⟨268, true, ((mkRat (176587) 1000000))⟩,
    ⟨78, true, ((mkRat (54057) 125000))⟩,
    ⟨249, true, ((mkRat (155943) 1000000))⟩,
    ⟨178, true, ((mkRat (305169) 1000000))⟩,
    ⟨278, true, ((mkRat (17219) 125000))⟩,
    ⟨89, true, ((mkRat (111751) 500000))⟩,
    ⟨389, true, ((mkRat (9079) 40000))⟩,
    ⟨38, true, ((mkRat (657523) 1000000))⟩,
    ⟨39, true, ((mkRat (338601) 500000))⟩,
    ⟨48, true, ((mkRat (59287) 100000))⟩,
    ⟨124, true, ((mkRat (53793) 125000))⟩,
    ⟨128, true, ((mkRat (285523) 500000))⟩,
    ⟨148, true, ((mkRat (13113) 40000))⟩,
    ⟨348, true, ((mkRat (95281) 200000))⟩,
    ⟨478, true, ((mkRat (330603) 1000000))⟩,
    ⟨234, false, ((mkRat (71207) 125000))⟩,
    ⟨168, true, ((mkRat (863) 2500))⟩,
    ⟨367, true, ((mkRat (27453) 200000))⟩,
    ⟨46, true, ((mkRat (287169) 1000000))⟩,
    ⟨236, false, ((mkRat (225799) 1000000))⟩,
    ⟨349, false, ((mkRat (256991) 1000000))⟩,
    ⟨789, true, ((mkRat (151741) 1000000))⟩,
    ⟨49, true, ((mkRat (8747) 31250))⟩,
    ⟨149, true, ((mkRat (18087) 125000))⟩,
    ⟨37, true, ((mkRat (64653) 200000))⟩,
    ⟨48, true, ((mkRat (298203) 500000))⟩,
    ⟨128, true, ((mkRat (614787) 1000000))⟩,
    ⟨148, true, ((mkRat (41337) 125000))⟩,
    ⟨478, true, ((mkRat (337741) 1000000))⟩,
    ⟨17, true, ((mkRat (318941) 1000000))⟩,
    ⟨18, true, ((mkRat (308993) 1000000))⟩,
    ⟨237, false, ((mkRat (18513) 62500))⟩,
    ⟨347, true, ((mkRat (7969) 31250))⟩,
    ⟨234, true, ((mkRat (1441) 6250))⟩,
    ⟨238, true, ((mkRat (142929) 1000000))⟩,
    ⟨134, true, ((mkRat (95083) 200000))⟩,
    ⟨348, true, ((mkRat (242637) 500000))⟩,
    ⟨47, true, ((mkRat (365287) 500000))⟩,
    ⟨349, true, ((mkRat (32791) 200000))⟩,
    ⟨49, true, ((mkRat (287707) 1000000))⟩,
    ⟨149, true, ((mkRat (9523) 62500))⟩,
    ⟨789, true, ((mkRat (76931) 500000))⟩,
    ⟨178, true, ((mkRat (351101) 1000000))⟩,
    ⟨389, true, ((mkRat (116837) 500000))⟩,
    ⟨68, true, ((mkRat (224449) 1000000))⟩,
    ⟨146, true, ((mkRat (50317) 200000))⟩,
    ⟨138, true, ((mkRat (532841) 1000000))⟩,
    ⟨26, true, ((mkRat (23319) 200000))⟩,
    ⟨267, true, ((mkRat (16129) 125000))⟩,
    ⟨268, true, ((mkRat (38069) 200000))⟩,
    ⟨78, true, ((mkRat (459043) 1000000))⟩,
    ⟨249, true, ((mkRat (35367) 200000))⟩,
    ⟨278, true, ((mkRat (149371) 1000000))⟩,
    ⟨89, true, ((mkRat (44909) 200000))⟩,
    ⟨389, true, ((mkRat (239619) 1000000))⟩,
    ⟨38, true, ((mkRat (340193) 500000))⟩,
    ⟨48, true, ((mkRat (151313) 250000))⟩,
    ⟨124, true, ((mkRat (87517) 200000))⟩,
    ⟨128, true, ((mkRat (125709) 200000))⟩,
    ⟨148, true, ((mkRat (5287) 15625))⟩,
    ⟨348, true, ((mkRat (248287) 500000))⟩,
    ⟨478, true, ((mkRat (169931) 500000))⟩,
    ⟨234, false, ((mkRat (112483) 200000))⟩,
    ⟨168, true, ((mkRat (372293) 1000000))⟩,
    ⟨367, true, ((mkRat (142123) 1000000))⟩,
    ⟨46, true, ((mkRat (4581) 15625))⟩,
    ⟨236, false, ((mkRat (220961) 1000000))⟩,
    ⟨349, false, ((mkRat (51219) 200000))⟩,
    ⟨789, true, ((mkRat (39563) 250000))⟩,
    ⟨49, true, ((mkRat (9061) 31250))⟩,
    ⟨149, true, ((mkRat (30863) 200000))⟩,
    ⟨37, true, ((mkRat (328123) 1000000))⟩,
    ⟨48, true, ((mkRat (607497) 1000000))⟩,
    ⟨128, true, ((mkRat (327819) 500000))⟩,
    ⟨148, true, ((mkRat (68063) 200000))⟩,
    ⟨478, true, ((mkRat (86063) 250000))⟩,
    ⟨17, true, ((mkRat (66733) 200000))⟩,
    ⟨18, true, ((mkRat (315739) 1000000))⟩,
    ⟨237, false, ((mkRat (9093) 31250))⟩,
    ⟨347, true, ((mkRat (264417) 1000000))⟩,
    ⟨234, true, ((mkRat (245859) 1000000))⟩,
    ⟨238, true, ((mkRat (1501) 10000))⟩,
    ⟨134, true, ((mkRat (19601) 40000))⟩,
    ⟨348, true, ((mkRat (500399) 1000000))⟩,
    ⟨47, true, ((mkRat (376673) 500000))⟩,
    ⟨349, true, ((mkRat (84697) 500000))⟩,
    ⟨49, true, ((mkRat (295637) 1000000))⟩,
    ⟨149, true, ((mkRat (159777) 1000000))⟩,
    ⟨789, true, ((mkRat (159563) 1000000))⟩,
    ⟨178, true, ((mkRat (383473) 1000000))⟩,
    ⟨68, true, ((mkRat (5751) 25000))⟩,
    ⟨146, true, ((mkRat (25919) 100000))⟩,
    ⟨138, true, ((mkRat (287043) 500000))⟩,
    ⟨26, true, ((mkRat (118201) 1000000))⟩,
    ⟨267, true, ((mkRat (33291) 250000))⟩,
    ⟨268, true, ((mkRat (99829) 500000))⟩,
    ⟨78, true, ((mkRat (118399) 250000))⟩,
    ⟨249, true, ((mkRat (599) 3125))⟩,
    ⟨278, true, ((mkRat (2467) 15625))⟩,
    ⟨89, true, ((mkRat (28173) 125000))⟩,
    ⟨389, true, ((mkRat (62009) 250000))⟩,
    ⟨38, true, ((mkRat (695511) 1000000))⟩,
    ⟨48, true, ((mkRat (614021) 1000000))⟩,
    ⟨124, true, ((mkRat (44519) 100000))⟩,
    ⟨128, true, ((mkRat (664951) 1000000))⟩,
    ⟨148, true, ((mkRat (345777) 1000000))⟩,
    ⟨348, true, ((mkRat (51043) 100000))⟩,
    ⟨478, true, ((mkRat (345563) 1000000))⟩,
    ⟨234, false, ((mkRat (55481) 100000))⟩,
    ⟨168, true, ((mkRat (194871) 500000))⟩,
    ⟨367, true, ((mkRat (72807) 500000))⟩,
    ⟨46, true, ((mkRat (74291) 250000))⟩,
    ⟨236, false, ((mkRat (108749) 500000))⟩,
    ⟨349, false, ((mkRat (2043) 8000))⟩,
    ⟨789, true, ((mkRat (8107) 50000))⟩,
    ⟨49, true, ((mkRat (297347) 1000000))⟩,
    ⟨149, true, ((mkRat (16121) 100000))⟩,
    ⟨37, true, ((mkRat (165807) 500000))⟩,
    ⟨48, true, ((mkRat (615731) 1000000))⟩,
    ⟨128, true, ((mkRat (853) 1250))⟩,
    ⟨148, true, ((mkRat (34721) 100000))⟩,
    ⟨478, true, ((mkRat (17407) 50000))⟩,
    ⟨17, true, ((mkRat (343433) 1000000))⟩,
    ⟨18, true, ((mkRat (320573) 1000000))⟩,
    ⟨237, false, ((mkRat (285779) 1000000))⟩,
    ⟨347, true, ((mkRat (271083) 1000000))⟩,
    ⟨234, true, ((mkRat (64283) 250000))⟩,
    ⟨238, true, ((mkRat (31177) 200000))⟩,
    ⟨134, true, ((mkRat (250211) 500000))⟩,
    ⟨348, true, ((mkRat (127661) 250000))⟩,
    ⟨47, true, ((mkRat (76877) 100000))⟩,
    ⟨349, true, ((mkRat (173443) 1000000))⟩,
    ⟨49, true, ((mkRat (60331) 200000))⟩,
    ⟨149, true, ((mkRat (82629) 500000))⟩,
    ⟨789, true, ((mkRat (5091) 31250))⟩,
    ⟨178, true, ((mkRat (405457) 1000000))⟩,
    ⟨68, true, ((mkRat (116851) 500000))⟩,
    ⟨146, true, ((mkRat (132383) 500000))⟩,
    ⟨138, true, ((mkRat (301289) 500000))⟩,
    ⟨26, true, ((mkRat (119351) 1000000))⟩,
    ⟨267, true, ((mkRat (34013) 250000))⟩,
    ⟨268, true, ((mkRat (206097) 1000000))⟩,
    ⟨78, true, ((mkRat (241951) 500000))⟩,
    ⟨249, true, ((mkRat (40497) 200000))⟩,
    ⟨278, true, ((mkRat (263) 1600))⟩,
    ⟨89, true, ((mkRat (56643) 250000))⟩,
    ⟨389, true, ((mkRat (253507) 1000000))⟩,
    ⟨289, true, ((mkRat (123457) 500000))⟩,
    ⟨38, true, ((mkRat (176439) 250000))⟩,
    ⟨48, true, ((mkRat (621227) 1000000))⟩,
    ⟨124, true, ((mkRat (225383) 500000))⟩,
    ⟨128, true, ((mkRat (688839) 1000000))⟩,
    ⟨148, true, ((mkRat (175629) 500000))⟩,
    ⟨248, true, ((mkRat (542399) 1000000))⟩,
    ⟨348, true, ((mkRat (10399) 20000))⟩,
    ⟨478, true, ((mkRat (21807) 62500))⟩,
    ⟨234, false, ((mkRat (274617) 500000))⟩,
    ⟨168, true, ((mkRat (4017) 10000))⟩,
    ⟨367, true, ((mkRat (148117) 1000000))⟩,
    ⟨46, true, ((mkRat (299859) 1000000))⟩,
    ⟨236, false, ((mkRat (107133) 500000))⟩,
    ⟨349, false, ((mkRat (127177) 500000))⟩,
    ⟨789, true, ((mkRat (164969) 1000000))⟩,
    ⟨289, true, ((mkRat (10043) 40000))⟩,
    ⟨49, true, ((mkRat (303131) 1000000))⟩,
    ⟨149, true, ((mkRat (33269) 200000))⟩,
    ⟨37, true, ((mkRat (334117) 1000000))⟩,
    ⟨48, true, ((mkRat (622703) 1000000))⟩,
    ⟨128, true, ((mkRat (700797) 1000000))⟩,
    ⟨148, true, ((mkRat (70469) 200000))⟩,
    ⟨248, true, ((mkRat (1708) 3125))⟩,
    ⟨478, true, ((mkRat (350969) 1000000))⟩,
    ⟨17, true, ((mkRat (175031) 500000))⟩,
    ⟨18, true, ((mkRat (12977) 40000))⟩,
    ⟨137, true, ((mkRat (140631) 500000))⟩,
    ⟨237, false, ((mkRat (281991) 1000000))⟩,
    ⟨347, true, ((mkRat (13789) 50000))⟩,
    ⟨238, true, ((mkRat (161091) 1000000))⟩,
    ⟨134, true, ((mkRat (508067) 1000000))⟩,
    ⟨47, true, ((mkRat (78037) 100000))⟩,
    ⟨349, true, ((mkRat (176519) 1000000))⟩,
    ⟨49, true, ((mkRat (76623) 250000))⟩,
    ⟨147, true, ((mkRat (85287) 200000))⟩,
    ⟨149, true, ((mkRat (33883) 200000))⟩,
    ⟨789, true, ((mkRat (165589) 1000000))⟩,
    ⟨178, true, ((mkRat (421381) 1000000))⟩,
    ⟨289, true, ((mkRat (127181) 500000))⟩,
    ⟨68, true, ((mkRat (2367) 10000))⟩,
    ⟨146, true, ((mkRat (268813) 1000000))⟩,
    ⟨138, true, ((mkRat (77923) 125000))⟩,
    ⟨26, true, ((mkRat (15053) 125000))⟩,
    ⟨267, true, ((mkRat (138789) 1000000))⟩,
    ⟨268, true, ((mkRat (211071) 1000000))⟩,
    ⟨78, true, ((mkRat (246137) 500000))⟩,
    ⟨249, true, ((mkRat (13167) 62500))⟩,
    ⟨278, true, ((mkRat (42483) 250000))⟩,
    ⟨89, true, ((mkRat (14209) 62500))⟩,
    ⟨389, true, ((mkRat (128833) 500000))⟩,
    ⟨38, true, ((mkRat (357531) 500000))⟩,
    ⟨48, true, ((mkRat (156709) 250000))⟩,
    ⟨124, true, ((mkRat (454813) 1000000))⟩,
    ⟨128, true, ((mkRat (705771) 1000000))⟩,
    ⟨148, true, ((mkRat (71083) 200000))⟩,
    ⟨248, true, ((mkRat (279017) 500000))⟩,
    ⟨348, true, ((mkRat (105437) 200000))⟩,
    ⟨478, true, ((mkRat (351589) 1000000))⟩,
    ⟨234, false, ((mkRat (545187) 1000000))⟩,
    ⟨168, true, ((mkRat (410599) 1000000))⟩,
    ⟨367, true, ((mkRat (150039) 1000000))⟩,
    ⟨46, true, ((mkRat (150943) 500000))⟩,
    ⟨236, false, ((mkRat (26491) 125000))⟩,
    ⟨349, false, ((mkRat (253691) 1000000))⟩,
    ⟨789, true, ((mkRat (41793) 250000))⟩,
    ⟨678, true, ((mkRat (46999) 200000))⟩,
    ⟨289, true, ((mkRat (64429) 250000))⟩,
    ⟨49, true, ((mkRat (307621) 1000000))⟩,
    ⟨149, true, ((mkRat (85127) 500000))⟩,
    ⟨37, true, ((mkRat (336039) 1000000))⟩,
    ⟨48, true, ((mkRat (125593) 200000))⟩,
    ⟨128, true, ((mkRat (71467) 100000))⟩,
    ⟨148, true, ((mkRat (178127) 500000))⟩,
    ⟨248, true, ((mkRat (140347) 250000))⟩,
    ⟨478, true, ((mkRat (88293) 250000))⟩,
    ⟨17, true, ((mkRat (355051) 1000000))⟩,
    ⟨18, true, ((mkRat (327481) 1000000))⟩,
    ⟨137, true, ((mkRat (11471) 40000))⟩,
    ⟨237, false, ((mkRat (34907) 125000))⟩,
    ⟨347, true, ((mkRat (139697) 500000))⟩,
    ⟨238, true, ((mkRat (164893) 1000000))⟩,
    ⟨134, true, ((mkRat (102777) 200000))⟩,
    ⟨47, true, ((mkRat (789359) 1000000))⟩,
    ⟨349, true, ((mkRat (35787) 200000))⟩,
    ⟨49, true, ((mkRat (155139) 500000))⟩,
    ⟨147, true, ((mkRat (43501) 100000))⟩,
    ⟨149, true, ((mkRat (172653) 1000000))⟩,
    ⟨789, true, ((mkRat (167651) 1000000))⟩,
    ⟨178, true, ((mkRat (13561) 31250))⟩,
    ⟨289, true, ((mkRat (130107) 500000))⟩,
    ⟨68, true, ((mkRat (119509) 500000))⟩,
    ⟨146, true, ((mkRat (135939) 500000))⟩,
    ⟨138, true, ((mkRat (159939) 250000))⟩,
    ⟨26, true, ((mkRat (303) 2500))⟩,
    ⟨267, true, ((mkRat (141287) 1000000))⟩,
    ⟨268, true, ((mkRat (107477) 500000))⟩,
    ⟨247, true, ((mkRat (440461) 1000000))⟩,
    ⟨78, true, ((mkRat (62383) 125000))⟩,
    ⟨249, true, ((mkRat (217047) 1000000))⟩,
    ⟨278, true, ((mkRat (174107) 1000000))⟩,
    ⟨467, true, ((mkRat (19267) 50000))⟩,
    ⟨89, true, ((mkRat (227931) 1000000))⟩,
    ⟨389, true, ((mkRat (32609) 125000))⟩,
    ⟨38, true, ((mkRat (722297) 1000000))⟩,
    ⟨48, true, ((mkRat (631209) 1000000))⟩,
    ⟨124, true, ((mkRat (228939) 500000))⟩,
    ⟨128, true, ((mkRat (718553) 1000000))⟩,
    ⟨148, true, ((mkRat (358653) 1000000))⟩,
    ⟨248, true, ((mkRat (570261) 1000000))⟩,
    ⟨348, true, ((mkRat (532807) 1000000))⟩,
    ⟨478, true, ((mkRat (353651) 1000000))⟩,
    ⟨234, false, ((mkRat (271061) 500000))⟩,
    ⟨168, true, ((mkRat (83511) 200000))⟩,
    ⟨367, true, ((mkRat (2368) 15625))⟩,
    ⟨46, true, ((mkRat (303457) 1000000))⟩,
    ⟨236, false, ((mkRat (210241) 1000000))⟩,
    ⟨349, false, ((mkRat (253187) 1000000))⟩,
    ⟨789, true, ((mkRat (168911) 1000000))⟩,
    ⟨289, true, ((mkRat (8213) 31250))⟩,
    ⟨49, true, ((mkRat (311177) 1000000))⟩,
    ⟨149, true, ((mkRat (86659) 500000))⟩,
    ⟨37, true, ((mkRat (21097) 62500))⟩,
    ⟨48, true, ((mkRat (158027) 250000))⟩,
    ⟨128, true, ((mkRat (725509) 1000000))⟩,
    ⟨148, true, ((mkRat (179659) 500000))⟩,
    ⟨248, true, ((mkRat (572863) 1000000))⟩,
    ⟨478, true, ((mkRat (354911) 1000000))⟩,
    ⟨17, true, ((mkRat (358919) 1000000))⟩,
    ⟨18, true, ((mkRat (164939) 500000))⟩,
    ⟨16, true, ((mkRat (67819) 500000))⟩,
    ⟨137, true, ((mkRat (145517) 500000))⟩,
    ⟨237, false, ((mkRat (277179) 1000000))⟩,
    ⟨347, true, ((mkRat (282233) 1000000))⟩,
    ⟨238, true, ((mkRat (33577) 200000))⟩,
    ⟨134, true, ((mkRat (518439) 1000000))⟩,
    ⟨47, true, ((mkRat (398239) 500000))⟩,
    ⟨478, false, ((mkRat (237513) 500000))⟩,
    ⟨349, true, ((mkRat (36173) 200000))⟩,
    ⟨49, true, ((mkRat (156657) 500000))⟩,
    ⟨147, true, ((mkRat (111203) 250000))⟩,
    ⟨149, true, ((mkRat (175231) 1000000))⟩,
    ⟨789, true, ((mkRat (169293) 1000000))⟩,
    ⟨178, true, ((mkRat (443813) 1000000))⟩,
    ⟨289, true, ((mkRat (52953) 200000))⟩,
    ⟨68, true, ((mkRat (30103) 125000))⟩,
    ⟨146, true, ((mkRat (137133) 500000))⟩,
    ⟨138, true, ((mkRat (163157) 250000))⟩,
    ⟨26, true, ((mkRat (761) 6250))⟩,
    ⟨267, true, ((mkRat (17959) 125000))⟩,
    ⟨268, true, ((mkRat (217997) 1000000))⟩,
    ⟨247, true, ((mkRat (225303) 500000))⟩,
    ⟨78, true, ((mkRat (252193) 500000))⟩,
    ⟨249, true, ((mkRat (222153) 1000000))⟩,
    ⟨278, true, ((mkRat (44357) 250000))⟩,
    ⟨167, true, ((mkRat (13917) 62500))⟩,
    ⟨89, true, ((mkRat (228383) 1000000))⟩,
    ⟨389, true, ((mkRat (65853) 250000))⟩,
    ⟨13, false, ((mkRat (690361) 1000000))⟩,
    ⟨38, true, ((mkRat (727919) 1000000))⟩,
    ⟨48, true, ((mkRat (634697) 1000000))⟩,
    ⟨124, true, ((mkRat (230133) 500000))⟩,
    ⟨127, true, ((mkRat (28709) 62500))⟩,
    ⟨128, true, ((mkRat (91069) 125000))⟩,
    ⟨148, true, ((mkRat (361231) 1000000))⟩,
    ⟨248, true, ((mkRat (289959) 500000))⟩,
    ⟨348, true, ((mkRat (537277) 1000000))⟩,
    ⟨478, true, ((mkRat (355293) 1000000))⟩,
    ⟨469, true, ((mkRat (194939) 1000000))⟩,
    ⟨168, true, ((mkRat (211507) 500000))⟩,
    ⟨367, true, ((mkRat (611) 4000))⟩,
    ⟨46, true, ((mkRat (304701) 1000000))⟩,
    ⟨236, false, ((mkRat (208963) 1000000))⟩,
    ⟨689, true, ((mkRat (202701) 1000000))⟩,
    ⟨789, true, ((mkRat (170281) 1000000))⟩,
    ⟨289, true, ((mkRat (33353) 125000))⟩,
    ⟨49, true, ((mkRat (314039) 1000000))⟩,
    ⟨149, true, ((mkRat (87883) 500000))⟩,
    ⟨289, false, ((mkRat (391261) 1000000))⟩,
    ⟨129, true, ((mkRat (512379) 1000000))⟩,
    ⟨37, true, ((mkRat (271) 800))⟩,
    ⟨48, true, ((mkRat (317711) 500000))⟩,
    ⟨128, true, ((mkRat (734011) 1000000))⟩,
    ⟨148, true, ((mkRat (180883) 500000))⟩,
    ⟨248, true, ((mkRat (581977) 1000000))⟩,
    ⟨468, true, ((mkRat (6133) 12500))⟩,
    ⟨478, true, ((mkRat (356281) 1000000))⟩,
    ⟨17, true, ((mkRat (361983) 1000000))⟩,
    ⟨18, true, ((mkRat (16589) 50000))⟩,
    ⟨137, true, ((mkRat (294391) 1000000))⟩,
    ⟨347, true, ((mkRat (569) 2000))⟩,
    ⟨234, true, ((mkRat (141053) 500000))⟩,
    ⟨238, true, ((mkRat (170237) 1000000))⟩,
    ⟨134, true, ((mkRat (20883) 40000))⟩,
    ⟨47, true, ((mkRat (160433) 200000))⟩,
    ⟨347, false, ((mkRat (457753) 1000000))⟩,
    ⟨349, true, ((mkRat (45607) 250000))⟩,
    ⟨49, true, ((mkRat (315779) 1000000))⟩,
    ⟨147, true, ((mkRat (226723) 500000))⟩,
    ⟨149, true, ((mkRat (35463) 200000))⟩,
    ⟨789, true, ((mkRat (170581) 1000000))⟩,
    ⟨178, true, ((mkRat (7057) 15625))⟩,
    ⟨289, true, ((mkRat (268357) 1000000))⟩,
    ⟨489, false, ((mkRat (165901) 1000000))⟩,
    ⟨68, true, ((mkRat (48689) 200000))⟩,
    ⟨146, true, ((mkRat (863) 3125))⟩,
    ⟨126, false, ((mkRat (50001) 250000))⟩,
    ⟨138, true, ((mkRat (331439) 500000))⟩,
    ⟨26, true, ((mkRat (24437) 200000))⟩,
    ⟨267, true, ((mkRat (36421) 250000))⟩,
    ⟨268, true, ((mkRat (11021) 50000))⟩,
    ⟨346, true, ((mkRat (28503) 100000))⟩,
    ⟨249, true, ((mkRat (226263) 1000000))⟩,
    ⟨89, true, ((mkRat (114371) 500000))⟩,
    ⟨389, true, ((mkRat (132709) 500000))⟩,
    ⟨13, false, ((mkRat (27469) 40000))⟩,
    ⟨26, false, ((mkRat (61671) 200000))⟩,
    ⟨27, true, ((mkRat (360869) 1000000))⟩,
    ⟨38, true, ((mkRat (732389) 1000000))⟩,
    ⟨48, true, ((mkRat (637521) 1000000))⟩,
    ⟨124, true, ((mkRat (5777) 12500))⟩,
    ⟨128, true, ((mkRat (368217) 500000))⟩,
    ⟨148, true, ((mkRat (72663) 200000))⟩,
    ⟨248, true, ((mkRat (29381) 50000))⟩,
    ⟨348, true, ((mkRat (270423) 500000))⟩,
    ⟨478, true, ((mkRat (356581) 1000000))⟩,
    ⟨367, true, ((mkRat (15371) 100000))⟩,
    ⟨379, true, ((mkRat (90821) 500000))⟩,
    ⟨239, true, ((mkRat (53807) 250000))⟩]
theorem ppmp_node_rppmppStage0Records_eq : ppmp_node_rppmppStage0Records = ppmp_node_rppmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rppmppStage0Area0_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area1_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area2_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area3_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area4_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area5_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area6_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area7_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area8_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area9_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area10_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area11_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area12_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area13_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area14_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area15_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area16_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area17_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area18_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area19_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area20_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area21_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area22_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area23_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area24_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area25_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area26_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area27_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area28_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area29_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area30_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area31_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area32_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area33_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area34_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area35_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area36_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area37_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area38_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area39_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area40_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area41_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area42_checked :
    ppmp_node_rppmppStage0.area.checkSlice .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records (504,10) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Area_checked :
    ppmp_node_rppmppStage0.area.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 = true := by
  apply AreaStage.check_of_slices ppmp_node_rppmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 10)] ppmp_node_rppmppStage0Records_eq (by decide +kernel) ppmp_node_rppmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmppStage0Area0_checked, ppmp_node_rppmppStage0Area1_checked, ppmp_node_rppmppStage0Area2_checked, ppmp_node_rppmppStage0Area3_checked, ppmp_node_rppmppStage0Area4_checked, ppmp_node_rppmppStage0Area5_checked, ppmp_node_rppmppStage0Area6_checked, ppmp_node_rppmppStage0Area7_checked, ppmp_node_rppmppStage0Area8_checked, ppmp_node_rppmppStage0Area9_checked, ppmp_node_rppmppStage0Area10_checked, ppmp_node_rppmppStage0Area11_checked, ppmp_node_rppmppStage0Area12_checked, ppmp_node_rppmppStage0Area13_checked, ppmp_node_rppmppStage0Area14_checked, ppmp_node_rppmppStage0Area15_checked, ppmp_node_rppmppStage0Area16_checked, ppmp_node_rppmppStage0Area17_checked, ppmp_node_rppmppStage0Area18_checked, ppmp_node_rppmppStage0Area19_checked, ppmp_node_rppmppStage0Area20_checked, ppmp_node_rppmppStage0Area21_checked, ppmp_node_rppmppStage0Area22_checked, ppmp_node_rppmppStage0Area23_checked, ppmp_node_rppmppStage0Area24_checked, ppmp_node_rppmppStage0Area25_checked, ppmp_node_rppmppStage0Area26_checked, ppmp_node_rppmppStage0Area27_checked, ppmp_node_rppmppStage0Area28_checked, ppmp_node_rppmppStage0Area29_checked, ppmp_node_rppmppStage0Area30_checked, ppmp_node_rppmppStage0Area31_checked, ppmp_node_rppmppStage0Area32_checked, ppmp_node_rppmppStage0Area33_checked, ppmp_node_rppmppStage0Area34_checked, ppmp_node_rppmppStage0Area35_checked, ppmp_node_rppmppStage0Area36_checked, ppmp_node_rppmppStage0Area37_checked, ppmp_node_rppmppStage0Area38_checked, ppmp_node_rppmppStage0Area39_checked, ppmp_node_rppmppStage0Area40_checked, ppmp_node_rppmppStage0Area41_checked, ppmp_node_rppmppStage0Area42_checked]

theorem ppmp_node_rppmppStage0Factors0_checked :
    (listSlice ppmp_node_rppmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Factors1_checked :
    (listSlice ppmp_node_rppmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Factors2_checked :
    (listSlice ppmp_node_rppmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Factors3_checked :
    (listSlice ppmp_node_rppmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Factors4_checked :
    (listSlice ppmp_node_rppmppStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rppmppStage0Factors_checked : ppmp_node_rppmppStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rppmppStage0Factors0_checked, ppmp_node_rppmppStage0Factors1_checked, ppmp_node_rppmppStage0Factors2_checked, ppmp_node_rppmppStage0Factors3_checked, ppmp_node_rppmppStage0Factors4_checked]

def ppmp_node_rppmppStage0CutData1 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rppmppStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (73573) 125000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (209871) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut1_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0CutData1 = some ppmp_node_rppmppStage0CutBox1 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData2 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rppmppStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (27469) 40000)), ((mkRat (73573) 125000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (84253) 100000), 1), ((mkRat (209871) 500000), (mkRat (613113) 1000000)), ((mkRat (712829) 1000000), (mkRat (817307) 1000000)), ((mkRat (156619) 200000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut2_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox1 ppmp_node_rppmppStage0CutData2 = some ppmp_node_rppmppStage0CutBox2 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData3 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rppmppStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (27469) 40000)), ((mkRat (73573) 125000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (5417) 40000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (84253) 100000), 1), ((mkRat (209871) 500000), (mkRat (613113) 1000000)), ((mkRat (144609) 200000), (mkRat (817307) 1000000)), ((mkRat (440571) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut3_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox2 ppmp_node_rppmppStage0CutData3 = some ppmp_node_rppmppStage0CutBox3 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData4 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rppmppStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (311627) 500000)), ((mkRat (626163) 1000000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (5417) 40000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (613113) 1000000)), ((mkRat (144609) 200000), (mkRat (408623) 500000)), ((mkRat (440571) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut4_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox3 ppmp_node_rppmppStage0CutData4 = some ppmp_node_rppmppStage0CutBox4 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData5 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rppmppStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (289673) 500000)), ((mkRat (626163) 1000000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (206763) 1000000)), ((mkRat (5417) 40000), (mkRat (213467) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (613113) 1000000)), ((mkRat (184801) 250000), (mkRat (408623) 500000)), ((mkRat (919143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut5_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox4 ppmp_node_rppmppStage0CutData5 = some ppmp_node_rppmppStage0CutBox5 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData6 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rppmppStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (142503) 250000)), ((mkRat (626163) 1000000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (206763) 1000000)), ((mkRat (5417) 40000), (mkRat (11279) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (477017) 1000000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut6_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox5 ppmp_node_rppmppStage0CutData6 = some ppmp_node_rppmppStage0CutBox6 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData7 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rppmppStage0CutBox7 : Box := [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (206763) 1000000)), ((mkRat (5417) 40000), (mkRat (11279) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374687) 1000000), (mkRat (376213) 500000)), ((mkRat (143431) 1000000), (mkRat (714907) 1000000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (477017) 1000000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut7_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox6 ppmp_node_rppmppStage0CutData7 = some ppmp_node_rppmppStage0CutBox7 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData8 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rppmppStage0CutBox8 : Box := [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (26621) 31250)), ((mkRat (104233) 1000000), (mkRat (47661) 250000)), ((mkRat (5417) 40000), (mkRat (11279) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374687) 1000000), (mkRat (587671) 1000000)), ((mkRat (143431) 1000000), (mkRat (140199) 500000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (477017) 1000000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (256371) 500000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rppmppStage0Cut8_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox7 ppmp_node_rppmppStage0CutData8 = some ppmp_node_rppmppStage0CutBox8 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData9 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rppmppStage0CutBox9 : Box := [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (166023) 200000)), ((mkRat (104233) 1000000), (mkRat (47661) 250000)), ((mkRat (5417) 40000), (mkRat (11279) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (374687) 1000000), (mkRat (587671) 1000000)), ((mkRat (143431) 1000000), (mkRat (140199) 500000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (477017) 1000000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (47073) 100000), (mkRat (256371) 500000)), ((mkRat (820073) 1000000), (mkRat (863601) 1000000))]
theorem ppmp_node_rppmppStage0Cut9_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox8 ppmp_node_rppmppStage0CutData9 = some ppmp_node_rppmppStage0CutBox9 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData10 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rppmppStage0CutBox10 : Box := [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (166023) 200000)), ((mkRat (104233) 1000000), (mkRat (47661) 250000)), ((mkRat (5417) 40000), (mkRat (31229) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (491229) 1000000), (mkRat (587671) 1000000)), ((mkRat (143431) 1000000), (mkRat (140199) 500000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (57911) 125000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (497069) 1000000), (mkRat (256371) 500000)), ((mkRat (852669) 1000000), (mkRat (863601) 1000000))]
theorem ppmp_node_rppmppStage0Cut10_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox9 ppmp_node_rppmppStage0CutData10 = some ppmp_node_rppmppStage0CutBox10 := by
  decide +kernel

def ppmp_node_rppmppStage0CutData11 : List Cut := (ppmp_node_rppmppStage0.coordinate.updates.drop 50).take 1
def ppmp_node_rppmppStage0CutBox11 : Box := [((mkRat (410441) 1000000), (mkRat (23669) 50000)), ((mkRat (626163) 1000000), (mkRat (166023) 200000)), ((mkRat (104233) 1000000), (mkRat (47661) 250000)), ((mkRat (5417) 40000), (mkRat (31229) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (491229) 1000000), (mkRat (587671) 1000000)), ((mkRat (143431) 1000000), (mkRat (3821) 20000)), ((mkRat (938297) 1000000), 1), ((mkRat (440027) 1000000), (mkRat (57911) 125000)), ((mkRat (772207) 1000000), (mkRat (408623) 500000)), ((mkRat (968587) 1000000), 1), ((mkRat (497069) 1000000), (mkRat (256371) 500000)), ((mkRat (852669) 1000000), (mkRat (863601) 1000000))]
theorem ppmp_node_rppmppStage0Cut11_checked : fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0CutBox10 ppmp_node_rppmppStage0CutData11 = some ppmp_node_rppmppStage0CutBox11 := by
  decide +kernel

theorem ppmp_node_rppmppStage0Cuts_checked :
    fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0.coordinate.updates = some ppmp_node_rppmppStage0.coordinate.final := by
  let chunks := ppmp_node_rppmppStage0CutData1 ++ (ppmp_node_rppmppStage0CutData2 ++ (ppmp_node_rppmppStage0CutData3 ++ (ppmp_node_rppmppStage0CutData4 ++ (ppmp_node_rppmppStage0CutData5 ++ (ppmp_node_rppmppStage0CutData6 ++ (ppmp_node_rppmppStage0CutData7 ++ (ppmp_node_rppmppStage0CutData8 ++ (ppmp_node_rppmppStage0CutData9 ++ (ppmp_node_rppmppStage0CutData10 ++ (ppmp_node_rppmppStage0CutData11))))))))))
  have hUpdates : chunks = ppmp_node_rppmppStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rppmppStage0CutBox11 = ppmp_node_rppmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0Input updates = some ppmp_node_rppmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rppmppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rppmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rppmppStage0Cut1_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut2_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut3_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut4_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut5_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut6_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut7_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut8_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut9_checked (fastRefineBox_compose ppmp_node_rppmppStage0Cut10_checked (ppmp_node_rppmppStage0Cut11_checked))))))))))))

theorem ppmp_node_rppmppStage0Coordinate_checked :
    ppmp_node_rppmppStage0.coordinate.check .ppmp ppmp_node_rppmppStage0Input ppmp_node_rppmppStage0Facts4 ppmp_node_rppmppStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rppmppStage0Factors_checked ppmp_node_rppmppStage0Cuts_checked

theorem ppmp_node_rppmppStage0_checked : ppmp_node_rppmppStage0.check .ppmp ppmp_node_rppmppStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rppmppStage0Signs_checked ppmp_node_rppmppStage0Area_checked (ppmp_node_rppmppStage0Records_eq ▸ ppmp_node_rppmppStage0Coordinate_checked)

theorem ppmp_node_rppmppEnd_checked : ppmp_node_rppmppEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rppmppStage0_checked
  decide +kernel

def ppmp_node_rppmpp : Branch :=
  .coordinateEnd ppmp_node_rppmppEnd

theorem ppmp_node_rppmpp_checked : ppmp_node_rppmpp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true := by
  change ppmp_node_rppmppEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 8, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 7) true :: (initial .ppmp)))))) = true
  rw [ppmp_node_rppmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
