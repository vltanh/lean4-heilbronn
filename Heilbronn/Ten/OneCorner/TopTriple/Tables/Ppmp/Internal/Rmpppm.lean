module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (2617659597) 25000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [27, 8, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (22147) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 27, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 9, 5, 6, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (99457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 41, 39, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (64953) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [14, 41, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (101991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 19, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [20, 44, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [21, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (85451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [26, 0, 17, 7, 40], ⟨areaIndex (1, 4, 7), true, ((mkRat (12013) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [45, 39, 25, 4, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (320907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [45, 8, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [43, 12, 24, 44, 48, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (12653) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 45, 13, 44, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (117241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [49, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (14257) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 52, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (12941) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [49, 51, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (324187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 41, 1, 4, 46], ⟨areaIndex (3, 4, 6), true, ((mkRat (13601) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 41, 1, 7, 47, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (171451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 41, 1, 52, 17, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (27007) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 55, 42, 41, 12, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (132129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 50, 10, 41, 4, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (136167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 56, 9, 59, 4, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (13839) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (189421607373) 200000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (60785937631) 62500000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (11500019431) 25000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [4, 32], ⟨areaIndex (0, 4, 7), true, ((mkRat (674603) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (318129) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 57, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (73507) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 60, 53, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (141077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [46, 60, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (277) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 45, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [54, 66, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (17989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [49, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (21793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [26, 0, 17, 61, 40], ⟨areaIndex (1, 4, 7), true, ((mkRat (63063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [67, 53, 25, 4, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (33297) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [67, 52, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (62159) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [65, 62, 63, 66, 70, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (56673) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 67, 13, 66, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (59321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [71, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (59621) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 74, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (106121) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [71, 73, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (8399) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 60, 1, 4, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (22239) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 60, 1, 61, 69, 67], ⟨areaIndex (4, 6, 7), true, ((mkRat (90329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 60, 1, 74, 17, 71], ⟨areaIndex (4, 6, 9), true, ((mkRat (55013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 77, 64, 60, 62, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (139087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 72, 10, 60, 4, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (71143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 78, 9, 81, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (28117) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 80], ⟨areaIndex (0, 7, 8), true, ((mkRat (325087) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 79, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (148013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 82, 75, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (4471) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [68, 82, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (13939) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 67, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (75473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [76, 87, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (146201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [71, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (11003) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [88, 74, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (63207) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [86, 83, 84, 87, 76, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (57671) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 88, 13, 87, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (59489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [90, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (12029) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 93, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (21329) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [90, 92, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (42299) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 82, 1, 4, 89], ⟨areaIndex (3, 4, 6), true, ((mkRat (11171) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 82, 1, 61, 69, 88], ⟨areaIndex (4, 6, 7), true, ((mkRat (90439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 82, 1, 93, 17, 90], ⟨areaIndex (4, 6, 9), true, ((mkRat (11043) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 96, 85, 82, 83, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (140319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 91, 10, 82, 4, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (3583) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 97, 9, 100, 4, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (14101) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 99], ⟨areaIndex (0, 7, 8), true, ((mkRat (326319) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 98, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (29643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 101, 94, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (143473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [89, 101, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (27943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 88, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (151263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [95, 106, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (146701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [90, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (22049) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [107, 93, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (126853) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [105, 102, 103, 106, 95, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (57981) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 107, 13, 106, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (7441) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [109, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (241019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 112, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (427019) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [109, 111, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (338909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 101, 1, 4, 108], ⟨areaIndex (3, 4, 6), true, ((mkRat (27953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 101, 1, 61, 69, 107], ⟨areaIndex (4, 6, 7), true, ((mkRat (90463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 101, 1, 112, 17, 109], ⟨areaIndex (4, 6, 9), true, ((mkRat (55257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 115, 104, 101, 102, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (70273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 110, 10, 101, 4, 113], ⟨areaIndex (0, 4, 6), true, ((mkRat (5741) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 116, 9, 119, 4, 106], ⟨areaIndex (0, 3, 6), true, ((mkRat (56443) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 118], ⟨areaIndex (0, 7, 8), true, ((mkRat (163273) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 117, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (148257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 120, 113, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (3589) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [108, 120, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (111827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 107, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (37833) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [114, 125, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (18351) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [109, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (11029) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [126, 112, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (63473) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [124, 121, 122, 125, 114, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (116091) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 126, 13, 125, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (119073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [128, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (30139) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 131, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (53389) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [128, 130, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (339019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 120, 1, 4, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (22367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 120, 1, 61, 69, 126], ⟨areaIndex (4, 6, 7), true, ((mkRat (22617) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 120, 1, 131, 17, 128], ⟨areaIndex (4, 6, 9), true, ((mkRat (27633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 134, 123, 120, 121, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (8787) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 129, 10, 120, 4, 132], ⟨areaIndex (0, 4, 6), true, ((mkRat (143571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 135, 9, 138, 4, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (14113) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 137], ⟨areaIndex (0, 7, 8), true, ((mkRat (5103) 15625))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 136, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (74133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [4, 10, 139, 132, 33], ⟨areaIndex (0, 4, 6), true, ((mkRat (143579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [127, 139, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (55919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 126, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (151347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [133, 144, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (146831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [128, 0, 17, 4, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (1103) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [145, 131, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (25393) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [143, 140, 141, 144, 133, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (116117) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [4, 29, 145, 13, 144, 27, 35], ⟨areaIndex (3, 8, 9), true, ((mkRat (119077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [147, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (241131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 150, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (427131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [147, 149, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (169521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [30, 15, 139, 1, 4, 146], ⟨areaIndex (3, 4, 6), true, ((mkRat (699) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [30, 15, 139, 1, 61, 69, 145], ⟨areaIndex (4, 6, 7), true, ((mkRat (180939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 139, 1, 150, 17, 147], ⟨areaIndex (4, 6, 9), true, ((mkRat (13817) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [31, 153, 142, 139, 140, 23, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (140601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 148, 10, 139, 4, 151], ⟨areaIndex (0, 4, 6), true, ((mkRat (143581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 154, 9, 157, 4, 144], ⟨areaIndex (0, 3, 6), true, ((mkRat (28227) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [9, 10, 156], ⟨areaIndex (0, 7, 8), true, ((mkRat (326601) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 155, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (37067) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [146, 158, 15, 4, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (111841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 145, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (3027) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [152, 162, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (29367) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [163, 150, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (126969) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [161, 159, 160, 162, 152, 9, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (116123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [164, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (48227) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 166, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (85427) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [164, 149, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (169523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [33, 165, 10, 158, 4, 167], ⟨areaIndex (0, 4, 6), true, ((mkRat (4487) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [35, 154, 9, 169, 4, 162], ⟨areaIndex (0, 3, 6), true, ((mkRat (112909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [36, 27, 13, 166, 162, 163, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (53437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 4, 163, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (151351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [168, 172, 23, 4, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (36709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [173, 166, 26, 4, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (12697) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [174, 4, 34], ⟨areaIndex (0, 4, 9), true, ((mkRat (15071) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [174, 4, 40], ⟨areaIndex (0, 3, 9), true, ((mkRat (254041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [27, 175, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (6674) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [30, 15, 170, 1, 175, 17, 174], ⟨areaIndex (4, 6, 9), true, ((mkRat (110537) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [27, 178, 28], ⟨areaIndex (4, 6, 8), true, ((mkRat (296537) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 177 (0, 4, 8) false, [((mkRat (-6674) 15625), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 18 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 22 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 179 (4, 6, 8) true, [((mkRat (-296537) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 171 (3, 7, 9) true, [((mkRat (-53437) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 174 (3, 4, 9) false, [((mkRat (-112697) 100000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 10 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 11 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 170 (0, 3, 6) true, [((mkRat (-112909) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 176 (0, 3, 9) true, [((mkRat (-254041) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 40 (0, 4, 9) false, [((mkRat (141499) 250000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1307) 2000)), ⟨.record 23, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (279) 1000)⟩, ⟨.record 177, (mkRat (6674) 15625)⟩, ⟨.record 172, (mkRat (151351) 1000000)⟩, ⟨.record 38, (mkRat (11500019431) 25000000000)⟩, ⟨.record 4, (mkRat (189421607373) 200000000000)⟩, ⟨.record 35, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 31, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-55249489) 25000000), []), ((mkRat (55249489) 25000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-55249489) 25000000), [3, 9]), ((mkRat (55249489) 25000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (492447) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (57493) 200000))⟩,
    ⟨4, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨5, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨6, 0, false, ((mkRat (193127) 200000))⟩,
    ⟨7, 7, true, ((mkRat (104243) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (415439) 500000))⟩,
    ⟨9, 7, false, ((mkRat (588683) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (789939) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (46023) 125000))⟩,
    ⟨12, 13, true, ((mkRat (9059) 20000))⟩,
    ⟨13, 7, true, ((mkRat (24523) 200000))⟩,
    ⟨14, 6, true, ((mkRat (153381) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (39651) 250000))⟩,
    ⟨16, 7, true, ((mkRat (809) 6250))⟩,
    ⟨17, 13, true, ((mkRat (273229) 500000))⟩,
    ⟨18, 12, false, ((mkRat (763353) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (116659) 500000))⟩,
    ⟨19, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨20, 11, true, ((mkRat (33967) 50000))⟩,
    ⟨21, 8, true, ((mkRat (812321) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (398597) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (492557) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (108799) 125000))⟩,
    ⟨4, 9, true, ((mkRat (143757) 500000))⟩,
    ⟨4, 10, false, ((mkRat (163441) 200000))⟩,
    ⟨5, 9, false, ((mkRat (306493) 500000))⟩,
    ⟨6, 0, false, ((mkRat (965529) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (817197) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (29433) 50000))⟩,
    ⟨13, 7, true, ((mkRat (693) 5000))⟩,
    ⟨14, 6, true, ((mkRat (40317) 250000))⟩,
    ⟨15, 6, true, ((mkRat (165361) 1000000))⟩,
    ⟨18, 12, false, ((mkRat (95413) 125000))⟩,
    ⟨20, 11, true, ((mkRat (169843) 250000))⟩,
    ⟨21, 8, true, ((mkRat (203083) 250000))⟩,
    ⟨0, 2, true, ((mkRat (3339) 31250))⟩,
    ⟨2, 3, true, ((mkRat (301) 3125))⟩,
    ⟨3, 1, false, ((mkRat (435189) 500000))⟩,
    ⟨4, 9, true, ((mkRat (290119) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (12754) 15625))⟩,
    ⟨5, 9, false, ((mkRat (306233) 500000))⟩,
    ⟨6, 0, false, ((mkRat (482731) 500000))⟩,
    ⟨8, 6, false, ((mkRat (816067) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (588107) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (435411) 500000))⟩,
    ⟨12, 12, true, ((mkRat (18459) 50000))⟩,
    ⟨13, 7, true, ((mkRat (70487) 500000))⟩,
    ⟨15, 6, true, ((mkRat (1041) 6250))⟩,
    ⟨17, 13, true, ((mkRat (68441) 125000))⟩,
    ⟨18, 12, false, ((mkRat (763263) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (116651) 500000))⟩,
    ⟨19, 3, false, ((mkRat (44853) 200000))⟩,
    ⟨20, 11, true, ((mkRat (341251) 500000))⟩,
    ⟨21, 8, true, ((mkRat (406633) 500000))⟩],
    [((mkRat (410543) 1000000), (mkRat (482731) 500000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (816067) 1000000)), ((mkRat (70487) 500000), (mkRat (588107) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (341251) 500000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]⟩⟩

def ppmp_node_rmpppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (24708031617) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-184728607787) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-6933636729) 200000000000)),
    .box (0, 4, 9) false ((mkRat (-17388510417) 100000000000)),
    .box (0, 7, 9) true ((mkRat (2218673011) 100000000000)),
    .box (1, 2, 9) true ((mkRat (1832824473) 250000000000)),
    .box (2, 7, 9) true ((mkRat (18658289379) 1000000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (94767852697) 100000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (67591131251) 100000000000))),
    (.floor (0, 4, 9) false, ((mkRat (17388510417) 100000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (32831141) 312500000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (482731) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (96651211) 97656250))),
    (.cap (0, 3, 7) true .box, ((mkRat (8212033663) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (29605352177) 31250000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (649512387) 781250000))),
    (.cap (0, 4, 7) false .box, ((mkRat (3037674181) 3125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (1172683449) 1562500000))),
    (.cap (2, 3, 4) true .box, ((mkRat (335962414327) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (89241577) 195312500)))], #[⟨.relation (.fan (0, 4, 8) 9), [26, 7, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (71977) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [35, 26, 12], ⟨areaIndex (0, 4, 9), false, ((mkRat (282259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [3, 8, 4, 5, 34], ⟨areaIndex (0, 3, 6), true, ((mkRat (19913) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [3, 9, 40, 38, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (32713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [13, 40, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (102121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 18, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (72019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 43, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (135449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [20, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (171443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [25, 0, 16, 6, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (7917) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [44, 38, 24, 3, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (6443) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [44, 7, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (114897) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [42, 11, 23, 43, 47, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (101473) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 44, 12, 43, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (117407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (231199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 51, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (417199) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [48, 50, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (40663) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 40, 1, 3, 45], ⟨areaIndex (3, 4, 6), true, ((mkRat (108967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 40, 1, 6, 46, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (22553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 40, 1, 51, 16, 48], ⟨areaIndex (4, 6, 9), true, ((mkRat (108421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 54, 41, 40, 11, 22, 24], ⟨areaIndex (6, 7, 8), true, ((mkRat (13219) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 49, 9, 40, 3, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (34219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 55, 8, 58, 3, 43], ⟨areaIndex (0, 3, 6), true, ((mkRat (110949) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (94767852697) 100000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (3037674181) 3125000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (89241577) 195312500))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [3, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (84799) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [8, 9, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (31819) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 56, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (294421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [3, 9, 59, 52, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (141889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [45, 59, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (27747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 44, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (149913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [53, 65, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (72253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [48, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (175051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [25, 0, 16, 60, 39], ⟨areaIndex (1, 4, 7), true, ((mkRat (3177) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [66, 52, 24, 3, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (41753) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [66, 51, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (125037) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [64, 61, 62, 65, 69, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (56847) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 66, 12, 65, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (23767) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [70, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (241339) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 73, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (427339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [70, 72, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (42109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 59, 1, 3, 67], ⟨areaIndex (3, 4, 6), true, ((mkRat (111403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 59, 1, 60, 68, 66], ⟨areaIndex (4, 6, 7), true, ((mkRat (22733) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 59, 1, 73, 16, 70], ⟨areaIndex (4, 6, 9), true, ((mkRat (883) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 76, 63, 59, 61, 22, 24], ⟨areaIndex (6, 7, 8), true, ((mkRat (69599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 71, 9, 59, 3, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (35769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 77, 8, 80, 3, 65], ⟨areaIndex (0, 3, 6), true, ((mkRat (112733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [8, 9, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (162599) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 78, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (2371) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [3, 9, 81, 74, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (143881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [67, 81, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (55863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 66, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (151167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [75, 86, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (146783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [70, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (176721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [87, 73, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (12711) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [85, 82, 83, 86, 75, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (115697) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 87, 12, 86, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (119173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [89, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (60853) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 92, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (107353) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [89, 91, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (339283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 81, 1, 3, 88], ⟨areaIndex (3, 4, 6), true, ((mkRat (111921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 81, 1, 60, 68, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (45521) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 81, 1, 92, 16, 89], ⟨areaIndex (4, 6, 9), true, ((mkRat (55387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 95, 84, 81, 82, 22, 24], ⟨areaIndex (6, 7, 8), true, ((mkRat (35111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 90, 9, 81, 3, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (2252) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 96, 8, 99, 3, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (113081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [8, 9, 98], ⟨areaIndex (0, 7, 8), true, ((mkRat (81611) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 97, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (148387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [3, 9, 100, 93, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (72143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [88, 100, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (22397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 87, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (75741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [94, 105, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (1841) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [89, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (177063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [106, 92, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (31887) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [104, 101, 102, 105, 94, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (29079) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 106, 12, 105, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (119251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [108, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (4877) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 111, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (8597) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [108, 110, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (339799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 100, 1, 3, 107], ⟨areaIndex (3, 4, 6), true, ((mkRat (4481) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 100, 1, 60, 68, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (45533) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 100, 1, 111, 16, 108], ⟨areaIndex (4, 6, 9), true, ((mkRat (55429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 114, 103, 100, 101, 22, 24], ⟨areaIndex (6, 7, 8), true, ((mkRat (5627) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 109, 9, 100, 3, 112], ⟨areaIndex (0, 4, 6), true, ((mkRat (72169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 115, 8, 118, 3, 105], ⟨areaIndex (0, 3, 6), true, ((mkRat (2829) 25000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [8, 9, 117], ⟨areaIndex (0, 7, 8), true, ((mkRat (13067) 40000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 116, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (148429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [3, 9, 119, 112, 32], ⟨areaIndex (0, 4, 6), true, ((mkRat (72187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [107, 119, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (2801) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 106, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (151551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [113, 124, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (147387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [108, 0, 16, 3, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (35427) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [125, 111, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (127641) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [123, 120, 121, 124, 113, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (23289) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 125, 12, 124, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (29817) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [127, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (243943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 130, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (429943) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [127, 129, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (339909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 14, 119, 1, 3, 126], ⟨areaIndex (3, 4, 6), true, ((mkRat (7003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 119, 1, 60, 68, 125], ⟨areaIndex (4, 6, 7), true, ((mkRat (91071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 119, 1, 130, 16, 127], ⟨areaIndex (4, 6, 9), true, ((mkRat (27719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [30, 133, 122, 119, 120, 22, 24], ⟨areaIndex (6, 7, 8), true, ((mkRat (140721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 128, 9, 119, 3, 131], ⟨areaIndex (0, 4, 6), true, ((mkRat (28877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 134, 8, 137, 3, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (56589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [8, 9, 136], ⟨areaIndex (0, 7, 8), true, ((mkRat (326721) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 135, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (74219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [126, 138, 14, 3, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (112051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 125, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (75783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [132, 142, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (14741) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [143, 130, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (127661) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [141, 139, 140, 142, 132, 8, 34], ⟨areaIndex (3, 6, 8), true, ((mkRat (116471) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 143, 12, 142, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (119271) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [144, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (243963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 147, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (429963) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [144, 146, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (84983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 14, 138, 1, 60, 68, 143], ⟨areaIndex (4, 6, 7), true, ((mkRat (2846) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [32, 145, 9, 138, 3, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (28879) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [34, 150, 8, 151, 3, 142], ⟨areaIndex (0, 3, 6), true, ((mkRat (56591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 143, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (151569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 153, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (29483) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [154, 147, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (25533) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 28, 154, 12, 153, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (14909) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [155, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (243967) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [155, 156, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (339937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [29, 14, 152, 1, 157, 16, 155], ⟨areaIndex (4, 6, 9), true, ((mkRat (110881) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [26, 159, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (296881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 3, 154, 2, 36], ⟨areaIndex (0, 3, 7), true, ((mkRat (15157) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [158, 161, 22, 3, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (18427) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [162, 157, 25, 3, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (63833) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 3, 33], ⟨areaIndex (0, 4, 9), true, ((mkRat (3812) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 3, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (255413) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [26, 164, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (26873) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 166 (0, 4, 8) false, [((mkRat (-26873) 62500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 24 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 21 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 160 (4, 6, 8) true, [((mkRat (-296881) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 163 (3, 4, 9) false, [((mkRat (-563833) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 10 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 165 (0, 3, 9) true, [((mkRat (-255413) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 39 (0, 4, 9) false, [((mkRat (282259) 500000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (6557) 10000)), ⟨.record 22, (mkRat (93) 1000)⟩, ⟨.record 24, (mkRat (279) 1000)⟩, ⟨.record 166, (mkRat (26873) 62500)⟩, ⟨.record 161, (mkRat (15157) 100000)⟩, ⟨.record 37, (mkRat (89241577) 195312500)⟩, ⟨.record 3, (mkRat (94767852697) 100000000000)⟩, ⟨.record 34, (mkRat (3037674181) 3125000000)⟩⟩, false, ⟨.record 30, (mkRat (96651211) 97656250)⟩⟩, [((mkRat (-3463321) 1562500), []), ((mkRat (3463321) 1562500), [2, 3]), ((mkRat (-96651211) 97656250), [2, 8]), ((mkRat (-3463321) 1562500), [3, 9]), ((mkRat (3463321) 1562500), [8]), ((mkRat (96651211) 97656250), [9])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (12457) 31250))⟩,
    ⟨1, 10, true, ((mkRat (247853) 500000))⟩,
    ⟨2, 0, true, ((mkRat (414687) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (869623) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (4551) 15625))⟩,
    ⟨4, 10, false, ((mkRat (816067) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (153091) 250000))⟩,
    ⟨6, 0, false, ((mkRat (96317) 100000))⟩,
    ⟨7, 6, false, ((mkRat (81603) 100000))⟩,
    ⟨8, 7, false, ((mkRat (587521) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (217697) 250000))⟩,
    ⟨10, 12, true, ((mkRat (369993) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (17689) 125000))⟩,
    ⟨12, 6, true, ((mkRat (166927) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (550359) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (379903) 500000))⟩,
    ⟨15, 11, true, ((mkRat (682603) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (407051) 500000))⟩,
    ⟨0, 2, true, ((mkRat (53471) 500000))⟩,
    ⟨1, 10, true, ((mkRat (123929) 250000))⟩,
    ⟨2, 3, true, ((mkRat (24139) 250000))⟩,
    ⟨3, 1, false, ((mkRat (869073) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (291361) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (203999) 250000))⟩,
    ⟨5, 9, false, ((mkRat (612199) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (963127) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (12749) 15625))⟩,
    ⟨8, 7, false, ((mkRat (117469) 200000))⟩,
    ⟨9, 13, false, ((mkRat (870733) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (9257) 25000))⟩,
    ⟨11, 7, true, ((mkRat (35409) 250000))⟩,
    ⟨12, 6, true, ((mkRat (167037) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (68803) 125000))⟩,
    ⟨14, 12, false, ((mkRat (759793) 1000000))⟩,
    ⟨17, 2, false, ((mkRat (116551) 500000))⟩,
    ⟨17, 3, false, ((mkRat (224183) 1000000))⟩,
    ⟨15, 11, true, ((mkRat (21341) 31250))⟩,
    ⟨16, 8, true, ((mkRat (407157) 500000))⟩,
    ⟨0, 1, true, ((mkRat (199483) 500000))⟩,
    ⟨0, 2, true, ((mkRat (10701) 100000))⟩,
    ⟨1, 10, true, ((mkRat (495907) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (414839) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (868857) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (291499) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (815911) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (612153) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (481483) 500000))⟩,
    ⟨7, 6, false, ((mkRat (407947) 500000))⟩,
    ⟨8, 7, false, ((mkRat (18353) 31250))⟩,
    ⟨9, 13, false, ((mkRat (435359) 500000))⟩,
    ⟨10, 12, true, ((mkRat (92579) 250000))⟩,
    ⟨11, 7, true, ((mkRat (141691) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (167069) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (550453) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (759719) 1000000))⟩,
    ⟨17, 3, false, ((mkRat (56031) 250000))⟩,
    ⟨15, 11, true, ((mkRat (341513) 500000))⟩,
    ⟨16, 8, true, ((mkRat (16287) 20000))⟩],
    [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]⟩⟩

def ppmp_node_rmpppmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmpppmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmpppmStage0SignData1 : List SignStep := (ppmp_node_rmpppmStage0.signs.drop 0).take 8
def ppmp_node_rmpppmStage0Facts1 : List SFact := ppmp_node_rmpppmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage0Facts0
theorem ppmp_node_rmpppmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts0 ppmp_node_rmpppmStage0SignData1 = some ppmp_node_rmpppmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmpppmStage0SignData2 : List SignStep := (ppmp_node_rmpppmStage0.signs.drop 8).take 8
def ppmp_node_rmpppmStage0Facts2 : List SFact := ppmp_node_rmpppmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage0Facts1
theorem ppmp_node_rmpppmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts1 ppmp_node_rmpppmStage0SignData2 = some ppmp_node_rmpppmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmpppmStage0SignData3 : List SignStep := (ppmp_node_rmpppmStage0.signs.drop 16).take 5
def ppmp_node_rmpppmStage0Facts3 : List SFact := ppmp_node_rmpppmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage0Facts2
theorem ppmp_node_rmpppmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts2 ppmp_node_rmpppmStage0SignData3 = some ppmp_node_rmpppmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts0 ppmp_node_rmpppmStage0.signs = some ppmp_node_rmpppmStage0Facts3 := by
  let chunks := ppmp_node_rmpppmStage0SignData1 ++ (ppmp_node_rmpppmStage0SignData2 ++ (ppmp_node_rmpppmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmpppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts0 steps = some ppmp_node_rmpppmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmStage0Signs1_checked (replaySigns_compose ppmp_node_rmpppmStage0Signs2_checked (ppmp_node_rmpppmStage0Signs3_checked)))

theorem ppmp_node_rmpppmStage0Seeds0_checked :
    (listSlice ppmp_node_rmpppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Seeds1_checked :
    (listSlice ppmp_node_rmpppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Seeds2_checked :
    (listSlice ppmp_node_rmpppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Seeds3_checked :
    (listSlice ppmp_node_rmpppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Seeds4_checked :
    (listSlice ppmp_node_rmpppmStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Seeds_checked : ppmp_node_rmpppmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage0Seeds0_checked, ppmp_node_rmpppmStage0Seeds1_checked, ppmp_node_rmpppmStage0Seeds2_checked, ppmp_node_rmpppmStage0Seeds3_checked, ppmp_node_rmpppmStage0Seeds4_checked]

def ppmp_node_rmpppmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (2617659597) 25000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨48, true, ((mkRat (22147) 62500))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨36, true, ((mkRat (99457) 1000000))⟩,
    ⟨46, true, ((mkRat (64953) 500000))⟩,
    ⟨346, true, ((mkRat (101991) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨134, true, ((mkRat (85451) 500000))⟩,
    ⟨147, true, ((mkRat (12013) 100000))⟩,
    ⟨348, true, ((mkRat (320907) 1000000))⟩,
    ⟨349, true, ((mkRat (56973) 500000))⟩,
    ⟨368, true, ((mkRat (12653) 125000))⟩,
    ⟨389, true, ((mkRat (117241) 1000000))⟩,
    ⟨49, true, ((mkRat (14257) 62500))⟩,
    ⟨48, true, ((mkRat (12941) 31250))⟩,
    ⟨348, true, ((mkRat (324187) 1000000))⟩,
    ⟨346, true, ((mkRat (13601) 125000))⟩,
    ⟨467, true, ((mkRat (171451) 1000000))⟩,
    ⟨469, true, ((mkRat (27007) 250000))⟩,
    ⟨678, true, ((mkRat (132129) 1000000))⟩,
    ⟨46, true, ((mkRat (136167) 1000000))⟩,
    ⟨36, true, ((mkRat (13839) 125000))⟩,
    ⟨47, true, ((mkRat (674603) 1000000))⟩,
    ⟨78, true, ((mkRat (318129) 1000000))⟩,
    ⟨468, true, ((mkRat (73507) 250000))⟩,
    ⟨46, true, ((mkRat (141077) 1000000))⟩,
    ⟨346, true, ((mkRat (277) 2500))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (17989) 125000))⟩,
    ⟨134, true, ((mkRat (21793) 125000))⟩,
    ⟨147, true, ((mkRat (63063) 500000))⟩,
    ⟨348, true, ((mkRat (33297) 100000))⟩,
    ⟨349, true, ((mkRat (62159) 500000))⟩,
    ⟨368, true, ((mkRat (56673) 500000))⟩,
    ⟨389, true, ((mkRat (59321) 500000))⟩,
    ⟨49, true, ((mkRat (59621) 250000))⟩,
    ⟨48, true, ((mkRat (106121) 250000))⟩,
    ⟨348, true, ((mkRat (8399) 25000))⟩,
    ⟨346, true, ((mkRat (22239) 200000))⟩,
    ⟨467, true, ((mkRat (90329) 500000))⟩,
    ⟨469, true, ((mkRat (55013) 500000))⟩,
    ⟨678, true, ((mkRat (139087) 1000000))⟩,
    ⟨46, true, ((mkRat (71143) 500000))⟩,
    ⟨36, true, ((mkRat (28117) 250000))⟩,
    ⟨78, true, ((mkRat (325087) 1000000))⟩,
    ⟨468, true, ((mkRat (148013) 500000))⟩,
    ⟨46, true, ((mkRat (4471) 31250))⟩,
    ⟨346, true, ((mkRat (13939) 125000))⟩,
    ⟨37, true, ((mkRat (75473) 500000))⟩,
    ⟨347, true, ((mkRat (146201) 1000000))⟩,
    ⟨134, true, ((mkRat (11003) 62500))⟩,
    ⟨349, true, ((mkRat (63207) 500000))⟩,
    ⟨368, true, ((mkRat (57671) 500000))⟩,
    ⟨389, true, ((mkRat (59489) 500000))⟩,
    ⟨49, true, ((mkRat (12029) 50000))⟩,
    ⟨48, true, ((mkRat (21329) 50000))⟩,
    ⟨348, true, ((mkRat (42299) 125000))⟩,
    ⟨346, true, ((mkRat (11171) 100000))⟩,
    ⟨467, true, ((mkRat (90439) 500000))⟩,
    ⟨469, true, ((mkRat (11043) 100000))⟩,
    ⟨678, true, ((mkRat (140319) 1000000))⟩,
    ⟨46, true, ((mkRat (3583) 25000))⟩,
    ⟨36, true, ((mkRat (14101) 125000))⟩,
    ⟨78, true, ((mkRat (326319) 1000000))⟩,
    ⟨468, true, ((mkRat (29643) 100000))⟩,
    ⟨46, true, ((mkRat (143473) 1000000))⟩,
    ⟨346, true, ((mkRat (27943) 250000))⟩,
    ⟨37, true, ((mkRat (151263) 1000000))⟩,
    ⟨347, true, ((mkRat (146701) 1000000))⟩,
    ⟨134, true, ((mkRat (22049) 125000))⟩,
    ⟨349, true, ((mkRat (126853) 1000000))⟩,
    ⟨368, true, ((mkRat (57981) 500000))⟩,
    ⟨389, true, ((mkRat (7441) 62500))⟩,
    ⟨49, true, ((mkRat (241019) 1000000))⟩,
    ⟨48, true, ((mkRat (427019) 1000000))⟩,
    ⟨348, true, ((mkRat (338909) 1000000))⟩,
    ⟨346, true, ((mkRat (27953) 250000))⟩,
    ⟨467, true, ((mkRat (90463) 500000))⟩,
    ⟨469, true, ((mkRat (55257) 500000))⟩,
    ⟨678, true, ((mkRat (70273) 500000))⟩,
    ⟨46, true, ((mkRat (5741) 40000))⟩,
    ⟨36, true, ((mkRat (56443) 500000))⟩,
    ⟨78, true, ((mkRat (163273) 500000))⟩,
    ⟨468, true, ((mkRat (148257) 500000))⟩,
    ⟨46, true, ((mkRat (3589) 25000))⟩,
    ⟨346, true, ((mkRat (111827) 1000000))⟩,
    ⟨37, true, ((mkRat (37833) 250000))⟩,
    ⟨347, true, ((mkRat (18351) 125000))⟩,
    ⟨134, true, ((mkRat (11029) 62500))⟩,
    ⟨349, true, ((mkRat (63473) 500000))⟩,
    ⟨368, true, ((mkRat (116091) 1000000))⟩,
    ⟨389, true, ((mkRat (119073) 1000000))⟩,
    ⟨49, true, ((mkRat (30139) 125000))⟩,
    ⟨48, true, ((mkRat (53389) 125000))⟩,
    ⟨348, true, ((mkRat (339019) 1000000))⟩,
    ⟨346, true, ((mkRat (22367) 200000))⟩,
    ⟨467, true, ((mkRat (22617) 125000))⟩,
    ⟨469, true, ((mkRat (27633) 250000))⟩,
    ⟨678, true, ((mkRat (8787) 62500))⟩,
    ⟨46, true, ((mkRat (143571) 1000000))⟩,
    ⟨36, true, ((mkRat (14113) 125000))⟩,
    ⟨78, true, ((mkRat (5103) 15625))⟩,
    ⟨468, true, ((mkRat (74133) 250000))⟩,
    ⟨46, true, ((mkRat (143579) 1000000))⟩,
    ⟨346, true, ((mkRat (55919) 500000))⟩,
    ⟨37, true, ((mkRat (151347) 1000000))⟩,
    ⟨347, true, ((mkRat (146831) 1000000))⟩,
    ⟨134, true, ((mkRat (1103) 6250))⟩,
    ⟨349, true, ((mkRat (25393) 200000))⟩,
    ⟨368, true, ((mkRat (116117) 1000000))⟩,
    ⟨389, true, ((mkRat (119077) 1000000))⟩,
    ⟨49, true, ((mkRat (241131) 1000000))⟩,
    ⟨48, true, ((mkRat (427131) 1000000))⟩,
    ⟨348, true, ((mkRat (169521) 500000))⟩,
    ⟨346, true, ((mkRat (699) 6250))⟩,
    ⟨467, true, ((mkRat (180939) 1000000))⟩,
    ⟨469, true, ((mkRat (13817) 125000))⟩,
    ⟨678, true, ((mkRat (140601) 1000000))⟩,
    ⟨46, true, ((mkRat (143581) 1000000))⟩,
    ⟨36, true, ((mkRat (28227) 250000))⟩,
    ⟨78, true, ((mkRat (326601) 1000000))⟩,
    ⟨468, true, ((mkRat (37067) 125000))⟩,
    ⟨346, true, ((mkRat (111841) 1000000))⟩,
    ⟨37, true, ((mkRat (3027) 20000))⟩,
    ⟨347, true, ((mkRat (29367) 200000))⟩,
    ⟨349, true, ((mkRat (126969) 1000000))⟩,
    ⟨368, true, ((mkRat (116123) 1000000))⟩,
    ⟨49, true, ((mkRat (48227) 200000))⟩,
    ⟨48, true, ((mkRat (85427) 200000))⟩,
    ⟨348, true, ((mkRat (169523) 500000))⟩,
    ⟨46, true, ((mkRat (4487) 31250))⟩,
    ⟨36, true, ((mkRat (112909) 1000000))⟩,
    ⟨379, true, ((mkRat (53437) 500000))⟩,
    ⟨37, true, ((mkRat (151351) 1000000))⟩,
    ⟨347, true, ((mkRat (36709) 250000))⟩,
    ⟨349, true, ((mkRat (12697) 100000))⟩,
    ⟨49, true, ((mkRat (15071) 62500))⟩,
    ⟨39, true, ((mkRat (254041) 500000))⟩,
    ⟨48, true, ((mkRat (6674) 15625))⟩,
    ⟨469, true, ((mkRat (110537) 1000000))⟩,
    ⟨468, true, ((mkRat (296537) 1000000))⟩]
theorem ppmp_node_rmpppmStage0Records_eq : ppmp_node_rmpppmStage0Records = ppmp_node_rmpppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmStage0Area0_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area1_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area2_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area3_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area4_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area5_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area6_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area7_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area8_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area9_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area10_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area11_checked :
    ppmp_node_rmpppmStage0.area.checkSlice .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records (132,9) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Area_checked :
    ppmp_node_rmpppmStage0.area.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 9)] ppmp_node_rmpppmStage0Records_eq (by decide +kernel) ppmp_node_rmpppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage0Area0_checked, ppmp_node_rmpppmStage0Area1_checked, ppmp_node_rmpppmStage0Area2_checked, ppmp_node_rmpppmStage0Area3_checked, ppmp_node_rmpppmStage0Area4_checked, ppmp_node_rmpppmStage0Area5_checked, ppmp_node_rmpppmStage0Area6_checked, ppmp_node_rmpppmStage0Area7_checked, ppmp_node_rmpppmStage0Area8_checked, ppmp_node_rmpppmStage0Area9_checked, ppmp_node_rmpppmStage0Area10_checked, ppmp_node_rmpppmStage0Area11_checked]

theorem ppmp_node_rmpppmStage0Factors0_checked :
    (listSlice ppmp_node_rmpppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Factors1_checked :
    (listSlice ppmp_node_rmpppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Factors2_checked :
    (listSlice ppmp_node_rmpppmStage0.coordinate.factors (16,6)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Factors_checked : ppmp_node_rmpppmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage0Factors0_checked, ppmp_node_rmpppmStage0Factors1_checked, ppmp_node_rmpppmStage0Factors2_checked]

def ppmp_node_rmpppmStage0CutData1 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmStage0CutBox1 : Box := [((mkRat (410441) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (492447) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmpppmStage0Cut1_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0CutData1 = some ppmp_node_rmpppmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData2 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (38313) 62500)), ((mkRat (492447) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmpppmStage0Cut2_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox1 ppmp_node_rmpppmStage0CutData2 = some ppmp_node_rmpppmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData3 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415439) 500000)), ((mkRat (104243) 1000000), (mkRat (588683) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (38313) 62500)), ((mkRat (492447) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (789939) 1000000)), ((mkRat (211741) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut3_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox2 ppmp_node_rmpppmStage0CutData3 = some ppmp_node_rmpppmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData4 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39651) 250000), (mkRat (415439) 500000)), ((mkRat (24523) 200000), (mkRat (588683) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (38313) 62500)), ((mkRat (492447) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (46023) 125000), (mkRat (789939) 1000000)), ((mkRat (9059) 20000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut4_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox3 ppmp_node_rmpppmStage0CutData4 = some ppmp_node_rmpppmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData5 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39651) 250000), (mkRat (415439) 500000)), ((mkRat (809) 6250), (mkRat (588683) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (38313) 62500)), ((mkRat (492447) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (46023) 125000), (mkRat (763353) 1000000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut5_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox4 ppmp_node_rmpppmStage0CutData5 = some ppmp_node_rmpppmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData6 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (193127) 200000)), ((mkRat (398597) 1000000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39651) 250000), (mkRat (415439) 500000)), ((mkRat (809) 6250), (mkRat (588683) 1000000)), ((mkRat (812321) 1000000), 1), ((mkRat (57493) 200000), (mkRat (38313) 62500)), ((mkRat (492557) 1000000), (mkRat (408623) 500000)), ((mkRat (33967) 50000), 1), ((mkRat (46023) 125000), (mkRat (763353) 1000000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut6_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox5 ppmp_node_rmpppmStage0CutData6 = some ppmp_node_rmpppmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData7 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppmStage0CutBox7 : Box := [((mkRat (410543) 1000000), (mkRat (193127) 200000)), ((mkRat (398597) 1000000), (mkRat (108799) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (39651) 250000), (mkRat (415439) 500000)), ((mkRat (809) 6250), (mkRat (588683) 1000000)), ((mkRat (812321) 1000000), 1), ((mkRat (143757) 500000), (mkRat (306493) 500000)), ((mkRat (492557) 1000000), (mkRat (163441) 200000)), ((mkRat (33967) 50000), 1), ((mkRat (46023) 125000), (mkRat (763353) 1000000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut7_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox6 ppmp_node_rmpppmStage0CutData7 = some ppmp_node_rmpppmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData8 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppmStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (965529) 1000000)), ((mkRat (398597) 1000000), (mkRat (108799) 125000)), ((mkRat (104243) 1000000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (40317) 250000), (mkRat (817197) 1000000)), ((mkRat (693) 5000), (mkRat (29433) 50000)), ((mkRat (812321) 1000000), 1), ((mkRat (143757) 500000), (mkRat (306493) 500000)), ((mkRat (492557) 1000000), (mkRat (163441) 200000)), ((mkRat (33967) 50000), 1), ((mkRat (46023) 125000), (mkRat (763353) 1000000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut8_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox7 ppmp_node_rmpppmStage0CutData8 = some ppmp_node_rmpppmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData9 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppmStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (965529) 1000000)), ((mkRat (398597) 1000000), (mkRat (108799) 125000)), ((mkRat (3339) 31250), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (165361) 1000000), (mkRat (817197) 1000000)), ((mkRat (693) 5000), (mkRat (29433) 50000)), ((mkRat (203083) 250000), 1), ((mkRat (143757) 500000), (mkRat (306493) 500000)), ((mkRat (492557) 1000000), (mkRat (163441) 200000)), ((mkRat (169843) 250000), 1), ((mkRat (46023) 125000), (mkRat (95413) 125000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut9_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox8 ppmp_node_rmpppmStage0CutData9 = some ppmp_node_rmpppmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData10 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppmStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (965529) 1000000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116659) 500000)), ((mkRat (301) 3125), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (165361) 1000000), (mkRat (817197) 1000000)), ((mkRat (693) 5000), (mkRat (29433) 50000)), ((mkRat (203083) 250000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (169843) 250000), 1), ((mkRat (46023) 125000), (mkRat (95413) 125000)), ((mkRat (273229) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmpppmStage0Cut10_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox9 ppmp_node_rmpppmStage0CutData10 = some ppmp_node_rmpppmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData11 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppmStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (482731) 500000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116659) 500000)), ((mkRat (301) 3125), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (165361) 1000000), (mkRat (816067) 1000000)), ((mkRat (693) 5000), (mkRat (588107) 1000000)), ((mkRat (203083) 250000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (169843) 250000), 1), ((mkRat (18459) 50000), (mkRat (95413) 125000)), ((mkRat (273229) 500000), (mkRat (435411) 500000))]
theorem ppmp_node_rmpppmStage0Cut11_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox10 ppmp_node_rmpppmStage0CutData11 = some ppmp_node_rmpppmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData12 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmpppmStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (482731) 500000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (816067) 1000000)), ((mkRat (70487) 500000), (mkRat (588107) 1000000)), ((mkRat (203083) 250000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (169843) 250000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]
theorem ppmp_node_rmpppmStage0Cut12_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox11 ppmp_node_rmpppmStage0CutData12 = some ppmp_node_rmpppmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmpppmStage0CutData13 : List Cut := (ppmp_node_rmpppmStage0.coordinate.updates.drop 60).take 3
def ppmp_node_rmpppmStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (482731) 500000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (816067) 1000000)), ((mkRat (70487) 500000), (mkRat (588107) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (341251) 500000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]
theorem ppmp_node_rmpppmStage0Cut13_checked : fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0CutBox12 ppmp_node_rmpppmStage0CutData13 = some ppmp_node_rmpppmStage0CutBox13 := by
  decide +kernel

theorem ppmp_node_rmpppmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0.coordinate.updates = some ppmp_node_rmpppmStage0.coordinate.final := by
  let chunks := ppmp_node_rmpppmStage0CutData1 ++ (ppmp_node_rmpppmStage0CutData2 ++ (ppmp_node_rmpppmStage0CutData3 ++ (ppmp_node_rmpppmStage0CutData4 ++ (ppmp_node_rmpppmStage0CutData5 ++ (ppmp_node_rmpppmStage0CutData6 ++ (ppmp_node_rmpppmStage0CutData7 ++ (ppmp_node_rmpppmStage0CutData8 ++ (ppmp_node_rmpppmStage0CutData9 ++ (ppmp_node_rmpppmStage0CutData10 ++ (ppmp_node_rmpppmStage0CutData11 ++ (ppmp_node_rmpppmStage0CutData12 ++ (ppmp_node_rmpppmStage0CutData13))))))))))))
  have hUpdates : chunks = ppmp_node_rmpppmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmStage0CutBox13 = ppmp_node_rmpppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0Input updates = some ppmp_node_rmpppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmpppmStage0Cut12_checked (ppmp_node_rmpppmStage0Cut13_checked))))))))))))))

theorem ppmp_node_rmpppmStage0Coordinate_checked :
    ppmp_node_rmpppmStage0.coordinate.check .ppmp ppmp_node_rmpppmStage0Input ppmp_node_rmpppmStage0Facts3 ppmp_node_rmpppmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmStage0Factors_checked ppmp_node_rmpppmStage0Cuts_checked

theorem ppmp_node_rmpppmStage0_checked : ppmp_node_rmpppmStage0.check .ppmp ppmp_node_rmpppmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmStage0Signs_checked ppmp_node_rmpppmStage0Area_checked (ppmp_node_rmpppmStage0Records_eq ▸ ppmp_node_rmpppmStage0Coordinate_checked)

def ppmp_node_rmpppmStage1Input : Box := [((mkRat (410543) 1000000), (mkRat (482731) 500000)), ((mkRat (398597) 1000000), (mkRat (435189) 500000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (816067) 1000000)), ((mkRat (70487) 500000), (mkRat (588107) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (290119) 1000000), (mkRat (306233) 500000)), ((mkRat (492557) 1000000), (mkRat (12754) 15625)), ((mkRat (341251) 500000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]

def ppmp_node_rmpppmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmpppmStage1SignData1 : List SignStep := (ppmp_node_rmpppmStage1.signs.drop 0).take 8
def ppmp_node_rmpppmStage1Facts1 : List SFact := ppmp_node_rmpppmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage1Facts0
theorem ppmp_node_rmpppmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts0 ppmp_node_rmpppmStage1SignData1 = some ppmp_node_rmpppmStage1Facts1 := by
  decide +kernel

def ppmp_node_rmpppmStage1SignData2 : List SignStep := (ppmp_node_rmpppmStage1.signs.drop 8).take 8
def ppmp_node_rmpppmStage1Facts2 : List SFact := ppmp_node_rmpppmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage1Facts1
theorem ppmp_node_rmpppmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts1 ppmp_node_rmpppmStage1SignData2 = some ppmp_node_rmpppmStage1Facts2 := by
  decide +kernel

def ppmp_node_rmpppmStage1SignData3 : List SignStep := (ppmp_node_rmpppmStage1.signs.drop 16).take 5
def ppmp_node_rmpppmStage1Facts3 : List SFact := ppmp_node_rmpppmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpppmStage1Facts2
theorem ppmp_node_rmpppmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts2 ppmp_node_rmpppmStage1SignData3 = some ppmp_node_rmpppmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts0 ppmp_node_rmpppmStage1.signs = some ppmp_node_rmpppmStage1Facts3 := by
  let chunks := ppmp_node_rmpppmStage1SignData1 ++ (ppmp_node_rmpppmStage1SignData2 ++ (ppmp_node_rmpppmStage1SignData3))
  have hSteps : chunks = ppmp_node_rmpppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts0 steps = some ppmp_node_rmpppmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmpppmStage1Signs1_checked (replaySigns_compose ppmp_node_rmpppmStage1Signs2_checked (ppmp_node_rmpppmStage1Signs3_checked)))

theorem ppmp_node_rmpppmStage1Seeds0_checked :
    (listSlice ppmp_node_rmpppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Seeds1_checked :
    (listSlice ppmp_node_rmpppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Seeds2_checked :
    (listSlice ppmp_node_rmpppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Seeds3_checked :
    (listSlice ppmp_node_rmpppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Seeds4_checked :
    (listSlice ppmp_node_rmpppmStage1.area.seeds (32,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Seeds_checked : ppmp_node_rmpppmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage1Seeds0_checked, ppmp_node_rmpppmStage1Seeds1_checked, ppmp_node_rmpppmStage1Seeds2_checked, ppmp_node_rmpppmStage1Seeds3_checked, ppmp_node_rmpppmStage1Seeds4_checked]

def ppmp_node_rmpppmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (94767852697) 100000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (67591131251) 100000000000))⟩,
    ⟨49, true, ((mkRat (17388510417) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (32831141) 312500000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (482731) 500000))⟩,
    ⟨34, false, ((mkRat (96651211) 97656250))⟩,
    ⟨37, false, ((mkRat (8212033663) 15625000000))⟩,
    ⟨38, false, ((mkRat (29605352177) 31250000000))⟩,
    ⟨39, false, ((mkRat (649512387) 781250000))⟩,
    ⟨47, false, ((mkRat (3037674181) 3125000000))⟩,
    ⟨48, false, ((mkRat (1172683449) 1562500000))⟩,
    ⟨234, false, ((mkRat (335962414327) 500000000000))⟩,
    ⟨347, false, ((mkRat (89241577) 195312500))⟩,
    ⟨48, true, ((mkRat (71977) 200000))⟩,
    ⟨49, false, ((mkRat (282259) 500000))⟩,
    ⟨36, true, ((mkRat (19913) 200000))⟩,
    ⟨46, true, ((mkRat (32713) 250000))⟩,
    ⟨346, true, ((mkRat (102121) 1000000))⟩,
    ⟨37, true, ((mkRat (72019) 500000))⟩,
    ⟨347, true, ((mkRat (135449) 1000000))⟩,
    ⟨134, true, ((mkRat (171443) 1000000))⟩,
    ⟨147, true, ((mkRat (7917) 62500))⟩,
    ⟨348, true, ((mkRat (6443) 20000))⟩,
    ⟨349, true, ((mkRat (114897) 1000000))⟩,
    ⟨368, true, ((mkRat (101473) 1000000))⟩,
    ⟨389, true, ((mkRat (117407) 1000000))⟩,
    ⟨49, true, ((mkRat (231199) 1000000))⟩,
    ⟨48, true, ((mkRat (417199) 1000000))⟩,
    ⟨348, true, ((mkRat (40663) 125000))⟩,
    ⟨346, true, ((mkRat (108967) 1000000))⟩,
    ⟨467, true, ((mkRat (22553) 125000))⟩,
    ⟨469, true, ((mkRat (108421) 1000000))⟩,
    ⟨678, true, ((mkRat (13219) 100000))⟩,
    ⟨46, true, ((mkRat (34219) 250000))⟩,
    ⟨36, true, ((mkRat (110949) 1000000))⟩,
    ⟨47, true, ((mkRat (84799) 125000))⟩,
    ⟨78, true, ((mkRat (31819) 100000))⟩,
    ⟨468, true, ((mkRat (294421) 1000000))⟩,
    ⟨46, true, ((mkRat (141889) 1000000))⟩,
    ⟨346, true, ((mkRat (27747) 250000))⟩,
    ⟨37, true, ((mkRat (149913) 1000000))⟩,
    ⟨347, true, ((mkRat (72253) 500000))⟩,
    ⟨134, true, ((mkRat (175051) 1000000))⟩,
    ⟨147, true, ((mkRat (3177) 25000))⟩,
    ⟨348, true, ((mkRat (41753) 125000))⟩,
    ⟨349, true, ((mkRat (125037) 1000000))⟩,
    ⟨368, true, ((mkRat (56847) 500000))⟩,
    ⟨389, true, ((mkRat (23767) 200000))⟩,
    ⟨49, true, ((mkRat (241339) 1000000))⟩,
    ⟨48, true, ((mkRat (427339) 1000000))⟩,
    ⟨348, true, ((mkRat (42109) 125000))⟩,
    ⟨346, true, ((mkRat (111403) 1000000))⟩,
    ⟨467, true, ((mkRat (22733) 125000))⟩,
    ⟨469, true, ((mkRat (883) 8000))⟩,
    ⟨678, true, ((mkRat (69599) 500000))⟩,
    ⟨46, true, ((mkRat (35769) 250000))⟩,
    ⟨36, true, ((mkRat (112733) 1000000))⟩,
    ⟨78, true, ((mkRat (162599) 500000))⟩,
    ⟨468, true, ((mkRat (2371) 8000))⟩,
    ⟨46, true, ((mkRat (143881) 1000000))⟩,
    ⟨346, true, ((mkRat (55863) 500000))⟩,
    ⟨37, true, ((mkRat (151167) 1000000))⟩,
    ⟨347, true, ((mkRat (146783) 1000000))⟩,
    ⟨134, true, ((mkRat (176721) 1000000))⟩,
    ⟨349, true, ((mkRat (12711) 100000))⟩,
    ⟨368, true, ((mkRat (115697) 1000000))⟩,
    ⟨389, true, ((mkRat (119173) 1000000))⟩,
    ⟨49, true, ((mkRat (60853) 250000))⟩,
    ⟨48, true, ((mkRat (107353) 250000))⟩,
    ⟨348, true, ((mkRat (339283) 1000000))⟩,
    ⟨346, true, ((mkRat (111921) 1000000))⟩,
    ⟨467, true, ((mkRat (45521) 250000))⟩,
    ⟨469, true, ((mkRat (55387) 500000))⟩,
    ⟨678, true, ((mkRat (35111) 250000))⟩,
    ⟨46, true, ((mkRat (2252) 15625))⟩,
    ⟨36, true, ((mkRat (113081) 1000000))⟩,
    ⟨78, true, ((mkRat (81611) 250000))⟩,
    ⟨468, true, ((mkRat (148387) 500000))⟩,
    ⟨46, true, ((mkRat (72143) 500000))⟩,
    ⟨346, true, ((mkRat (22397) 200000))⟩,
    ⟨37, true, ((mkRat (75741) 500000))⟩,
    ⟨347, true, ((mkRat (1841) 12500))⟩,
    ⟨134, true, ((mkRat (177063) 1000000))⟩,
    ⟨349, true, ((mkRat (31887) 250000))⟩,
    ⟨368, true, ((mkRat (29079) 250000))⟩,
    ⟨389, true, ((mkRat (119251) 1000000))⟩,
    ⟨49, true, ((mkRat (4877) 20000))⟩,
    ⟨48, true, ((mkRat (8597) 20000))⟩,
    ⟨348, true, ((mkRat (339799) 1000000))⟩,
    ⟨346, true, ((mkRat (4481) 40000))⟩,
    ⟨467, true, ((mkRat (45533) 250000))⟩,
    ⟨469, true, ((mkRat (55429) 500000))⟩,
    ⟨678, true, ((mkRat (5627) 40000))⟩,
    ⟨46, true, ((mkRat (72169) 500000))⟩,
    ⟨36, true, ((mkRat (2829) 25000))⟩,
    ⟨78, true, ((mkRat (13067) 40000))⟩,
    ⟨468, true, ((mkRat (148429) 500000))⟩,
    ⟨46, true, ((mkRat (72187) 500000))⟩,
    ⟨346, true, ((mkRat (2801) 25000))⟩,
    ⟨37, true, ((mkRat (151551) 1000000))⟩,
    ⟨347, true, ((mkRat (147387) 1000000))⟩,
    ⟨134, true, ((mkRat (35427) 200000))⟩,
    ⟨349, true, ((mkRat (127641) 1000000))⟩,
    ⟨368, true, ((mkRat (23289) 200000))⟩,
    ⟨389, true, ((mkRat (29817) 250000))⟩,
    ⟨49, true, ((mkRat (243943) 1000000))⟩,
    ⟨48, true, ((mkRat (429943) 1000000))⟩,
    ⟨348, true, ((mkRat (339909) 1000000))⟩,
    ⟨346, true, ((mkRat (7003) 62500))⟩,
    ⟨467, true, ((mkRat (91071) 500000))⟩,
    ⟨469, true, ((mkRat (27719) 250000))⟩,
    ⟨678, true, ((mkRat (140721) 1000000))⟩,
    ⟨46, true, ((mkRat (28877) 200000))⟩,
    ⟨36, true, ((mkRat (56589) 500000))⟩,
    ⟨78, true, ((mkRat (326721) 1000000))⟩,
    ⟨468, true, ((mkRat (74219) 250000))⟩,
    ⟨346, true, ((mkRat (112051) 1000000))⟩,
    ⟨37, true, ((mkRat (75783) 500000))⟩,
    ⟨347, true, ((mkRat (14741) 100000))⟩,
    ⟨349, true, ((mkRat (127661) 1000000))⟩,
    ⟨368, true, ((mkRat (116471) 1000000))⟩,
    ⟨389, true, ((mkRat (119271) 1000000))⟩,
    ⟨49, true, ((mkRat (243963) 1000000))⟩,
    ⟨48, true, ((mkRat (429963) 1000000))⟩,
    ⟨348, true, ((mkRat (84983) 250000))⟩,
    ⟨467, true, ((mkRat (2846) 15625))⟩,
    ⟨46, true, ((mkRat (28879) 200000))⟩,
    ⟨36, true, ((mkRat (56591) 500000))⟩,
    ⟨37, true, ((mkRat (151569) 1000000))⟩,
    ⟨347, true, ((mkRat (29483) 200000))⟩,
    ⟨349, true, ((mkRat (25533) 200000))⟩,
    ⟨389, true, ((mkRat (14909) 125000))⟩,
    ⟨49, true, ((mkRat (243967) 1000000))⟩,
    ⟨348, true, ((mkRat (339937) 1000000))⟩,
    ⟨469, true, ((mkRat (110881) 1000000))⟩,
    ⟨468, true, ((mkRat (296881) 1000000))⟩,
    ⟨37, true, ((mkRat (15157) 100000))⟩,
    ⟨347, true, ((mkRat (18427) 125000))⟩,
    ⟨349, true, ((mkRat (63833) 500000))⟩,
    ⟨49, true, ((mkRat (3812) 15625))⟩,
    ⟨39, true, ((mkRat (255413) 500000))⟩,
    ⟨48, true, ((mkRat (26873) 62500))⟩]
theorem ppmp_node_rmpppmStage1Records_eq : ppmp_node_rmpppmStage1Records = ppmp_node_rmpppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpppmStage1Area0_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area1_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area2_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area3_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area4_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area5_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area6_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area7_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area8_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area9_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area10_checked :
    ppmp_node_rmpppmStage1.area.checkSlice .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records (120,9) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Area_checked :
    ppmp_node_rmpppmStage1.area.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 9)] ppmp_node_rmpppmStage1Records_eq (by decide +kernel) ppmp_node_rmpppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage1Area0_checked, ppmp_node_rmpppmStage1Area1_checked, ppmp_node_rmpppmStage1Area2_checked, ppmp_node_rmpppmStage1Area3_checked, ppmp_node_rmpppmStage1Area4_checked, ppmp_node_rmpppmStage1Area5_checked, ppmp_node_rmpppmStage1Area6_checked, ppmp_node_rmpppmStage1Area7_checked, ppmp_node_rmpppmStage1Area8_checked, ppmp_node_rmpppmStage1Area9_checked, ppmp_node_rmpppmStage1Area10_checked]

theorem ppmp_node_rmpppmStage1Factors0_checked :
    (listSlice ppmp_node_rmpppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Factors1_checked :
    (listSlice ppmp_node_rmpppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Factors2_checked :
    (listSlice ppmp_node_rmpppmStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Factors_checked : ppmp_node_rmpppmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpppmStage1Factors0_checked, ppmp_node_rmpppmStage1Factors1_checked, ppmp_node_rmpppmStage1Factors2_checked]

def ppmp_node_rmpppmStage1CutData1 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmpppmStage1CutBox1 : Box := [((mkRat (414687) 1000000), (mkRat (482731) 500000)), ((mkRat (12457) 31250), (mkRat (869623) 1000000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (816067) 1000000)), ((mkRat (70487) 500000), (mkRat (588107) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (4551) 15625), (mkRat (306233) 500000)), ((mkRat (247853) 500000), (mkRat (12754) 15625)), ((mkRat (341251) 500000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]
theorem ppmp_node_rmpppmStage1Cut1_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1CutData1 = some ppmp_node_rmpppmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData2 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmpppmStage1CutBox2 : Box := [((mkRat (414687) 1000000), (mkRat (96317) 100000)), ((mkRat (12457) 31250), (mkRat (869623) 1000000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (1041) 6250), (mkRat (81603) 100000)), ((mkRat (70487) 500000), (mkRat (587521) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (4551) 15625), (mkRat (153091) 250000)), ((mkRat (247853) 500000), (mkRat (816067) 1000000)), ((mkRat (341251) 500000), 1), ((mkRat (18459) 50000), (mkRat (763263) 1000000)), ((mkRat (68441) 125000), (mkRat (435411) 500000))]
theorem ppmp_node_rmpppmStage1Cut2_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox1 ppmp_node_rmpppmStage1CutData2 = some ppmp_node_rmpppmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData3 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmpppmStage1CutBox3 : Box := [((mkRat (414687) 1000000), (mkRat (96317) 100000)), ((mkRat (12457) 31250), (mkRat (869623) 1000000)), ((mkRat (3339) 31250), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (166927) 1000000), (mkRat (81603) 100000)), ((mkRat (17689) 125000), (mkRat (587521) 1000000)), ((mkRat (406633) 500000), 1), ((mkRat (4551) 15625), (mkRat (153091) 250000)), ((mkRat (247853) 500000), (mkRat (816067) 1000000)), ((mkRat (341251) 500000), 1), ((mkRat (369993) 1000000), (mkRat (763263) 1000000)), ((mkRat (550359) 1000000), (mkRat (217697) 250000))]
theorem ppmp_node_rmpppmStage1Cut3_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox2 ppmp_node_rmpppmStage1CutData3 = some ppmp_node_rmpppmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData4 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmpppmStage1CutBox4 : Box := [((mkRat (414687) 1000000), (mkRat (96317) 100000)), ((mkRat (12457) 31250), (mkRat (869623) 1000000)), ((mkRat (53471) 500000), (mkRat (116651) 500000)), ((mkRat (301) 3125), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (166927) 1000000), (mkRat (81603) 100000)), ((mkRat (17689) 125000), (mkRat (587521) 1000000)), ((mkRat (407051) 500000), 1), ((mkRat (4551) 15625), (mkRat (153091) 250000)), ((mkRat (123929) 250000), (mkRat (816067) 1000000)), ((mkRat (682603) 1000000), 1), ((mkRat (369993) 1000000), (mkRat (379903) 500000)), ((mkRat (550359) 1000000), (mkRat (217697) 250000))]
theorem ppmp_node_rmpppmStage1Cut4_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox3 ppmp_node_rmpppmStage1CutData4 = some ppmp_node_rmpppmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData5 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmpppmStage1CutBox5 : Box := [((mkRat (414687) 1000000), (mkRat (96317) 100000)), ((mkRat (12457) 31250), (mkRat (869073) 1000000)), ((mkRat (53471) 500000), (mkRat (116651) 500000)), ((mkRat (24139) 250000), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (166927) 1000000), (mkRat (81603) 100000)), ((mkRat (17689) 125000), (mkRat (587521) 1000000)), ((mkRat (407051) 500000), 1), ((mkRat (291361) 1000000), (mkRat (612199) 1000000)), ((mkRat (123929) 250000), (mkRat (203999) 250000)), ((mkRat (682603) 1000000), 1), ((mkRat (369993) 1000000), (mkRat (379903) 500000)), ((mkRat (550359) 1000000), (mkRat (217697) 250000))]
theorem ppmp_node_rmpppmStage1Cut5_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox4 ppmp_node_rmpppmStage1CutData5 = some ppmp_node_rmpppmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData6 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmpppmStage1CutBox6 : Box := [((mkRat (414687) 1000000), (mkRat (963127) 1000000)), ((mkRat (12457) 31250), (mkRat (869073) 1000000)), ((mkRat (53471) 500000), (mkRat (116651) 500000)), ((mkRat (24139) 250000), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (166927) 1000000), (mkRat (12749) 15625)), ((mkRat (17689) 125000), (mkRat (117469) 200000)), ((mkRat (407051) 500000), 1), ((mkRat (291361) 1000000), (mkRat (612199) 1000000)), ((mkRat (123929) 250000), (mkRat (203999) 250000)), ((mkRat (682603) 1000000), 1), ((mkRat (9257) 25000), (mkRat (379903) 500000)), ((mkRat (550359) 1000000), (mkRat (870733) 1000000))]
theorem ppmp_node_rmpppmStage1Cut6_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox5 ppmp_node_rmpppmStage1CutData6 = some ppmp_node_rmpppmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData7 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmpppmStage1CutBox7 : Box := [((mkRat (414687) 1000000), (mkRat (963127) 1000000)), ((mkRat (12457) 31250), (mkRat (869073) 1000000)), ((mkRat (53471) 500000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (44853) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167037) 1000000), (mkRat (12749) 15625)), ((mkRat (35409) 250000), (mkRat (117469) 200000)), ((mkRat (407051) 500000), 1), ((mkRat (291361) 1000000), (mkRat (612199) 1000000)), ((mkRat (123929) 250000), (mkRat (203999) 250000)), ((mkRat (682603) 1000000), 1), ((mkRat (9257) 25000), (mkRat (759793) 1000000)), ((mkRat (68803) 125000), (mkRat (870733) 1000000))]
theorem ppmp_node_rmpppmStage1Cut7_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox6 ppmp_node_rmpppmStage1CutData7 = some ppmp_node_rmpppmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData8 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmpppmStage1CutBox8 : Box := [((mkRat (414687) 1000000), (mkRat (963127) 1000000)), ((mkRat (199483) 500000), (mkRat (869073) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (224183) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167037) 1000000), (mkRat (12749) 15625)), ((mkRat (35409) 250000), (mkRat (117469) 200000)), ((mkRat (407157) 500000), 1), ((mkRat (291361) 1000000), (mkRat (612199) 1000000)), ((mkRat (123929) 250000), (mkRat (203999) 250000)), ((mkRat (21341) 31250), 1), ((mkRat (9257) 25000), (mkRat (759793) 1000000)), ((mkRat (68803) 125000), (mkRat (870733) 1000000))]
theorem ppmp_node_rmpppmStage1Cut8_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox7 ppmp_node_rmpppmStage1CutData8 = some ppmp_node_rmpppmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData9 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmpppmStage1CutBox9 : Box := [((mkRat (414839) 1000000), (mkRat (963127) 1000000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (224183) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167037) 1000000), (mkRat (12749) 15625)), ((mkRat (35409) 250000), (mkRat (117469) 200000)), ((mkRat (407157) 500000), 1), ((mkRat (291499) 1000000), (mkRat (612199) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (21341) 31250), 1), ((mkRat (9257) 25000), (mkRat (759793) 1000000)), ((mkRat (68803) 125000), (mkRat (870733) 1000000))]
theorem ppmp_node_rmpppmStage1Cut9_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox8 ppmp_node_rmpppmStage1CutData9 = some ppmp_node_rmpppmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData10 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmpppmStage1CutBox10 : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (224183) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167037) 1000000), (mkRat (407947) 500000)), ((mkRat (35409) 250000), (mkRat (18353) 31250)), ((mkRat (407157) 500000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (21341) 31250), 1), ((mkRat (9257) 25000), (mkRat (759793) 1000000)), ((mkRat (68803) 125000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmStage1Cut10_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox9 ppmp_node_rmpppmStage1CutData10 = some ppmp_node_rmpppmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData11 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmpppmStage1CutBox11 : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (224183) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (407157) 500000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (21341) 31250), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmStage1Cut11_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox10 ppmp_node_rmpppmStage1CutData11 = some ppmp_node_rmpppmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmpppmStage1CutData12 : List Cut := (ppmp_node_rmpppmStage1.coordinate.updates.drop 55).take 3
def ppmp_node_rmpppmStage1CutBox12 : Box := [((mkRat (414839) 1000000), (mkRat (481483) 500000)), ((mkRat (199483) 500000), (mkRat (868857) 1000000)), ((mkRat (10701) 100000), (mkRat (116551) 500000)), ((mkRat (24139) 250000), (mkRat (56031) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (167069) 1000000), (mkRat (407947) 500000)), ((mkRat (141691) 1000000), (mkRat (18353) 31250)), ((mkRat (16287) 20000), 1), ((mkRat (291499) 1000000), (mkRat (612153) 1000000)), ((mkRat (495907) 1000000), (mkRat (815911) 1000000)), ((mkRat (341513) 500000), 1), ((mkRat (92579) 250000), (mkRat (759719) 1000000)), ((mkRat (550453) 1000000), (mkRat (435359) 500000))]
theorem ppmp_node_rmpppmStage1Cut12_checked : fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1CutBox11 ppmp_node_rmpppmStage1CutData12 = some ppmp_node_rmpppmStage1CutBox12 := by
  decide +kernel

theorem ppmp_node_rmpppmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1.coordinate.updates = some ppmp_node_rmpppmStage1.coordinate.final := by
  let chunks := ppmp_node_rmpppmStage1CutData1 ++ (ppmp_node_rmpppmStage1CutData2 ++ (ppmp_node_rmpppmStage1CutData3 ++ (ppmp_node_rmpppmStage1CutData4 ++ (ppmp_node_rmpppmStage1CutData5 ++ (ppmp_node_rmpppmStage1CutData6 ++ (ppmp_node_rmpppmStage1CutData7 ++ (ppmp_node_rmpppmStage1CutData8 ++ (ppmp_node_rmpppmStage1CutData9 ++ (ppmp_node_rmpppmStage1CutData10 ++ (ppmp_node_rmpppmStage1CutData11 ++ (ppmp_node_rmpppmStage1CutData12)))))))))))
  have hUpdates : chunks = ppmp_node_rmpppmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmpppmStage1CutBox12 = ppmp_node_rmpppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1Input updates = some ppmp_node_rmpppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmpppmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmpppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmpppmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmpppmStage1Cut11_checked (ppmp_node_rmpppmStage1Cut12_checked)))))))))))))

theorem ppmp_node_rmpppmStage1Coordinate_checked :
    ppmp_node_rmpppmStage1.coordinate.check .ppmp ppmp_node_rmpppmStage1Input ppmp_node_rmpppmStage1Facts3 ppmp_node_rmpppmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmpppmStage1Factors_checked ppmp_node_rmpppmStage1Cuts_checked

theorem ppmp_node_rmpppmStage1_checked : ppmp_node_rmpppmStage1.check .ppmp ppmp_node_rmpppmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmpppmStage1Signs_checked ppmp_node_rmpppmStage1Area_checked (ppmp_node_rmpppmStage1Records_eq ▸ ppmp_node_rmpppmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
