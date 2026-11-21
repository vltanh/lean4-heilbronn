module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppp in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppppStage0 : Stage :=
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
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [25, 6, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (22147) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [32, 25, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [16, 1, 13, 5, 33], ⟨areaIndex (0, 3, 6), true, ((mkRat (191569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 17, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [18, 41, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [42, 6, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [22, 1, 8, 12, 38, 13, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (4129) 20000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [23, 40, 10, 16, 38, 19, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (115517) 1000000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [16, 10, 44, 21, 40, 23, 28], ⟨areaIndex (6, 7, 8), true, ((mkRat (12449) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 42, 11, 41, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (117241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [43, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (14257) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 48, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (12941) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [7, 8, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (35699) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 47, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (324187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [28, 16, 44, 40, 50, 21, 23], ⟨areaIndex (6, 7, 8), true, ((mkRat (36771) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [30, 20, 9, 40, 2, 12, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (113767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [33, 16, 53, 13, 0, 3, 4], ⟨areaIndex (0, 2, 6), true, ((mkRat (36509) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [37, 26, 25, 24, 16, 19, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (48531) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [7, 8, 52], ⟨areaIndex (0, 7, 8), true, ((mkRat (83271) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 13, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (299767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 42, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [51, 58, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (17989) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [59, 48, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (62159) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [22, 1, 8, 57, 49, 13, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (215367) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [23, 40, 56, 16, 49, 19, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (126403) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 59, 11, 58, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (59321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [60, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (59621) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 64, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (106121) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [60, 63, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (8399) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [28, 16, 61, 40, 56, 21, 23], ⟨areaIndex (6, 7, 8), true, ((mkRat (75773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [30, 55, 9, 40, 2, 57, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (58043) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [37, 26, 25, 24, 16, 19, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (49513) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [7, 8, 67], ⟨areaIndex (0, 7, 8), true, ((mkRat (168773) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 13, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (151043) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 59, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (75473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [66, 72, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (146201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [73, 64, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (63207) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [22, 1, 8, 71, 65, 13, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (54193) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [23, 40, 70, 16, 65, 19, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (63911) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 73, 11, 72, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (59489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (12029) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 78, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (21329) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [74, 77, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (42299) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [28, 16, 75, 40, 70, 21, 23], ⟨areaIndex (6, 7, 8), true, ((mkRat (30393) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [30, 69, 9, 40, 2, 71, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (14543) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [37, 26, 25, 24, 16, 19, 76], ⟨areaIndex (3, 6, 9), true, ((mkRat (49641) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [7, 8, 81], ⟨areaIndex (0, 7, 8), true, ((mkRat (67593) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 13, 82], ⟨areaIndex (1, 3, 4), true, ((mkRat (37793) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 73, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (151263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [80, 86, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (146701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [87, 78, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (126853) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [23, 40, 84, 16, 79, 19, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (64031) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 87, 11, 86, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (7441) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (241019) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [88, 90, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (338909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [30, 83, 9, 40, 2, 85, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (116373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [37, 26, 25, 24, 16, 19, 89], ⟨areaIndex (3, 6, 9), true, ((mkRat (3973) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 13, 93], ⟨areaIndex (1, 3, 4), true, ((mkRat (302373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 87, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (37833) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [92, 96, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (18351) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [97, 91, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (63473) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 97, 11, 96, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (119073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [98, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (30139) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [98, 99, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (339019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [30, 94, 9, 40, 2, 95, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (116377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [16, 13, 102], ⟨areaIndex (1, 3, 4), true, ((mkRat (302377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 97, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (151347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [101, 104, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (146831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [105, 100, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (25393) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 26, 105, 11, 104, 25, 31], ⟨areaIndex (3, 8, 9), true, ((mkRat (119077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [103, 28, 27], ⟨areaIndex (0, 1, 3), false, ((mkRat (906423) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [106, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (241131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 109, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (427131) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [106, 107, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (169521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 105, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (3027) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [111, 112, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (29367) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [113, 109, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (126969) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [22, 1, 8, 103, 110, 13, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (217097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [114, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (48227) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 116, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (85427) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [114, 107, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (169523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, true⟩, [28, 16, 115, 40, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (26997) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [32, 25, 11, 116, 112, 113, 21], ⟨areaIndex (3, 7, 9), true, ((mkRat (53437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 5, 113, 3, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (151351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [118, 121, 21, 5, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (36709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [122, 116, 24, 5, 31], ⟨areaIndex (3, 4, 9), true, ((mkRat (12697) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [22, 1, 8, 103, 117, 13, 34], ⟨areaIndex (0, 4, 6), true, ((mkRat (108549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 5, 30], ⟨areaIndex (0, 4, 9), true, ((mkRat (15071) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [123, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (254041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [25, 125, 11], ⟨areaIndex (0, 4, 8), true, ((mkRat (6674) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 108 (0, 1, 3) false, [((mkRat (906423) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 127 (0, 4, 8) false, [((mkRat (-6674) 15625), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 15 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 21 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 103 (1, 3, 4) true, [((mkRat (697623) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 23 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 54 (0, 2, 6) true, [((mkRat (-36509) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 19 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 119 (0, 1, 6) false, [((mkRat (-26997) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 120 (3, 7, 9) true, [((mkRat (-53437) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 123 (3, 4, 9) false, [((mkRat (-112697) 100000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 8 (0, 6, 8) true, [((mkRat (-93) 1000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 9 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 13 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 126 (0, 3, 9) true, [((mkRat (-254041) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 39 (0, 4, 9) false, [((mkRat (141499) 250000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.endpoint 124 (0, 4, 6) false, [((mkRat (-108549) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1307) 2000)), ⟨.record 21, (mkRat (93) 1000)⟩, ⟨.record 23, (mkRat (279) 1000)⟩, ⟨.record 127, (mkRat (6674) 15625)⟩, ⟨.record 121, (mkRat (151351) 1000000)⟩, ⟨.record 36, (mkRat (11500019431) 25000000000)⟩, ⟨.record 5, (mkRat (189421607373) 200000000000)⟩, ⟨.record 31, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 28, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-55249489) 25000000), []), ((mkRat (55249489) 25000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-55249489) 25000000), [3, 9]), ((mkRat (55249489) 25000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (906423) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (492447) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (102601) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (57493) 200000))⟩,
    ⟨5, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨6, 0, false, ((mkRat (871467) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (609597) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (6177) 12500))⟩,
    ⟨8, 7, true, ((mkRat (163691) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (32639) 40000))⟩,
    ⟨10, 7, false, ((mkRat (609597) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (24783) 200000))⟩,
    ⟨12, 12, false, ((mkRat (788521) 1000000))⟩,
    ⟨13, 13, false, ((mkRat (434933) 500000))⟩,
    ⟨14, 12, true, ((mkRat (93679) 250000))⟩,
    ⟨14, 13, true, ((mkRat (228407) 500000))⟩,
    ⟨15, 6, true, ((mkRat (173889) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (88713) 500000))⟩,
    ⟨17, 7, true, ((mkRat (126791) 500000))⟩,
    ⟨18, 13, true, ((mkRat (547139) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (152619) 200000))⟩,
    ⟨20, 6, true, ((mkRat (48623) 200000))⟩,
    ⟨21, 2, false, ((mkRat (7123) 31250))⟩,
    ⟨21, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (85509) 125000))⟩,
    ⟨23, 8, true, ((mkRat (816919) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (408009) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (248661) 500000))⟩,
    ⟨3, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (26679) 250000))⟩,
    ⟨4, 1, false, ((mkRat (865669) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (72313) 250000))⟩,
    ⟨5, 10, false, ((mkRat (815971) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (871409) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (60663) 100000))⟩,
    ⟨7, 10, true, ((mkRat (24963) 50000))⟩,
    ⟨9, 6, false, ((mkRat (203721) 250000))⟩,
    ⟨10, 7, false, ((mkRat (60663) 100000))⟩,
    ⟨13, 13, false, ((mkRat (868877) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (379223) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (31743) 125000))⟩,
    ⟨18, 13, true, ((mkRat (547613) 1000000))⟩,
    ⟨19, 12, false, ((mkRat (381411) 500000))⟩,
    ⟨20, 6, true, ((mkRat (244197) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (224379) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (343961) 500000))⟩,
    ⟨23, 8, true, ((mkRat (164033) 200000))⟩,
    ⟨0, 1, true, ((mkRat (414477) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (107431) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (125137) 250000))⟩,
    ⟨4, 1, false, ((mkRat (862267) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (58727) 200000))⟩,
    ⟨5, 10, false, ((mkRat (406851) 500000))⟩,
    ⟨6, 0, false, ((mkRat (34819) 40000))⟩,
    ⟨7, 9, false, ((mkRat (75671) 125000))⟩,
    ⟨7, 10, true, ((mkRat (100339) 200000))⟩,
    ⟨7, 11, true, ((mkRat (691091) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (81323) 100000))⟩,
    ⟨10, 7, false, ((mkRat (75671) 125000))⟩,
    ⟨13, 13, false, ((mkRat (108557) 125000))⟩,
    ⟨14, 12, true, ((mkRat (380617) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (257043) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (137243) 250000))⟩,
    ⟨19, 12, false, ((mkRat (762727) 1000000))⟩,
    ⟨20, 6, true, ((mkRat (15283) 62500))⟩,
    ⟨21, 3, false, ((mkRat (111879) 500000))⟩,
    ⟨22, 11, true, ((mkRat (173093) 250000))⟩,
    ⟨23, 8, true, ((mkRat (821491) 1000000))⟩],
    [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (821491) 1000000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (100339) 200000), (mkRat (406851) 500000)), ((mkRat (173093) 250000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]⟩⟩

def ppmp_node_rmppppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-7457126583) 100000000000)),
    .box (0, 3, 9) true ((mkRat (-377832078467) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-6817004191) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-11643313897) 62500000000)),
    .box (0, 7, 9) true ((mkRat (2688740321) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-27048077887) 500000000000)),
    .box (1, 3, 9) true ((mkRat (4724242423) 62500000000)),
    .box (1, 6, 8) true ((mkRat (44807205219) 500000000000)),
    .box (2, 7, 9) true ((mkRat (1545933489) 250000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), true)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (410543) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (474896701859) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (254897179471) 500000000000))),
    (.floor (0, 4, 9) false, ((mkRat (11643313897) 62500000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247133848351) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189220480891) 200000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (827565935073) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (48433222367) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (46238426853) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (41080045931) 62500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (52256240039) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (654578105419) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (111199788777) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (315516893517) 500000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (49939016589) 100000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [23, 5, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (372293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [29, 23, 9], ⟨areaIndex (0, 4, 9), false, ((mkRat (110763) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [14, 0, 11, 3, 30], ⟨areaIndex (0, 3, 6), true, ((mkRat (48119) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 15, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (37039) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [16, 39, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (137053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [40, 5, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (58773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 36, 21, 4, 34], ⟨areaIndex (0, 7, 8), true, ((mkRat (280263) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [20, 0, 7, 10, 36, 11, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (104719) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [21, 38, 42, 14, 36, 17, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (14761) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 6), [14, 42, 43, 19, 38, 21, 25], ⟨areaIndex (6, 7, 8), true, ((mkRat (100393) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 40, 9, 39, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (11857) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (239773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [23, 47, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (425773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [6, 7, 45], ⟨areaIndex (0, 7, 8), true, ((mkRat (286393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 46, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (82279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [25, 14, 43, 38, 49, 19, 21], ⟨areaIndex (6, 7, 8), true, ((mkRat (147409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [27, 18, 8, 38, 1, 10, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (56951) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [35, 24, 23, 22, 14, 17, 44], ⟨areaIndex (3, 6, 9), true, ((mkRat (12209) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [6, 7, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (333409) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [14, 11, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (149951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 40, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (30883) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [50, 56, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (73539) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [57, 47, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (63797) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [20, 0, 7, 55, 48, 11, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (13607) 62500))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [21, 38, 54, 14, 48, 17, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (5133) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 57, 9, 56, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (60067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [58, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (249821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [23, 62, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (435821) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [58, 61, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (42591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [25, 14, 59, 38, 54, 19, 21], ⟨areaIndex (6, 7, 8), true, ((mkRat (151833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [27, 53, 8, 38, 1, 55, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (116251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [35, 24, 23, 22, 14, 17, 60], ⟨areaIndex (3, 6, 9), true, ((mkRat (49789) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [6, 7, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (337833) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [14, 11, 66], ⟨areaIndex (1, 3, 4), true, ((mkRat (302251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 57, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (155839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [64, 70, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (74743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [71, 62, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (129741) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [20, 0, 7, 69, 63, 11, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (219091) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [21, 38, 68, 14, 63, 17, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (25943) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 71, 9, 70, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (60251) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [72, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (3937) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [23, 76, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (27373) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [72, 75, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (343243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [25, 14, 73, 38, 68, 19, 21], ⟨areaIndex (6, 7, 8), true, ((mkRat (152249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [27, 67, 8, 38, 1, 69, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (23303) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [35, 24, 23, 22, 14, 17, 74], ⟨areaIndex (3, 6, 9), true, ((mkRat (99837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [6, 7, 79], ⟨areaIndex (0, 7, 8), true, ((mkRat (338249) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [14, 11, 80], ⟨areaIndex (1, 3, 4), true, ((mkRat (60503) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 71, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (156181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [78, 84, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (18753) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [85, 76, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (32553) 250000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [21, 38, 82, 14, 77, 17, 28], ⟨areaIndex (3, 6, 8), true, ((mkRat (129961) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 85, 9, 84, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (60293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (252439) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [86, 88, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (171899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [27, 81, 8, 38, 1, 83, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (1821) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [35, 24, 23, 22, 14, 17, 87], ⟨areaIndex (3, 6, 9), true, ((mkRat (99883) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [14, 11, 91], ⟨areaIndex (1, 3, 4), true, ((mkRat (18909) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 85, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (156257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [90, 94, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (2346) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [95, 89, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (32579) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 95, 9, 94, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (24121) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [96, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (252543) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [96, 97, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (343921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [27, 92, 8, 38, 1, 93, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (29137) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [14, 11, 100], ⟨areaIndex (1, 3, 4), true, ((mkRat (75637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 95, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (78137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [99, 102, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (15017) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [103, 98, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (130339) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 103, 9, 102, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (120609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [104, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (126283) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [104, 105, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (85987) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 103, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (78139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [107, 108, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (4693) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [109, 106, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (16293) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [3, 24, 109, 9, 108, 23, 28], ⟨areaIndex (3, 8, 9), true, ((mkRat (12061) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [110, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (252571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [23, 112, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (438571) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [110, 111, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (171977) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 109, 2, 32], ⟨areaIndex (0, 3, 7), true, ((mkRat (156279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [114, 115, 19, 3, 26], ⟨areaIndex (3, 4, 7), true, ((mkRat (150177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [116, 112, 22, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (26069) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 8), [20, 0, 7, 101, 113, 11, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (21943) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [117, 3, 27], ⟨areaIndex (0, 4, 9), true, ((mkRat (63143) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [117, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (526323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [23, 119, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (109643) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 121 (0, 4, 8) false, [((mkRat (-109643) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 101 (1, 3, 4) true, [((mkRat (174363) 250000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 21 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 117 (3, 4, 9) false, [((mkRat (-226069) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 11 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 120 (0, 3, 9) true, [((mkRat (-526323) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 118 (0, 4, 6) false, [((mkRat (-21943) 100000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 37 (0, 4, 9) false, [((mkRat (110763) 200000), []), (1, [3, 13]), (-1, [12])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (3311) 5000)), ⟨.record 19, (mkRat (93) 1000)⟩, ⟨.record 21, (mkRat (279) 1000)⟩, ⟨.record 121, (mkRat (109643) 250000)⟩, ⟨.record 115, (mkRat (156279) 1000000)⟩, ⟨.record 33, (mkRat (111199788777) 250000000000)⟩, ⟨.record 3, (mkRat (474896701859) 500000000000)⟩, ⟨.record 28, (mkRat (48433222367) 50000000000)⟩⟩, false, ⟨.record 25, (mkRat (247133848351) 250000000000)⟩⟩, [((mkRat (-223592209) 100000000), []), ((mkRat (223592209) 100000000), [2, 3]), ((mkRat (-247133848351) 250000000000), [2, 8]), ((mkRat (-223592209) 100000000), [3, 9]), ((mkRat (223592209) 100000000), [8]), ((mkRat (247133848351) 250000000000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (21571) 200000))⟩,
    ⟨1, 10, true, ((mkRat (512459) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (415627) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (53419) 500000))⟩,
    ⟨3, 1, false, ((mkRat (86103) 100000))⟩,
    ⟨4, 9, true, ((mkRat (18663) 62500))⟩,
    ⟨4, 10, false, ((mkRat (813071) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (867409) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (604947) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (697271) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (50807) 62500))⟩,
    ⟨8, 7, false, ((mkRat (604947) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (217079) 250000))⟩,
    ⟨10, 12, true, ((mkRat (15391) 40000))⟩,
    ⟨11, 7, true, ((mkRat (51687) 200000))⟩,
    ⟨12, 13, true, ((mkRat (283911) 500000))⟩,
    ⟨13, 6, true, ((mkRat (772) 3125))⟩,
    ⟨14, 12, false, ((mkRat (187027) 250000))⟩,
    ⟨15, 2, false, ((mkRat (224273) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (223389) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (824991) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (414673) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (10801) 100000))⟩,
    ⟨1, 10, true, ((mkRat (513067) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (208157) 500000))⟩,
    ⟨2, 3, true, ((mkRat (21443) 200000))⟩,
    ⟨3, 1, false, ((mkRat (858803) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (299001) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (406427) 500000))⟩,
    ⟨5, 0, false, ((mkRat (867003) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (302307) 500000))⟩,
    ⟨6, 11, true, ((mkRat (349777) 500000))⟩,
    ⟨7, 6, false, ((mkRat (812729) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (302307) 500000))⟩,
    ⟨9, 13, false, ((mkRat (173641) 200000))⟩,
    ⟨10, 12, true, ((mkRat (77051) 200000))⟩,
    ⟨11, 7, true, ((mkRat (129373) 500000))⟩,
    ⟨12, 13, true, ((mkRat (283967) 500000))⟩,
    ⟨13, 6, true, ((mkRat (247171) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (747763) 1000000))⟩,
    ⟨15, 2, false, ((mkRat (111973) 500000))⟩,
    ⟨15, 3, false, ((mkRat (111627) 500000))⟩,
    ⟨16, 8, true, ((mkRat (412673) 500000))⟩,
    ⟨0, 1, true, ((mkRat (207639) 500000))⟩,
    ⟨0, 2, true, ((mkRat (10829) 100000))⟩,
    ⟨1, 10, true, ((mkRat (256787) 500000))⟩,
    ⟨2, 0, true, ((mkRat (83313) 200000))⟩,
    ⟨2, 3, true, ((mkRat (53633) 500000))⟩,
    ⟨3, 1, false, ((mkRat (429221) 500000))⟩,
    ⟨4, 9, true, ((mkRat (7487) 25000))⟩,
    ⟨4, 10, false, ((mkRat (812623) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (866791) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (75557) 125000))⟩,
    ⟨6, 11, true, ((mkRat (700427) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (812563) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (75557) 125000))⟩,
    ⟨9, 13, false, ((mkRat (108519) 125000))⟩,
    ⟨10, 12, true, ((mkRat (385439) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (4048) 15625))⟩,
    ⟨12, 13, true, ((mkRat (284031) 500000))⟩,
    ⟨13, 6, true, ((mkRat (247219) 1000000))⟩,
    ⟨14, 12, false, ((mkRat (373817) 500000))⟩,
    ⟨15, 2, false, ((mkRat (223901) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (22301) 100000))⟩,
    ⟨16, 8, true, ((mkRat (25797) 31250))⟩],
    [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]⟩⟩

def ppmp_node_rmppppStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmppppStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmppppStage0SignData1 : List SignStep := (ppmp_node_rmppppStage0.signs.drop 0).take 8
def ppmp_node_rmppppStage0Facts1 : List SFact := ppmp_node_rmppppStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage0Facts0
theorem ppmp_node_rmppppStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts0 ppmp_node_rmppppStage0SignData1 = some ppmp_node_rmppppStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppppStage0SignData2 : List SignStep := (ppmp_node_rmppppStage0.signs.drop 8).take 8
def ppmp_node_rmppppStage0Facts2 : List SFact := ppmp_node_rmppppStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage0Facts1
theorem ppmp_node_rmppppStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts1 ppmp_node_rmppppStage0SignData2 = some ppmp_node_rmppppStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppppStage0SignData3 : List SignStep := (ppmp_node_rmppppStage0.signs.drop 16).take 4
def ppmp_node_rmppppStage0Facts3 : List SFact := ppmp_node_rmppppStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage0Facts2
theorem ppmp_node_rmppppStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts2 ppmp_node_rmppppStage0SignData3 = some ppmp_node_rmppppStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppppStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts0 ppmp_node_rmppppStage0.signs = some ppmp_node_rmppppStage0Facts3 := by
  let chunks := ppmp_node_rmppppStage0SignData1 ++ (ppmp_node_rmppppStage0SignData2 ++ (ppmp_node_rmppppStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts0 steps = some ppmp_node_rmppppStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppppStage0Signs1_checked (replaySigns_compose ppmp_node_rmppppStage0Signs2_checked (ppmp_node_rmppppStage0Signs3_checked)))

theorem ppmp_node_rmppppStage0Seeds0_checked :
    (listSlice ppmp_node_rmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Seeds1_checked :
    (listSlice ppmp_node_rmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Seeds2_checked :
    (listSlice ppmp_node_rmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Seeds3_checked :
    (listSlice ppmp_node_rmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Seeds4_checked :
    (listSlice ppmp_node_rmppppStage0.area.seeds (32,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Seeds_checked : ppmp_node_rmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage0Seeds0_checked, ppmp_node_rmppppStage0Seeds1_checked, ppmp_node_rmppppStage0Seeds2_checked, ppmp_node_rmppppStage0Seeds3_checked, ppmp_node_rmppppStage0Seeds4_checked]

def ppmp_node_rmppppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨48, true, ((mkRat (22147) 62500))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨36, true, ((mkRat (191569) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨349, true, ((mkRat (56973) 500000))⟩,
    ⟨46, true, ((mkRat (4129) 20000))⟩,
    ⟨368, true, ((mkRat (115517) 1000000))⟩,
    ⟨678, true, ((mkRat (12449) 125000))⟩,
    ⟨389, true, ((mkRat (117241) 1000000))⟩,
    ⟨49, true, ((mkRat (14257) 62500))⟩,
    ⟨48, true, ((mkRat (12941) 31250))⟩,
    ⟨78, true, ((mkRat (35699) 125000))⟩,
    ⟨348, true, ((mkRat (324187) 1000000))⟩,
    ⟨678, true, ((mkRat (36771) 250000))⟩,
    ⟨146, true, ((mkRat (113767) 1000000))⟩,
    ⟨26, true, ((mkRat (36509) 250000))⟩,
    ⟨369, true, ((mkRat (48531) 500000))⟩,
    ⟨78, true, ((mkRat (83271) 250000))⟩,
    ⟨134, true, ((mkRat (299767) 1000000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (17989) 125000))⟩,
    ⟨349, true, ((mkRat (62159) 500000))⟩,
    ⟨46, true, ((mkRat (215367) 1000000))⟩,
    ⟨368, true, ((mkRat (126403) 1000000))⟩,
    ⟨389, true, ((mkRat (59321) 500000))⟩,
    ⟨49, true, ((mkRat (59621) 250000))⟩,
    ⟨48, true, ((mkRat (106121) 250000))⟩,
    ⟨348, true, ((mkRat (8399) 25000))⟩,
    ⟨678, true, ((mkRat (75773) 500000))⟩,
    ⟨146, true, ((mkRat (58043) 500000))⟩,
    ⟨369, true, ((mkRat (49513) 500000))⟩,
    ⟨78, true, ((mkRat (168773) 500000))⟩,
    ⟨134, true, ((mkRat (151043) 500000))⟩,
    ⟨37, true, ((mkRat (75473) 500000))⟩,
    ⟨347, true, ((mkRat (146201) 1000000))⟩,
    ⟨349, true, ((mkRat (63207) 500000))⟩,
    ⟨46, true, ((mkRat (54193) 250000))⟩,
    ⟨368, true, ((mkRat (63911) 500000))⟩,
    ⟨389, true, ((mkRat (59489) 500000))⟩,
    ⟨49, true, ((mkRat (12029) 50000))⟩,
    ⟨48, true, ((mkRat (21329) 50000))⟩,
    ⟨348, true, ((mkRat (42299) 125000))⟩,
    ⟨678, true, ((mkRat (30393) 200000))⟩,
    ⟨146, true, ((mkRat (14543) 125000))⟩,
    ⟨369, true, ((mkRat (49641) 500000))⟩,
    ⟨78, true, ((mkRat (67593) 200000))⟩,
    ⟨134, true, ((mkRat (37793) 125000))⟩,
    ⟨37, true, ((mkRat (151263) 1000000))⟩,
    ⟨347, true, ((mkRat (146701) 1000000))⟩,
    ⟨349, true, ((mkRat (126853) 1000000))⟩,
    ⟨368, true, ((mkRat (64031) 500000))⟩,
    ⟨389, true, ((mkRat (7441) 62500))⟩,
    ⟨49, true, ((mkRat (241019) 1000000))⟩,
    ⟨348, true, ((mkRat (338909) 1000000))⟩,
    ⟨146, true, ((mkRat (116373) 1000000))⟩,
    ⟨369, true, ((mkRat (3973) 40000))⟩,
    ⟨134, true, ((mkRat (302373) 1000000))⟩,
    ⟨37, true, ((mkRat (37833) 250000))⟩,
    ⟨347, true, ((mkRat (18351) 125000))⟩,
    ⟨349, true, ((mkRat (63473) 500000))⟩,
    ⟨389, true, ((mkRat (119073) 1000000))⟩,
    ⟨49, true, ((mkRat (30139) 125000))⟩,
    ⟨348, true, ((mkRat (339019) 1000000))⟩,
    ⟨146, true, ((mkRat (116377) 1000000))⟩,
    ⟨134, true, ((mkRat (302377) 1000000))⟩,
    ⟨37, true, ((mkRat (151347) 1000000))⟩,
    ⟨347, true, ((mkRat (146831) 1000000))⟩,
    ⟨349, true, ((mkRat (25393) 200000))⟩,
    ⟨389, true, ((mkRat (119077) 1000000))⟩,
    ⟨13, false, ((mkRat (906423) 1000000))⟩,
    ⟨49, true, ((mkRat (241131) 1000000))⟩,
    ⟨48, true, ((mkRat (427131) 1000000))⟩,
    ⟨348, true, ((mkRat (169521) 500000))⟩,
    ⟨37, true, ((mkRat (3027) 20000))⟩,
    ⟨347, true, ((mkRat (29367) 200000))⟩,
    ⟨349, true, ((mkRat (126969) 1000000))⟩,
    ⟨46, true, ((mkRat (217097) 1000000))⟩,
    ⟨49, true, ((mkRat (48227) 200000))⟩,
    ⟨48, true, ((mkRat (85427) 200000))⟩,
    ⟨348, true, ((mkRat (169523) 500000))⟩,
    ⟨16, true, ((mkRat (26997) 250000))⟩,
    ⟨379, true, ((mkRat (53437) 500000))⟩,
    ⟨37, true, ((mkRat (151351) 1000000))⟩,
    ⟨347, true, ((mkRat (36709) 250000))⟩,
    ⟨349, true, ((mkRat (12697) 100000))⟩,
    ⟨46, true, ((mkRat (108549) 500000))⟩,
    ⟨49, true, ((mkRat (15071) 62500))⟩,
    ⟨39, true, ((mkRat (254041) 500000))⟩,
    ⟨48, true, ((mkRat (6674) 15625))⟩]
theorem ppmp_node_rmppppStage0Records_eq : ppmp_node_rmppppStage0Records = ppmp_node_rmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppStage0Area0_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area1_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area2_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area3_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area4_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area5_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area6_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area7_checked :
    ppmp_node_rmppppStage0.area.checkSlice .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records (84,6) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Area_checked :
    ppmp_node_rmppppStage0.area.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 6)] ppmp_node_rmppppStage0Records_eq (by decide +kernel) ppmp_node_rmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage0Area0_checked, ppmp_node_rmppppStage0Area1_checked, ppmp_node_rmppppStage0Area2_checked, ppmp_node_rmppppStage0Area3_checked, ppmp_node_rmppppStage0Area4_checked, ppmp_node_rmppppStage0Area5_checked, ppmp_node_rmppppStage0Area6_checked, ppmp_node_rmppppStage0Area7_checked]

theorem ppmp_node_rmppppStage0Factors0_checked :
    (listSlice ppmp_node_rmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Factors1_checked :
    (listSlice ppmp_node_rmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Factors2_checked :
    (listSlice ppmp_node_rmppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage0Factors_checked : ppmp_node_rmppppStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage0Factors0_checked, ppmp_node_rmppppStage0Factors1_checked, ppmp_node_rmppppStage0Factors2_checked]

def ppmp_node_rmppppStage0CutData1 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppppStage0CutBox1 : Box := [((mkRat (410441) 1000000), (mkRat (906423) 1000000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (492447) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppppStage0Cut1_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0CutData1 = some ppmp_node_rmppppStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData2 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppppStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (871467) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (102601) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (613113) 1000000)), ((mkRat (492447) 1000000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppppStage0Cut2_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox1 ppmp_node_rmppppStage0CutData2 = some ppmp_node_rmppppStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData3 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmppppStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (871467) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (102601) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (32639) 40000)), ((mkRat (163691) 1000000), (mkRat (609597) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (609597) 1000000)), ((mkRat (6177) 12500), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppppStage0Cut3_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox2 ppmp_node_rmppppStage0CutData3 = some ppmp_node_rmppppStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData4 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmppppStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (871467) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (102601) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (24783) 200000), (mkRat (32639) 40000)), ((mkRat (163691) 1000000), (mkRat (609597) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (609597) 1000000)), ((mkRat (6177) 12500), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (93679) 250000), (mkRat (788521) 1000000)), ((mkRat (228407) 500000), (mkRat (434933) 500000))]
theorem ppmp_node_rmppppStage0Cut4_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox3 ppmp_node_rmppppStage0CutData4 = some ppmp_node_rmppppStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData5 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmppppStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (871467) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (102601) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (88713) 500000), (mkRat (32639) 40000)), ((mkRat (126791) 500000), (mkRat (609597) 1000000)), ((mkRat (777031) 1000000), 1), ((mkRat (57493) 200000), (mkRat (609597) 1000000)), ((mkRat (6177) 12500), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (93679) 250000), (mkRat (152619) 200000)), ((mkRat (547139) 1000000), (mkRat (434933) 500000))]
theorem ppmp_node_rmppppStage0Cut5_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox4 ppmp_node_rmppppStage0CutData5 = some ppmp_node_rmppppStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData6 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmppppStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (871467) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (7123) 31250)), ((mkRat (102601) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (48623) 200000), (mkRat (32639) 40000)), ((mkRat (126791) 500000), (mkRat (609597) 1000000)), ((mkRat (816919) 1000000), 1), ((mkRat (57493) 200000), (mkRat (609597) 1000000)), ((mkRat (6177) 12500), (mkRat (408623) 500000)), ((mkRat (85509) 125000), 1), ((mkRat (93679) 250000), (mkRat (152619) 200000)), ((mkRat (547139) 1000000), (mkRat (434933) 500000))]
theorem ppmp_node_rmppppStage0Cut6_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox5 ppmp_node_rmppppStage0CutData6 = some ppmp_node_rmppppStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData7 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmppppStage0CutBox7 : Box := [((mkRat (410543) 1000000), (mkRat (871467) 1000000)), ((mkRat (408009) 1000000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (7123) 31250)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (48623) 200000), (mkRat (32639) 40000)), ((mkRat (126791) 500000), (mkRat (609597) 1000000)), ((mkRat (816919) 1000000), 1), ((mkRat (57493) 200000), (mkRat (609597) 1000000)), ((mkRat (248661) 500000), (mkRat (408623) 500000)), ((mkRat (85509) 125000), 1), ((mkRat (93679) 250000), (mkRat (152619) 200000)), ((mkRat (547139) 1000000), (mkRat (434933) 500000))]
theorem ppmp_node_rmppppStage0Cut7_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox6 ppmp_node_rmppppStage0CutData7 = some ppmp_node_rmppppStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData8 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmppppStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (871409) 1000000)), ((mkRat (408009) 1000000), (mkRat (865669) 1000000)), ((mkRat (104243) 1000000), (mkRat (7123) 31250)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (48623) 200000), (mkRat (32639) 40000)), ((mkRat (126791) 500000), (mkRat (609597) 1000000)), ((mkRat (816919) 1000000), 1), ((mkRat (72313) 250000), (mkRat (60663) 100000)), ((mkRat (248661) 500000), (mkRat (815971) 1000000)), ((mkRat (85509) 125000), 1), ((mkRat (93679) 250000), (mkRat (152619) 200000)), ((mkRat (547139) 1000000), (mkRat (434933) 500000))]
theorem ppmp_node_rmppppStage0Cut8_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox7 ppmp_node_rmppppStage0CutData8 = some ppmp_node_rmppppStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData9 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmppppStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (871409) 1000000)), ((mkRat (408009) 1000000), (mkRat (865669) 1000000)), ((mkRat (104243) 1000000), (mkRat (7123) 31250)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (48623) 200000), (mkRat (203721) 250000)), ((mkRat (126791) 500000), (mkRat (60663) 100000)), ((mkRat (816919) 1000000), 1), ((mkRat (72313) 250000), (mkRat (60663) 100000)), ((mkRat (24963) 50000), (mkRat (815971) 1000000)), ((mkRat (85509) 125000), 1), ((mkRat (379223) 1000000), (mkRat (152619) 200000)), ((mkRat (547139) 1000000), (mkRat (868877) 1000000))]
theorem ppmp_node_rmppppStage0Cut9_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox8 ppmp_node_rmppppStage0CutData9 = some ppmp_node_rmppppStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData10 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmppppStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (871409) 1000000)), ((mkRat (408009) 1000000), (mkRat (865669) 1000000)), ((mkRat (104243) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (244197) 1000000), (mkRat (203721) 250000)), ((mkRat (31743) 125000), (mkRat (60663) 100000)), ((mkRat (816919) 1000000), 1), ((mkRat (72313) 250000), (mkRat (60663) 100000)), ((mkRat (24963) 50000), (mkRat (815971) 1000000)), ((mkRat (85509) 125000), 1), ((mkRat (379223) 1000000), (mkRat (381411) 500000)), ((mkRat (547613) 1000000), (mkRat (868877) 1000000))]
theorem ppmp_node_rmppppStage0Cut10_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox9 ppmp_node_rmppppStage0CutData10 = some ppmp_node_rmppppStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData11 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmppppStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (871409) 1000000)), ((mkRat (414477) 1000000), (mkRat (865669) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (244197) 1000000), (mkRat (203721) 250000)), ((mkRat (31743) 125000), (mkRat (60663) 100000)), ((mkRat (164033) 200000), 1), ((mkRat (72313) 250000), (mkRat (60663) 100000)), ((mkRat (125137) 250000), (mkRat (815971) 1000000)), ((mkRat (343961) 500000), 1), ((mkRat (379223) 1000000), (mkRat (381411) 500000)), ((mkRat (547613) 1000000), (mkRat (868877) 1000000))]
theorem ppmp_node_rmppppStage0Cut11_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox10 ppmp_node_rmppppStage0CutData11 = some ppmp_node_rmppppStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData12 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmppppStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (244197) 1000000), (mkRat (203721) 250000)), ((mkRat (31743) 125000), (mkRat (60663) 100000)), ((mkRat (164033) 200000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (125137) 250000), (mkRat (406851) 500000)), ((mkRat (343961) 500000), 1), ((mkRat (379223) 1000000), (mkRat (381411) 500000)), ((mkRat (547613) 1000000), (mkRat (868877) 1000000))]
theorem ppmp_node_rmppppStage0Cut12_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox11 ppmp_node_rmppppStage0CutData12 = some ppmp_node_rmppppStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData13 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmppppStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (244197) 1000000), (mkRat (81323) 100000)), ((mkRat (31743) 125000), (mkRat (75671) 125000)), ((mkRat (164033) 200000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (100339) 200000), (mkRat (406851) 500000)), ((mkRat (691091) 1000000), 1), ((mkRat (379223) 1000000), (mkRat (381411) 500000)), ((mkRat (547613) 1000000), (mkRat (108557) 125000))]
theorem ppmp_node_rmppppStage0Cut13_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox12 ppmp_node_rmppppStage0CutData13 = some ppmp_node_rmppppStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData14 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmppppStage0CutBox14 : Box := [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (164033) 200000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (100339) 200000), (mkRat (406851) 500000)), ((mkRat (691091) 1000000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]
theorem ppmp_node_rmppppStage0Cut14_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox13 ppmp_node_rmppppStage0CutData14 = some ppmp_node_rmppppStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmppppStage0CutData15 : List Cut := (ppmp_node_rmppppStage0.coordinate.updates.drop 70).take 3
def ppmp_node_rmppppStage0CutBox15 : Box := [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (821491) 1000000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (100339) 200000), (mkRat (406851) 500000)), ((mkRat (173093) 250000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]
theorem ppmp_node_rmppppStage0Cut15_checked : fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0CutBox14 ppmp_node_rmppppStage0CutData15 = some ppmp_node_rmppppStage0CutBox15 := by
  decide +kernel

theorem ppmp_node_rmppppStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0.coordinate.updates = some ppmp_node_rmppppStage0.coordinate.final := by
  let chunks := ppmp_node_rmppppStage0CutData1 ++ (ppmp_node_rmppppStage0CutData2 ++ (ppmp_node_rmppppStage0CutData3 ++ (ppmp_node_rmppppStage0CutData4 ++ (ppmp_node_rmppppStage0CutData5 ++ (ppmp_node_rmppppStage0CutData6 ++ (ppmp_node_rmppppStage0CutData7 ++ (ppmp_node_rmppppStage0CutData8 ++ (ppmp_node_rmppppStage0CutData9 ++ (ppmp_node_rmppppStage0CutData10 ++ (ppmp_node_rmppppStage0CutData11 ++ (ppmp_node_rmppppStage0CutData12 ++ (ppmp_node_rmppppStage0CutData13 ++ (ppmp_node_rmppppStage0CutData14 ++ (ppmp_node_rmppppStage0CutData15))))))))))))))
  have hUpdates : chunks = ppmp_node_rmppppStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppppStage0CutBox15 = ppmp_node_rmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0Input updates = some ppmp_node_rmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppppStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmppppStage0Cut14_checked (ppmp_node_rmppppStage0Cut15_checked))))))))))))))))

theorem ppmp_node_rmppppStage0Coordinate_checked :
    ppmp_node_rmppppStage0.coordinate.check .ppmp ppmp_node_rmppppStage0Input ppmp_node_rmppppStage0Facts3 ppmp_node_rmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppppStage0Factors_checked ppmp_node_rmppppStage0Cuts_checked

theorem ppmp_node_rmppppStage0_checked : ppmp_node_rmppppStage0.check .ppmp ppmp_node_rmppppStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppppStage0Signs_checked ppmp_node_rmppppStage0Area_checked (ppmp_node_rmppppStage0Records_eq ▸ ppmp_node_rmppppStage0Coordinate_checked)

def ppmp_node_rmppppStage1Input : Box := [((mkRat (410543) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (862267) 1000000)), ((mkRat (107431) 1000000), (mkRat (224379) 1000000)), ((mkRat (26679) 250000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (821491) 1000000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (100339) 200000), (mkRat (406851) 500000)), ((mkRat (173093) 250000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]

def ppmp_node_rmppppStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmppppStage1SignData1 : List SignStep := (ppmp_node_rmppppStage1.signs.drop 0).take 8
def ppmp_node_rmppppStage1Facts1 : List SFact := ppmp_node_rmppppStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage1Facts0
theorem ppmp_node_rmppppStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts0 ppmp_node_rmppppStage1SignData1 = some ppmp_node_rmppppStage1Facts1 := by
  decide +kernel

def ppmp_node_rmppppStage1SignData2 : List SignStep := (ppmp_node_rmppppStage1.signs.drop 8).take 8
def ppmp_node_rmppppStage1Facts2 : List SFact := ppmp_node_rmppppStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage1Facts1
theorem ppmp_node_rmppppStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts1 ppmp_node_rmppppStage1SignData2 = some ppmp_node_rmppppStage1Facts2 := by
  decide +kernel

def ppmp_node_rmppppStage1SignData3 : List SignStep := (ppmp_node_rmppppStage1.signs.drop 16).take 4
def ppmp_node_rmppppStage1Facts3 : List SFact := ppmp_node_rmppppStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppppStage1Facts2
theorem ppmp_node_rmppppStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts2 ppmp_node_rmppppStage1SignData3 = some ppmp_node_rmppppStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmppppStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts0 ppmp_node_rmppppStage1.signs = some ppmp_node_rmppppStage1Facts3 := by
  let chunks := ppmp_node_rmppppStage1SignData1 ++ (ppmp_node_rmppppStage1SignData2 ++ (ppmp_node_rmppppStage1SignData3))
  have hSteps : chunks = ppmp_node_rmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts0 steps = some ppmp_node_rmppppStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppppStage1Signs1_checked (replaySigns_compose ppmp_node_rmppppStage1Signs2_checked (ppmp_node_rmppppStage1Signs3_checked)))

theorem ppmp_node_rmppppStage1Seeds0_checked :
    (listSlice ppmp_node_rmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Seeds1_checked :
    (listSlice ppmp_node_rmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Seeds2_checked :
    (listSlice ppmp_node_rmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Seeds3_checked :
    (listSlice ppmp_node_rmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Seeds4_checked :
    (listSlice ppmp_node_rmppppStage1.area.seeds (32,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Seeds_checked : ppmp_node_rmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage1Seeds0_checked, ppmp_node_rmppppStage1Seeds1_checked, ppmp_node_rmppppStage1Seeds2_checked, ppmp_node_rmppppStage1Seeds3_checked, ppmp_node_rmppppStage1Seeds4_checked]

def ppmp_node_rmppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (410543) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (474896701859) 500000000000))⟩,
    ⟨38, true, ((mkRat (254897179471) 500000000000))⟩,
    ⟨49, true, ((mkRat (11643313897) 62500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (247133848351) 250000000000))⟩,
    ⟨38, false, ((mkRat (189220480891) 200000000000))⟩,
    ⟨39, false, ((mkRat (827565935073) 1000000000000))⟩,
    ⟨47, false, ((mkRat (48433222367) 50000000000))⟩,
    ⟨48, false, ((mkRat (46238426853) 62500000000))⟩,
    ⟨134, false, ((mkRat (41080045931) 62500000000))⟩,
    ⟨138, false, ((mkRat (52256240039) 62500000000))⟩,
    ⟨234, false, ((mkRat (654578105419) 1000000000000))⟩,
    ⟨347, false, ((mkRat (111199788777) 250000000000))⟩,
    ⟨348, false, ((mkRat (315516893517) 500000000000))⟩,
    ⟨478, false, ((mkRat (49939016589) 100000000000))⟩,
    ⟨48, true, ((mkRat (372293) 1000000))⟩,
    ⟨49, false, ((mkRat (110763) 200000))⟩,
    ⟨36, true, ((mkRat (48119) 250000))⟩,
    ⟨37, true, ((mkRat (37039) 250000))⟩,
    ⟨347, true, ((mkRat (137053) 1000000))⟩,
    ⟨349, true, ((mkRat (58773) 500000))⟩,
    ⟨78, true, ((mkRat (280263) 1000000))⟩,
    ⟨46, true, ((mkRat (104719) 500000))⟩,
    ⟨368, true, ((mkRat (14761) 125000))⟩,
    ⟨678, true, ((mkRat (100393) 1000000))⟩,
    ⟨389, true, ((mkRat (11857) 100000))⟩,
    ⟨49, true, ((mkRat (239773) 1000000))⟩,
    ⟨48, true, ((mkRat (425773) 1000000))⟩,
    ⟨78, true, ((mkRat (286393) 1000000))⟩,
    ⟨348, true, ((mkRat (82279) 250000))⟩,
    ⟨678, true, ((mkRat (147409) 1000000))⟩,
    ⟨146, true, ((mkRat (56951) 500000))⟩,
    ⟨369, true, ((mkRat (12209) 125000))⟩,
    ⟨78, true, ((mkRat (333409) 1000000))⟩,
    ⟨134, true, ((mkRat (149951) 500000))⟩,
    ⟨37, true, ((mkRat (30883) 200000))⟩,
    ⟨347, true, ((mkRat (73539) 500000))⟩,
    ⟨349, true, ((mkRat (63797) 500000))⟩,
    ⟨46, true, ((mkRat (13607) 62500))⟩,
    ⟨368, true, ((mkRat (5133) 40000))⟩,
    ⟨389, true, ((mkRat (60067) 500000))⟩,
    ⟨49, true, ((mkRat (249821) 1000000))⟩,
    ⟨48, true, ((mkRat (435821) 1000000))⟩,
    ⟨348, true, ((mkRat (42591) 125000))⟩,
    ⟨678, true, ((mkRat (151833) 1000000))⟩,
    ⟨146, true, ((mkRat (116251) 1000000))⟩,
    ⟨369, true, ((mkRat (49789) 500000))⟩,
    ⟨78, true, ((mkRat (337833) 1000000))⟩,
    ⟨134, true, ((mkRat (302251) 1000000))⟩,
    ⟨37, true, ((mkRat (155839) 1000000))⟩,
    ⟨347, true, ((mkRat (74743) 500000))⟩,
    ⟨349, true, ((mkRat (129741) 1000000))⟩,
    ⟨46, true, ((mkRat (219091) 1000000))⟩,
    ⟨368, true, ((mkRat (25943) 200000))⟩,
    ⟨389, true, ((mkRat (60251) 500000))⟩,
    ⟨49, true, ((mkRat (3937) 15625))⟩,
    ⟨48, true, ((mkRat (27373) 62500))⟩,
    ⟨348, true, ((mkRat (343243) 1000000))⟩,
    ⟨678, true, ((mkRat (152249) 1000000))⟩,
    ⟨146, true, ((mkRat (23303) 200000))⟩,
    ⟨369, true, ((mkRat (99837) 1000000))⟩,
    ⟨78, true, ((mkRat (338249) 1000000))⟩,
    ⟨134, true, ((mkRat (60503) 200000))⟩,
    ⟨37, true, ((mkRat (156181) 1000000))⟩,
    ⟨347, true, ((mkRat (18753) 125000))⟩,
    ⟨349, true, ((mkRat (32553) 250000))⟩,
    ⟨368, true, ((mkRat (129961) 1000000))⟩,
    ⟨389, true, ((mkRat (60293) 500000))⟩,
    ⟨49, true, ((mkRat (252439) 1000000))⟩,
    ⟨348, true, ((mkRat (171899) 500000))⟩,
    ⟨146, true, ((mkRat (1821) 15625))⟩,
    ⟨369, true, ((mkRat (99883) 1000000))⟩,
    ⟨134, true, ((mkRat (18909) 62500))⟩,
    ⟨37, true, ((mkRat (156257) 1000000))⟩,
    ⟨347, true, ((mkRat (2346) 15625))⟩,
    ⟨349, true, ((mkRat (32579) 250000))⟩,
    ⟨389, true, ((mkRat (24121) 200000))⟩,
    ⟨49, true, ((mkRat (252543) 1000000))⟩,
    ⟨348, true, ((mkRat (343921) 1000000))⟩,
    ⟨146, true, ((mkRat (29137) 250000))⟩,
    ⟨134, true, ((mkRat (75637) 250000))⟩,
    ⟨37, true, ((mkRat (78137) 500000))⟩,
    ⟨347, true, ((mkRat (15017) 100000))⟩,
    ⟨349, true, ((mkRat (130339) 1000000))⟩,
    ⟨389, true, ((mkRat (120609) 1000000))⟩,
    ⟨49, true, ((mkRat (126283) 500000))⟩,
    ⟨348, true, ((mkRat (85987) 250000))⟩,
    ⟨37, true, ((mkRat (78139) 500000))⟩,
    ⟨347, true, ((mkRat (4693) 31250))⟩,
    ⟨349, true, ((mkRat (16293) 125000))⟩,
    ⟨389, true, ((mkRat (12061) 100000))⟩,
    ⟨49, true, ((mkRat (252571) 1000000))⟩,
    ⟨48, true, ((mkRat (438571) 1000000))⟩,
    ⟨348, true, ((mkRat (171977) 500000))⟩,
    ⟨37, true, ((mkRat (156279) 1000000))⟩,
    ⟨347, true, ((mkRat (150177) 1000000))⟩,
    ⟨349, true, ((mkRat (26069) 200000))⟩,
    ⟨46, true, ((mkRat (21943) 100000))⟩,
    ⟨49, true, ((mkRat (63143) 250000))⟩,
    ⟨39, true, ((mkRat (526323) 1000000))⟩,
    ⟨48, true, ((mkRat (109643) 250000))⟩]
theorem ppmp_node_rmppppStage1Records_eq : ppmp_node_rmppppStage1Records = ppmp_node_rmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppppStage1Area0_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area1_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area2_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area3_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area4_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area5_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area6_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area7_checked :
    ppmp_node_rmppppStage1.area.checkSlice .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records (84,2) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Area_checked :
    ppmp_node_rmppppStage1.area.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 2)] ppmp_node_rmppppStage1Records_eq (by decide +kernel) ppmp_node_rmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage1Area0_checked, ppmp_node_rmppppStage1Area1_checked, ppmp_node_rmppppStage1Area2_checked, ppmp_node_rmppppStage1Area3_checked, ppmp_node_rmppppStage1Area4_checked, ppmp_node_rmppppStage1Area5_checked, ppmp_node_rmppppStage1Area6_checked, ppmp_node_rmppppStage1Area7_checked]

theorem ppmp_node_rmppppStage1Factors0_checked :
    (listSlice ppmp_node_rmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Factors1_checked :
    (listSlice ppmp_node_rmppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Factors2_checked :
    (listSlice ppmp_node_rmppppStage1.coordinate.factors (16,1)).all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppppStage1Factors_checked : ppmp_node_rmppppStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppppStage1Factors0_checked, ppmp_node_rmppppStage1Factors1_checked, ppmp_node_rmppppStage1Factors2_checked]

def ppmp_node_rmppppStage1CutData1 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmppppStage1CutBox1 : Box := [((mkRat (415627) 1000000), (mkRat (34819) 40000)), ((mkRat (414477) 1000000), (mkRat (86103) 100000)), ((mkRat (21571) 200000), (mkRat (224379) 1000000)), ((mkRat (53419) 500000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (821491) 1000000), 1), ((mkRat (58727) 200000), (mkRat (75671) 125000)), ((mkRat (512459) 1000000), (mkRat (406851) 500000)), ((mkRat (173093) 250000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]
theorem ppmp_node_rmppppStage1Cut1_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1CutData1 = some ppmp_node_rmppppStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData2 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmppppStage1CutBox2 : Box := [((mkRat (415627) 1000000), (mkRat (867409) 1000000)), ((mkRat (414477) 1000000), (mkRat (86103) 100000)), ((mkRat (21571) 200000), (mkRat (224379) 1000000)), ((mkRat (53419) 500000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (81323) 100000)), ((mkRat (257043) 1000000), (mkRat (75671) 125000)), ((mkRat (821491) 1000000), 1), ((mkRat (18663) 62500), (mkRat (604947) 1000000)), ((mkRat (512459) 1000000), (mkRat (813071) 1000000)), ((mkRat (697271) 1000000), 1), ((mkRat (380617) 1000000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (108557) 125000))]
theorem ppmp_node_rmppppStage1Cut2_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox1 ppmp_node_rmppppStage1CutData2 = some ppmp_node_rmppppStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData3 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmppppStage1CutBox3 : Box := [((mkRat (415627) 1000000), (mkRat (867409) 1000000)), ((mkRat (414477) 1000000), (mkRat (86103) 100000)), ((mkRat (21571) 200000), (mkRat (224379) 1000000)), ((mkRat (53419) 500000), (mkRat (111879) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15283) 62500), (mkRat (50807) 62500)), ((mkRat (51687) 200000), (mkRat (604947) 1000000)), ((mkRat (821491) 1000000), 1), ((mkRat (18663) 62500), (mkRat (604947) 1000000)), ((mkRat (512459) 1000000), (mkRat (813071) 1000000)), ((mkRat (697271) 1000000), 1), ((mkRat (15391) 40000), (mkRat (762727) 1000000)), ((mkRat (137243) 250000), (mkRat (217079) 250000))]
theorem ppmp_node_rmppppStage1Cut3_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox2 ppmp_node_rmppppStage1CutData3 = some ppmp_node_rmppppStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData4 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmppppStage1CutBox4 : Box := [((mkRat (415627) 1000000), (mkRat (867409) 1000000)), ((mkRat (414477) 1000000), (mkRat (86103) 100000)), ((mkRat (21571) 200000), (mkRat (224273) 1000000)), ((mkRat (53419) 500000), (mkRat (223389) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (772) 3125), (mkRat (50807) 62500)), ((mkRat (51687) 200000), (mkRat (604947) 1000000)), ((mkRat (821491) 1000000), 1), ((mkRat (18663) 62500), (mkRat (604947) 1000000)), ((mkRat (512459) 1000000), (mkRat (813071) 1000000)), ((mkRat (697271) 1000000), 1), ((mkRat (15391) 40000), (mkRat (187027) 250000)), ((mkRat (283911) 500000), (mkRat (217079) 250000))]
theorem ppmp_node_rmppppStage1Cut4_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox3 ppmp_node_rmppppStage1CutData4 = some ppmp_node_rmppppStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData5 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmppppStage1CutBox5 : Box := [((mkRat (208157) 500000), (mkRat (867409) 1000000)), ((mkRat (414673) 1000000), (mkRat (86103) 100000)), ((mkRat (10801) 100000), (mkRat (224273) 1000000)), ((mkRat (53419) 500000), (mkRat (223389) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (772) 3125), (mkRat (50807) 62500)), ((mkRat (51687) 200000), (mkRat (604947) 1000000)), ((mkRat (824991) 1000000), 1), ((mkRat (18663) 62500), (mkRat (604947) 1000000)), ((mkRat (513067) 1000000), (mkRat (813071) 1000000)), ((mkRat (697271) 1000000), 1), ((mkRat (15391) 40000), (mkRat (187027) 250000)), ((mkRat (283911) 500000), (mkRat (217079) 250000))]
theorem ppmp_node_rmppppStage1Cut5_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox4 ppmp_node_rmppppStage1CutData5 = some ppmp_node_rmppppStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData6 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmppppStage1CutBox6 : Box := [((mkRat (208157) 500000), (mkRat (867003) 1000000)), ((mkRat (414673) 1000000), (mkRat (858803) 1000000)), ((mkRat (10801) 100000), (mkRat (224273) 1000000)), ((mkRat (21443) 200000), (mkRat (223389) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (772) 3125), (mkRat (50807) 62500)), ((mkRat (51687) 200000), (mkRat (604947) 1000000)), ((mkRat (824991) 1000000), 1), ((mkRat (299001) 1000000), (mkRat (604947) 1000000)), ((mkRat (513067) 1000000), (mkRat (406427) 500000)), ((mkRat (697271) 1000000), 1), ((mkRat (15391) 40000), (mkRat (187027) 250000)), ((mkRat (283911) 500000), (mkRat (217079) 250000))]
theorem ppmp_node_rmppppStage1Cut6_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox5 ppmp_node_rmppppStage1CutData6 = some ppmp_node_rmppppStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData7 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmppppStage1CutBox7 : Box := [((mkRat (208157) 500000), (mkRat (867003) 1000000)), ((mkRat (414673) 1000000), (mkRat (858803) 1000000)), ((mkRat (10801) 100000), (mkRat (224273) 1000000)), ((mkRat (21443) 200000), (mkRat (223389) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (772) 3125), (mkRat (812729) 1000000)), ((mkRat (51687) 200000), (mkRat (302307) 500000)), ((mkRat (824991) 1000000), 1), ((mkRat (299001) 1000000), (mkRat (302307) 500000)), ((mkRat (513067) 1000000), (mkRat (406427) 500000)), ((mkRat (349777) 500000), 1), ((mkRat (15391) 40000), (mkRat (187027) 250000)), ((mkRat (283911) 500000), (mkRat (173641) 200000))]
theorem ppmp_node_rmppppStage1Cut7_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox6 ppmp_node_rmppppStage1CutData7 = some ppmp_node_rmppppStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData8 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmppppStage1CutBox8 : Box := [((mkRat (208157) 500000), (mkRat (867003) 1000000)), ((mkRat (414673) 1000000), (mkRat (858803) 1000000)), ((mkRat (10801) 100000), (mkRat (224273) 1000000)), ((mkRat (21443) 200000), (mkRat (223389) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247171) 1000000), (mkRat (812729) 1000000)), ((mkRat (129373) 500000), (mkRat (302307) 500000)), ((mkRat (824991) 1000000), 1), ((mkRat (299001) 1000000), (mkRat (302307) 500000)), ((mkRat (513067) 1000000), (mkRat (406427) 500000)), ((mkRat (349777) 500000), 1), ((mkRat (77051) 200000), (mkRat (747763) 1000000)), ((mkRat (283967) 500000), (mkRat (173641) 200000))]
theorem ppmp_node_rmppppStage1Cut8_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox7 ppmp_node_rmppppStage1CutData8 = some ppmp_node_rmppppStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData9 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmppppStage1CutBox9 : Box := [((mkRat (208157) 500000), (mkRat (867003) 1000000)), ((mkRat (207639) 500000), (mkRat (858803) 1000000)), ((mkRat (10829) 100000), (mkRat (111973) 500000)), ((mkRat (21443) 200000), (mkRat (111627) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247171) 1000000), (mkRat (812729) 1000000)), ((mkRat (129373) 500000), (mkRat (302307) 500000)), ((mkRat (412673) 500000), 1), ((mkRat (299001) 1000000), (mkRat (302307) 500000)), ((mkRat (513067) 1000000), (mkRat (406427) 500000)), ((mkRat (349777) 500000), 1), ((mkRat (77051) 200000), (mkRat (747763) 1000000)), ((mkRat (283967) 500000), (mkRat (173641) 200000))]
theorem ppmp_node_rmppppStage1Cut9_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox8 ppmp_node_rmppppStage1CutData9 = some ppmp_node_rmppppStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData10 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmppppStage1CutBox10 : Box := [((mkRat (83313) 200000), (mkRat (867003) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (111973) 500000)), ((mkRat (53633) 500000), (mkRat (111627) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247171) 1000000), (mkRat (812729) 1000000)), ((mkRat (129373) 500000), (mkRat (302307) 500000)), ((mkRat (412673) 500000), 1), ((mkRat (7487) 25000), (mkRat (302307) 500000)), ((mkRat (256787) 500000), (mkRat (406427) 500000)), ((mkRat (349777) 500000), 1), ((mkRat (77051) 200000), (mkRat (747763) 1000000)), ((mkRat (283967) 500000), (mkRat (173641) 200000))]
theorem ppmp_node_rmppppStage1Cut10_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox9 ppmp_node_rmppppStage1CutData10 = some ppmp_node_rmppppStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData11 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmppppStage1CutBox11 : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (111973) 500000)), ((mkRat (53633) 500000), (mkRat (111627) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247171) 1000000), (mkRat (812563) 1000000)), ((mkRat (129373) 500000), (mkRat (302307) 500000)), ((mkRat (412673) 500000), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (77051) 200000), (mkRat (747763) 1000000)), ((mkRat (283967) 500000), (mkRat (173641) 200000))]
theorem ppmp_node_rmppppStage1Cut11_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox10 ppmp_node_rmppppStage1CutData11 = some ppmp_node_rmppppStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData12 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmppppStage1CutBox12 : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (111973) 500000)), ((mkRat (53633) 500000), (mkRat (111627) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247171) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (412673) 500000), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (747763) 1000000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppStage1Cut12_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox11 ppmp_node_rmppppStage1CutData12 = some ppmp_node_rmppppStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmppppStage1CutData13 : List Cut := (ppmp_node_rmppppStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmppppStage1CutBox13 : Box := [((mkRat (83313) 200000), (mkRat (866791) 1000000)), ((mkRat (207639) 500000), (mkRat (429221) 500000)), ((mkRat (10829) 100000), (mkRat (223901) 1000000)), ((mkRat (53633) 500000), (mkRat (22301) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (247219) 1000000), (mkRat (812563) 1000000)), ((mkRat (4048) 15625), (mkRat (75557) 125000)), ((mkRat (25797) 31250), 1), ((mkRat (7487) 25000), (mkRat (75557) 125000)), ((mkRat (256787) 500000), (mkRat (812623) 1000000)), ((mkRat (700427) 1000000), 1), ((mkRat (385439) 1000000), (mkRat (373817) 500000)), ((mkRat (284031) 500000), (mkRat (108519) 125000))]
theorem ppmp_node_rmppppStage1Cut13_checked : fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1CutBox12 ppmp_node_rmppppStage1CutData13 = some ppmp_node_rmppppStage1CutBox13 := by
  decide +kernel

theorem ppmp_node_rmppppStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1.coordinate.updates = some ppmp_node_rmppppStage1.coordinate.final := by
  let chunks := ppmp_node_rmppppStage1CutData1 ++ (ppmp_node_rmppppStage1CutData2 ++ (ppmp_node_rmppppStage1CutData3 ++ (ppmp_node_rmppppStage1CutData4 ++ (ppmp_node_rmppppStage1CutData5 ++ (ppmp_node_rmppppStage1CutData6 ++ (ppmp_node_rmppppStage1CutData7 ++ (ppmp_node_rmppppStage1CutData8 ++ (ppmp_node_rmppppStage1CutData9 ++ (ppmp_node_rmppppStage1CutData10 ++ (ppmp_node_rmppppStage1CutData11 ++ (ppmp_node_rmppppStage1CutData12 ++ (ppmp_node_rmppppStage1CutData13))))))))))))
  have hUpdates : chunks = ppmp_node_rmppppStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppppStage1CutBox13 = ppmp_node_rmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1Input updates = some ppmp_node_rmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppppStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmppppStage1Cut12_checked (ppmp_node_rmppppStage1Cut13_checked))))))))))))))

theorem ppmp_node_rmppppStage1Coordinate_checked :
    ppmp_node_rmppppStage1.coordinate.check .ppmp ppmp_node_rmppppStage1Input ppmp_node_rmppppStage1Facts3 ppmp_node_rmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppppStage1Factors_checked ppmp_node_rmppppStage1Cuts_checked

theorem ppmp_node_rmppppStage1_checked : ppmp_node_rmppppStage1.check .ppmp ppmp_node_rmppppStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppppStage1Signs_checked ppmp_node_rmppppStage1Area_checked (ppmp_node_rmppppStage1Records_eq ▸ ppmp_node_rmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
