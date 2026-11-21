module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmmpmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmmpmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (1835739) 1133750000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 9) false ((mkRat (9436210597) 226750000000)),
    .support ⟨(0, 1, 5), [], 7, ((1, 5, 7), true)⟩ 3 7 true,
    .support ⟨(0, 4, 5), [], 7, ((4, 5, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 3, ((3, 5, 8), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(5, 7, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 2, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 5, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨2, 0, 4, 6, 7⟩ ((2, 6, 7), false),
    .plucker ⟨2, 0, 4, 6, 8⟩ ((2, 6, 8), false),
    .plucker ⟨2, 0, 4, 6, 9⟩ ((2, 6, 9), false),
    .plucker ⟨5, 0, 1, 6, 9⟩ ((5, 6, 9), false),
    .plucker ⟨5, 0, 1, 7, 9⟩ ((5, 7, 9), false),
    .plucker ⟨5, 0, 1, 8, 9⟩ ((5, 8, 9), false),
    .plucker ⟨5, 0, 4, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨5, 0, 4, 6, 8⟩ ((5, 6, 8), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 3, 5, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 3, 5, 6, 9⟩ ((6, 8, 9), false),
    .capacity ⟨(0, 7, 9), [5], 6, ((0, 6, 7), false)⟩ false ((mkRat (589124739957) 1000000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 7) true .box, ((mkRat (11027) 12500))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (589124739957) 1000000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (90232919711) 113375000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (1, 3, 8) true .box, ((mkRat (219426519253) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (139121363997) 250000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (134276060077029) 226750000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (394577) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [44, 28, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [47, 7, 13], ⟨areaIndex (4, 5, 9), false, ((mkRat (48101) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [47, 31, 13], ⟨areaIndex (0, 4, 5), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [55, 26, 28], ⟨areaIndex (4, 7, 9), false, ((mkRat (529769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [56, 26, 29], ⟨areaIndex (4, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 9, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (512011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [1, 10, 2, 6, 43], ⟨areaIndex (0, 2, 9), true, ((mkRat (13021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 63, 7, 47], ⟨areaIndex (0, 2, 5), true, ((mkRat (29563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [4, 13, 6, 12, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (31059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 5⟩), [16, 64, 17, 2, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (48767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (95351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [26, 5, 29, 3, 56], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 5⟩), [67, 7, 66, 3, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (4217) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [67, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (99303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [66, 8, 30, 2, 59], ⟨areaIndex (2, 4, 6), true, ((mkRat (55181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 9⟩), [70, 7, 66, 10, 41], ⟨areaIndex (4, 5, 9), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [69, 8, 30, 3, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (135663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [72, 8, 30, 10, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (56963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [19, 13, 23, 7, 58], ⟨areaIndex (0, 1, 5), true, ((mkRat (21577) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [26, 14, 28, 10, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [26, 15, 29, 10, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 3 4 7 9), [76, 1, 28, 2, 26, 62, 55], ⟨areaIndex (0, 2, 9), true, ((mkRat (182591) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 4 7 8 9), [32, 13, 34, 7, 77, 12, 60], ⟨areaIndex (0, 5, 8), true, ((mkRat (100289) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [16, 13, 19, 78, 17, 10, 39], ⟨areaIndex (2, 4, 5), true, ((mkRat (6413) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [1, 19, 67, 75, 3, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (6223) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [26, 75, 10, 81, 68, 19, 43], ⟨areaIndex (1, 5, 9), true, ((mkRat (19159) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [71, 41, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (398319) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [28, 44, 68], ⟨areaIndex (0, 7, 9), false, ((mkRat (133497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 45, 68], ⟨areaIndex (0, 8, 9), false, ((mkRat (335341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [76, 10, 84], ⟨areaIndex (0, 4, 7), true, ((mkRat (71861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [77, 10, 85], ⟨areaIndex (0, 4, 8), true, ((mkRat (222611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [79, 13, 33], ⟨areaIndex (0, 8, 9), true, ((mkRat (286289) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 76], ⟨areaIndex (3, 4, 7), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [26, 29, 77], ⟨areaIndex (3, 4, 8), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [2], ⟨areaIndex (0, 1, 3), true, ((mkRat (347) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 4, false⟩, [39, 82, 13, 75, 0, 47], ⟨areaIndex (0, 4, 5), false, ((mkRat (60507) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 80, 7, 64, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (27501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [83, 25, 11, 64, 3, 67, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (112043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [83, 25, 11, 64, 10, 70, 74], ⟨areaIndex (4, 5, 9), true, ((mkRat (191529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 94, 7, 65, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (20697) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 14, 68, 87, 90, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (103157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [45, 29, 88, 68, 36, 38], ⟨areaIndex (0, 1, 9), false, ((mkRat (175807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [92, 30, 11, 8, 2, 80], ⟨areaIndex (2, 4, 6), true, ((mkRat (13131) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [47, 95, 13, 7, 2, 78], ⟨areaIndex (0, 2, 5), true, ((mkRat (27077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [47, 95, 13, 7, 37, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (30313) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [101, 30, 22, 20, 96, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (1456) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 76, 28, 26, 1, 2, 62], ⟨areaIndex (0, 2, 9), true, ((mkRat (22553) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [56, 97, 29, 26, 43, 46], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 100, 96], ⟨areaIndex (0, 1, 2), true, ((mkRat (87071) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 102], ⟨areaIndex (0, 4, 5), true, ((mkRat (17449) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [104, 95, 13], ⟨areaIndex (0, 4, 5), false, ((mkRat (69567) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [99, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (31731) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (196157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 86, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (64943) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 103, 106, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (151601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 106, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (19843) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 5, 6⟩), [80, 8, 30, 2, 107], ⟨areaIndex (2, 4, 6), true, ((mkRat (71381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [94, 8, 30, 3, 107], ⟨areaIndex (3, 4, 6), true, ((mkRat (177489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [95, 8, 30, 10, 107], ⟨areaIndex (4, 6, 9), true, ((mkRat (18497) 125000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 112, 27, 106, 109, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (107873) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [108, 13, 19, 103, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (11161) 62500))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [106, 18, 30, 105, 8, 17, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (47181) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 14, 94, 13, 89, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (53967) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [116, 26, 88, 94, 13, 109, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (27909) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 109, 14, 87, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (4323) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [43, 91, 37], ⟨areaIndex (1, 3, 4), false, ((mkRat (699773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [113, 41, 8], ⟨areaIndex (0, 2, 6), false, ((mkRat (382119) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [89, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (397301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [109, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (267627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (140181) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 119], ⟨areaIndex (0, 7, 9), true, ((mkRat (146967) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [116, 13, 120], ⟨areaIndex (0, 8, 9), true, ((mkRat (312509) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 121], ⟨areaIndex (3, 4, 7), true, ((mkRat (8043) 20000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 93, 119], ⟨areaIndex (3, 5, 7), true, ((mkRat (155469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 117, 126, 111, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (5597) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [123, 25, 118, 111, 3, 67, 114], ⟨areaIndex (3, 4, 5), true, ((mkRat (16219) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [123, 25, 118, 111, 10, 70, 115], ⟨areaIndex (4, 5, 9), true, ((mkRat (3448) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 132, 126, 112, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (5279) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 130, 12, 112, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (49609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 127, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (109779) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 127, 68, 125, 109, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (43833) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [107, 30, 118, 8, 41, 135], ⟨areaIndex (0, 2, 6), false, ((mkRat (748689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [107, 30, 118, 8, 2, 117], ⟨areaIndex (2, 4, 6), true, ((mkRat (145811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [104, 133, 13, 126, 2, 103], ⟨areaIndex (0, 2, 5), true, ((mkRat (37979) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 133, 13, 126, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (527393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 133, 13, 126, 37, 53], ⟨areaIndex (1, 4, 5), false, ((mkRat (476911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [142, 30, 22, 20, 134, 126], ⟨areaIndex (0, 5, 6), true, ((mkRat (95849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 121, 28, 26, 1, 2, 110], ⟨areaIndex (0, 2, 9), true, ((mkRat (226509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 137, 29, 26, 122, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (295117) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 140, 134], ⟨areaIndex (0, 1, 2), true, ((mkRat (114019) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 143], ⟨areaIndex (0, 4, 5), true, ((mkRat (281849) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [139, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (331811) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 137], ⟨areaIndex (3, 4, 8), true, ((mkRat (81033) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 124, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (523109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 144, 147, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (152643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 147, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (51) 320))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 136], ⟨areaIndex (2, 3, 4), true, ((mkRat (197187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [153, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (101573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [132, 8, 30, 3, 141], ⟨areaIndex (3, 4, 6), true, ((mkRat (96771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [133, 8, 30, 10, 141], ⟨areaIndex (4, 6, 9), true, ((mkRat (40323) 250000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 152, 27, 147, 149, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (109971) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [148, 13, 19, 144, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (180421) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [147, 18, 30, 146, 8, 17, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (19419) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 127, 132, 13, 129, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (123393) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [157, 26, 128, 132, 13, 149, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (13013) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 149, 127, 125, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (57627) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [129, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (207079) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (140239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 159], ⟨areaIndex (0, 4, 5), true, ((mkRat (56619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 160], ⟨areaIndex (0, 7, 9), true, ((mkRat (309393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [157, 13, 161], ⟨areaIndex (0, 8, 9), true, ((mkRat (333101) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 162], ⟨areaIndex (3, 4, 7), true, ((mkRat (104127) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 131, 160], ⟨areaIndex (3, 5, 7), true, ((mkRat (328333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 158, 165, 151, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (22427) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [138, 25, 159, 151, 3, 153, 155], ⟨areaIndex (3, 4, 5), true, ((mkRat (137037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [138, 25, 159, 151, 10, 154, 156], ⟨areaIndex (4, 5, 9), true, ((mkRat (232891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 171, 165, 152, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (213133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 169, 12, 152, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (238757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 166, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (423657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 166, 68, 164, 149, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (231027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [141, 30, 159, 8, 41, 174], ⟨areaIndex (0, 2, 6), false, ((mkRat (731527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [141, 30, 159, 8, 2, 158], ⟨areaIndex (2, 4, 6), true, ((mkRat (77097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 172, 13, 165, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (159669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 172, 13, 165, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (257587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 172, 13, 165, 37, 145], ⟨areaIndex (1, 4, 5), false, ((mkRat (94593) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [181, 30, 22, 20, 173, 165], ⟨areaIndex (0, 5, 6), true, ((mkRat (48787) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 162, 28, 26, 1, 2, 150], ⟨areaIndex (0, 2, 9), true, ((mkRat (56743) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 182], ⟨areaIndex (0, 4, 5), true, ((mkRat (141787) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [178, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (170097) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (417027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [179, 0, 184, 91, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (26687) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 163, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (52469) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 183, 184, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (9579) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 184, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (159783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 175], ⟨areaIndex (2, 3, 4), true, ((mkRat (204383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [191, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (26023) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [171, 8, 30, 3, 180], ⟨areaIndex (3, 4, 6), true, ((mkRat (200763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [172, 8, 30, 10, 180], ⟨areaIndex (4, 6, 9), true, ((mkRat (167323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [30, 187, 22, 184, 181], ⟨areaIndex (0, 5, 6), true, ((mkRat (97739) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 190, 27, 184, 186, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (111789) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [185, 13, 19, 183, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (90727) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 166, 171, 13, 168, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (66667) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [196, 26, 167, 171, 13, 186, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 186, 166, 164, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (242067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [168, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (107129) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [186, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (14617) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 195], ⟨areaIndex (0, 4, 5), true, ((mkRat (283739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 198], ⟨areaIndex (0, 7, 9), true, ((mkRat (159667) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [196, 13, 199], ⟨areaIndex (0, 8, 9), true, ((mkRat (43311) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 200], ⟨areaIndex (3, 4, 7), true, ((mkRat (428067) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 170, 198], ⟨areaIndex (3, 5, 7), true, ((mkRat (338469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 197, 203, 189, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (22449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [177, 25, 195, 189, 3, 191, 193], ⟨areaIndex (3, 4, 5), true, ((mkRat (141133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [177, 25, 195, 189, 10, 192, 194], ⟨areaIndex (4, 5, 9), true, ((mkRat (239739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 209, 203, 190, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (106811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 207, 12, 190, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (466689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 204, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (103429) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 204, 68, 202, 186, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (3761) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [180, 30, 195, 8, 41, 212], ⟨areaIndex (0, 2, 6), false, ((mkRat (144641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [180, 30, 195, 8, 2, 197], ⟨areaIndex (2, 4, 6), true, ((mkRat (79019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 210, 13, 203, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (79911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 210, 13, 203, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (254163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 210, 13, 203, 37, 145], ⟨areaIndex (1, 4, 5), false, ((mkRat (94287) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [219, 30, 22, 20, 211, 203], ⟨areaIndex (0, 5, 6), true, ((mkRat (49057) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 200, 28, 26, 1, 2, 188], ⟨areaIndex (0, 2, 9), true, ((mkRat (227177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 220], ⟨areaIndex (0, 4, 5), true, ((mkRat (142057) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [216, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (172019) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (26669) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [217, 0, 222, 91, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (3342) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 201, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (526037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 221, 222, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (153479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 222, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (159911) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [50, 43, 206, 91, 4], ⟨areaIndex (1, 3, 4), false, ((mkRat (699217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 213], ⟨areaIndex (2, 3, 4), true, ((mkRat (104647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [230, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (105811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [209, 8, 30, 3, 218], ⟨areaIndex (3, 4, 6), true, ((mkRat (204967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [210, 8, 30, 10, 218], ⟨areaIndex (4, 6, 9), true, ((mkRat (17083) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [30, 225, 22, 222, 219], ⟨areaIndex (0, 5, 6), true, ((mkRat (307) 3125))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 228, 27, 222, 224, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (56567) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [223, 13, 19, 221, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (90963) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 204, 209, 13, 206, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (27961) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [235, 26, 205, 209, 13, 224, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (149297) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 224, 204, 202, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (250729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [206, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (17603) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [224, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (302017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 234], ⟨areaIndex (0, 4, 5), true, ((mkRat (3553) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 237], ⟨areaIndex (0, 7, 9), true, ((mkRat (65161) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [235, 13, 238], ⟨areaIndex (0, 8, 9), true, ((mkRat (355431) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 239], ⟨areaIndex (3, 4, 7), true, ((mkRat (436729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 208, 237], ⟨areaIndex (3, 5, 7), true, ((mkRat (6901) 20000))⟩⟩,
    ⟨.relation (.anchorQuad true), [230], ⟨areaIndex (1, 2, 4), false, ((mkRat (395353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 236, 242, 227, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (22459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [215, 25, 234, 227, 3, 230, 232], ⟨areaIndex (3, 4, 5), true, ((mkRat (143483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [215, 25, 234, 227, 10, 231, 233], ⟨areaIndex (4, 5, 9), true, ((mkRat (243647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 249, 242, 228, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (42797) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 246, 12, 228, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (459661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 243, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (81449) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 243, 68, 241, 224, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (248149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [218, 30, 234, 8, 41, 252], ⟨areaIndex (0, 2, 6), false, ((mkRat (71819) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [218, 30, 234, 8, 2, 236], ⟨areaIndex (2, 4, 6), true, ((mkRat (160253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [104, 250, 13, 242, 2, 221], ⟨areaIndex (0, 2, 5), true, ((mkRat (153513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 250, 13, 242, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (252209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 250, 13, 242, 37, 145], ⟨areaIndex (1, 4, 5), false, ((mkRat (470563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [259, 30, 22, 20, 251, 242], ⟨areaIndex (0, 5, 6), true, ((mkRat (49233) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 239, 28, 26, 1, 2, 226], ⟨areaIndex (0, 2, 9), true, ((mkRat (28419) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 254, 29, 26, 229, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (294911) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 257, 251], ⟨areaIndex (0, 1, 2), true, ((mkRat (230249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 260], ⟨areaIndex (0, 4, 5), true, ((mkRat (142233) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [256, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (346253) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 254], ⟨areaIndex (3, 4, 8), true, ((mkRat (434149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 240, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (263561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 261, 264, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (153633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 264, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (79997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [50, 43, 245, 91, 4], ⟨areaIndex (1, 3, 4), false, ((mkRat (138111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 253], ⟨areaIndex (2, 3, 4), true, ((mkRat (212619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [271, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (4279) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [249, 8, 30, 3, 258], ⟨areaIndex (3, 4, 6), true, ((mkRat (207421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [250, 8, 30, 10, 258], ⟨areaIndex (4, 6, 9), true, ((mkRat (86437) 500000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 269, 27, 264, 266, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (114157) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [265, 13, 19, 261, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (22777) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [264, 18, 30, 263, 8, 17, 247], ⟨areaIndex (0, 5, 6), true, ((mkRat (49279) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 243, 249, 13, 245, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (28801) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [275, 26, 244, 249, 13, 266, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (154323) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 266, 243, 241, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (257051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [245, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (448737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [266, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (154731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 277], ⟨areaIndex (0, 4, 5), true, ((mkRat (142279) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 278], ⟨areaIndex (0, 7, 9), true, ((mkRat (66001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [275, 13, 279], ⟨areaIndex (0, 8, 9), true, ((mkRat (9037) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 280], ⟨areaIndex (3, 4, 7), true, ((mkRat (443051) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 248, 278], ⟨areaIndex (3, 5, 7), true, ((mkRat (3493) 10000))⟩⟩,
    ⟨.relation (.anchorQuad true), [271], ⟨areaIndex (1, 2, 4), false, ((mkRat (787381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 276, 283, 268, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (56163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [255, 25, 277, 268, 3, 271, 273], ⟨areaIndex (3, 4, 5), true, ((mkRat (72449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [255, 25, 277, 268, 10, 272, 274], ⟨areaIndex (4, 5, 9), true, ((mkRat (30749) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 290, 283, 269, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (42843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 287, 12, 269, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (455123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 284, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (80609) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 284, 68, 282, 266, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (126829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [258, 30, 277, 8, 41, 293], ⟨areaIndex (0, 2, 6), false, ((mkRat (71517) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [258, 30, 277, 8, 2, 276], ⟨areaIndex (2, 4, 6), true, ((mkRat (40387) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [104, 291, 13, 283, 2, 261], ⟨areaIndex (0, 2, 5), true, ((mkRat (76829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 291, 13, 283, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (502073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 291, 13, 283, 37, 262], ⟨areaIndex (1, 4, 5), false, ((mkRat (469793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 8, false⟩, [104, 291, 13, 283, 46, 61], ⟨areaIndex (4, 5, 8), false, ((mkRat (19827) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [300, 30, 22, 20, 292, 283], ⟨areaIndex (0, 5, 6), true, ((mkRat (6171) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 280, 28, 26, 1, 2, 267], ⟨areaIndex (0, 2, 9), true, ((mkRat (227493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 295, 29, 26, 270, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (583411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 298, 292], ⟨areaIndex (0, 1, 2), true, ((mkRat (460873) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 302], ⟨areaIndex (0, 4, 5), true, ((mkRat (4449) 15625))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [297, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (86887) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 295], ⟨areaIndex (3, 4, 8), true, ((mkRat (219829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 281, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (263967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 303, 306, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (76877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 306, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (80029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [50, 43, 286, 91, 4], ⟨areaIndex (1, 3, 4), false, ((mkRat (684233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 294], ⟨areaIndex (2, 3, 4), true, ((mkRat (42967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [313, 282, 308, 2, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (374847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [313, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (215501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [290, 8, 30, 3, 299], ⟨areaIndex (3, 4, 6), true, ((mkRat (104457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [291, 8, 30, 10, 299], ⟨areaIndex (4, 6, 9), true, ((mkRat (43529) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [308, 19, 290, 21, 301], ⟨areaIndex (1, 3, 4), true, ((mkRat (117907) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [307, 5, 314, 91, 21, 1, 43], ⟨areaIndex (1, 2, 8), true, ((mkRat (12861) 25000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 311, 27, 306, 308, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (114917) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [307, 13, 19, 303, 17, 10, 98], ⟨areaIndex (2, 4, 5), true, ((mkRat (91199) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 6), [306, 18, 30, 305, 8, 17, 288], ⟨areaIndex (0, 5, 6), true, ((mkRat (1981) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 284, 290, 13, 286, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (36689) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [320, 26, 285, 290, 13, 308, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (78847) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [307, 29, 21, 24, 319, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (112543) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 308, 284, 282, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (261553) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [91, 295, 318, 285, 0, 29, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (68071) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [286, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (455059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [308, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (314971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 322], ⟨areaIndex (0, 4, 5), true, ((mkRat (5701) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 323], ⟨areaIndex (0, 7, 9), true, ((mkRat (83189) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [320, 13, 324], ⟨areaIndex (0, 8, 9), true, ((mkRat (365611) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 326], ⟨areaIndex (3, 4, 7), true, ((mkRat (447553) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 289, 323], ⟨areaIndex (3, 5, 7), true, ((mkRat (176041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 321, 330, 310, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (22469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [296, 25, 322, 310, 3, 313, 316], ⟨areaIndex (3, 4, 5), true, ((mkRat (291547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [296, 25, 322, 310, 10, 315, 317], ⟨areaIndex (4, 5, 9), true, ((mkRat (61863) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 336, 330, 311, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (42913) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 334, 12, 311, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (56519) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 331, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (200147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 331, 68, 329, 308, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (128817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [299, 30, 322, 8, 41, 339], ⟨areaIndex (0, 2, 6), false, ((mkRat (713289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [299, 30, 322, 8, 2, 321], ⟨areaIndex (2, 4, 6), true, ((mkRat (5073) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 337, 13, 330, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (40033) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 337, 13, 330, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (500613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 337, 13, 330, 37, 304], ⟨areaIndex (1, 4, 5), false, ((mkRat (116413) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 8, false⟩, [104, 337, 13, 330, 46, 61], ⟨areaIndex (4, 5, 8), false, ((mkRat (634291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 29, 327, 325, 36, 38], ⟨areaIndex (0, 1, 9), false, ((mkRat (219733) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [346, 30, 22, 20, 338, 330], ⟨areaIndex (0, 5, 6), true, ((mkRat (99783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 326, 28, 26, 1, 2, 309], ⟨areaIndex (0, 2, 9), true, ((mkRat (227599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 341, 29, 26, 312, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (144683) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 349], ⟨areaIndex (0, 4, 5), true, ((mkRat (285783) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [343, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (21771) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 341], ⟨areaIndex (3, 4, 8), true, ((mkRat (221817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [344, 0, 352, 91, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (43017) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 328, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (528527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 350, 352, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (154073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 352, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (80153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [50, 43, 333, 91, 4], ⟨areaIndex (1, 3, 4), false, ((mkRat (679731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 340], ⟨areaIndex (2, 3, 4), true, ((mkRat (216311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [360, 329, 354, 2, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (189647) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [360, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (108267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [336, 8, 30, 3, 345], ⟨areaIndex (3, 4, 6), true, ((mkRat (209849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [337, 8, 30, 10, 345], ⟨areaIndex (4, 6, 9), true, ((mkRat (34979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [354, 19, 336, 21, 347], ⟨areaIndex (1, 3, 4), true, ((mkRat (59471) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [30, 355, 22, 352, 346], ⟨areaIndex (0, 5, 6), true, ((mkRat (100033) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [353, 5, 361, 91, 21, 1, 43], ⟨areaIndex (1, 2, 8), true, ((mkRat (103621) 200000))⟩⟩,
    ⟨.relation (.six 0 5 3 4 7 8), [32, 358, 27, 352, 354, 12, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (57801) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [353, 13, 19, 350, 17, 10, 348], ⟨areaIndex (2, 4, 5), true, ((mkRat (22817) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 331, 336, 13, 333, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (14857) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [368, 26, 332, 336, 13, 354, 43], ⟨areaIndex (5, 8, 9), true, ((mkRat (31997) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [353, 29, 21, 24, 367, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (113067) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 354, 331, 329, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (52943) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [91, 341, 365, 332, 0, 29, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (138407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [333, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (459561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [354, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (318947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 366], ⟨areaIndex (0, 4, 5), true, ((mkRat (286033) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 370], ⟨areaIndex (0, 7, 9), true, ((mkRat (33457) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [368, 13, 371], ⟨areaIndex (0, 8, 9), true, ((mkRat (368587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 373], ⟨areaIndex (3, 4, 7), true, ((mkRat (90143) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 335, 370], ⟨areaIndex (3, 5, 7), true, ((mkRat (70783) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 369, 377, 357, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (2809) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [342, 25, 366, 357, 3, 360, 363], ⟨areaIndex (3, 4, 5), true, ((mkRat (146331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [342, 25, 366, 357, 10, 362, 364], ⟨areaIndex (4, 5, 9), true, ((mkRat (7763) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 383, 377, 358, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (215277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 381, 12, 358, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (225097) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 378, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (4981) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 378, 68, 376, 354, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (260453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [345, 30, 366, 8, 41, 386], ⟨areaIndex (0, 2, 6), false, ((mkRat (71209) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [345, 30, 366, 8, 2, 369], ⟨areaIndex (2, 4, 6), true, ((mkRat (40709) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 384, 13, 377, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (32073) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 384, 13, 377, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (499649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 384, 13, 377, 37, 351], ⟨areaIndex (1, 4, 5), false, ((mkRat (92533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 8, false⟩, [104, 384, 13, 377, 46, 61], ⟨areaIndex (4, 5, 8), false, ((mkRat (79243) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 29, 374, 372, 36, 38], ⟨areaIndex (0, 1, 9), false, ((mkRat (878861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [393, 30, 22, 20, 385, 377], ⟨areaIndex (0, 5, 6), true, ((mkRat (3149) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 373, 28, 26, 1, 2, 356], ⟨areaIndex (0, 2, 9), true, ((mkRat (56919) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 388, 29, 26, 359, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (2877) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 396], ⟨areaIndex (0, 4, 5), true, ((mkRat (17923) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [390, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (87209) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 388], ⟨areaIndex (3, 4, 8), true, ((mkRat (446453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [391, 0, 399, 91, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (215797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 375, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (10579) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 397, 399, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (77183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 399, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (160539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [50, 43, 380, 91, 4], ⟨areaIndex (1, 3, 4), false, ((mkRat (676569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 387], ⟨areaIndex (2, 3, 4), true, ((mkRat (13581) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [407, 376, 401, 2, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (95613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [407, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (27153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [383, 8, 30, 3, 392], ⟨areaIndex (3, 4, 6), true, ((mkRat (210461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [384, 8, 30, 10, 392], ⟨areaIndex (4, 6, 9), true, ((mkRat (43853) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [401, 19, 383, 21, 394], ⟨areaIndex (1, 3, 4), true, ((mkRat (119709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [30, 402, 22, 399, 393], ⟨areaIndex (0, 5, 6), true, ((mkRat (5051) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 8), [400, 5, 408, 91, 21, 1, 43], ⟨areaIndex (1, 2, 8), true, ((mkRat (260333) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [400, 13, 19, 397, 17, 10, 395], ⟨areaIndex (2, 4, 5), true, ((mkRat (45657) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 378, 383, 13, 380, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (9361) 62500))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [400, 29, 21, 24, 414, 26, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (28357) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 401, 378, 376, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (53383) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [91, 388, 412, 379, 0, 29, 43], ⟨areaIndex (1, 8, 9), true, ((mkRat (35009) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [380, 3, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (462723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [401, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (160883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 413], ⟨areaIndex (0, 4, 5), true, ((mkRat (14351) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 416], ⟨areaIndex (0, 7, 9), true, ((mkRat (10493) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 418], ⟨areaIndex (3, 4, 7), true, ((mkRat (90583) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 382, 416], ⟨areaIndex (3, 5, 7), true, ((mkRat (5549) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [41, 415, 422, 404, 68, 24, 26], ⟨areaIndex (3, 5, 9), true, ((mkRat (112369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [389, 25, 413, 404, 3, 407, 410], ⟨areaIndex (3, 4, 5), true, ((mkRat (58679) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [389, 25, 413, 404, 10, 409, 411], ⟨areaIndex (4, 5, 9), true, ((mkRat (249071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 427, 422, 405, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (21599) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 2, true⟩, [44, 425, 12, 405, 40, 42], ⟨areaIndex (0, 2, 5), false, ((mkRat (44889) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 0, 3, true⟩, [44, 28, 423, 68, 44], ⟨areaIndex (0, 3, 9), false, ((mkRat (198637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 423, 68, 421, 401, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (65607) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 0, 2, true⟩, [392, 30, 413, 8, 41, 430], ⟨areaIndex (0, 2, 6), false, ((mkRat (711291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 2, 4, false⟩, [392, 30, 413, 8, 2, 415], ⟨areaIndex (2, 4, 6), true, ((mkRat (163167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 428, 13, 422, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (80299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [104, 428, 13, 422, 104], ⟨areaIndex (0, 4, 5), false, ((mkRat (249497) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 428, 13, 422, 37, 398], ⟨areaIndex (1, 4, 5), false, ((mkRat (460551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [51, 29, 419, 417, 36, 38], ⟨areaIndex (0, 1, 9), false, ((mkRat (878813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [437, 30, 22, 20, 91, 3, 435], ⟨areaIndex (0, 3, 6), true, ((mkRat (405109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 5, false⟩, [437, 30, 22, 20, 429, 422], ⟨areaIndex (0, 5, 6), true, ((mkRat (101573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [55, 418, 28, 26, 1, 2, 403], ⟨areaIndex (0, 2, 9), true, ((mkRat (227731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 4, false⟩, [56, 432, 29, 26, 406, 52], ⟨areaIndex (1, 4, 9), false, ((mkRat (573059) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 5) 6), [30, 8, 440], ⟨areaIndex (0, 4, 5), true, ((mkRat (287573) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [434, 18, 20], ⟨areaIndex (1, 2, 4), true, ((mkRat (349167) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [26, 29, 432], ⟨areaIndex (3, 4, 8), true, ((mkRat (112107) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [435, 0, 443, 91, 43], ⟨areaIndex (0, 1, 5), true, ((mkRat (108191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [439, 0, 8, 91, 43], ⟨areaIndex (0, 1, 6), true, ((mkRat (25777) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [1, 420, 2, 4, 43], ⟨areaIndex (0, 2, 7), true, ((mkRat (264623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [2, 13, 441, 443, 104], ⟨areaIndex (0, 2, 5), true, ((mkRat (154603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 13, 68, 443, 104], ⟨areaIndex (0, 3, 5), true, ((mkRat (160729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [24, 3, 26, 1, 431], ⟨areaIndex (2, 3, 4), true, ((mkRat (54489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [451, 421, 445, 2, 43], ⟨areaIndex (2, 4, 8), true, ((mkRat (192333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [451, 10, 26, 2, 43], ⟨areaIndex (2, 4, 9), true, ((mkRat (108843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [427, 8, 30, 3, 436], ⟨areaIndex (3, 4, 6), true, ((mkRat (105437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [428, 8, 30, 10, 436], ⟨areaIndex (4, 6, 9), true, ((mkRat (43941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [30, 446, 22, 443, 437], ⟨areaIndex (0, 5, 6), true, ((mkRat (25441) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 5), [444, 13, 19, 441, 17, 10, 438], ⟨areaIndex (2, 4, 5), true, ((mkRat (182691) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 9), [12, 26, 423, 427, 13, 424, 43], ⟨areaIndex (5, 7, 9), true, ((mkRat (150587) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 34, 445, 423, 421, 28, 45], ⟨areaIndex (4, 7, 9), true, ((mkRat (53687) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 449, 446], ⟨areaIndex (0, 1, 2), true, ((mkRat (92797) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [25, 449, 456], ⟨areaIndex (0, 2, 6), true, ((mkRat (349367) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [454, 43, 8], ⟨areaIndex (0, 3, 6), false, ((mkRat (687477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [445, 3, 45], ⟨areaIndex (0, 4, 8), true, ((mkRat (323741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [30, 8, 456], ⟨areaIndex (0, 4, 5), true, ((mkRat (71941) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 9)), [12, 13, 458], ⟨areaIndex (0, 7, 9), true, ((mkRat (336587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 28, 459], ⟨areaIndex (3, 4, 7), true, ((mkRat (90887) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 7, 9)), [28, 426, 458], ⟨areaIndex (3, 5, 7), true, ((mkRat (88989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 4, false⟩, [433, 25, 456, 449, 3, 451, 454], ⟨areaIndex (3, 4, 5), true, ((mkRat (29389) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 4, 9, true⟩, [433, 25, 456, 449, 10, 453, 455], ⟨areaIndex (4, 5, 9), true, ((mkRat (3119) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [43, 468, 464, 450, 91, 0], ⟨areaIndex (0, 1, 5), true, ((mkRat (13533) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [43, 454, 8, 439, 463, 445], ⟨areaIndex (4, 6, 8), true, ((mkRat (110931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [44, 28, 465, 68, 463, 445, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (131901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 4, false⟩, [436, 30, 456, 8, 3, 468], ⟨areaIndex (3, 4, 6), true, ((mkRat (105483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 5, 4), 6, 3, 7, false⟩, [436, 30, 456, 8, 4, 466, 467], ⟨areaIndex (3, 6, 7), true, ((mkRat (219521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [104, 469, 13, 464, 2, 441], ⟨areaIndex (0, 2, 5), true, ((mkRat (77327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [104, 469, 13, 464, 3, 68], ⟨areaIndex (0, 3, 5), true, ((mkRat (80387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 4, false⟩, [104, 469, 13, 464, 37, 442], ⟨areaIndex (1, 4, 5), false, ((mkRat (459071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 4), 6, 0, 3, false⟩, [477, 30, 22, 20, 91, 3, 476], ⟨areaIndex (0, 3, 6), true, ((mkRat (203001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [56, 472, 29, 26, 45, 463], ⟨areaIndex (0, 8, 9), false, ((mkRat (670499) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 448 (0, 2, 7) true, [((mkRat (-264623) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 2 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 460 (0, 1, 2) false, [((mkRat (-92797) 200000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 4 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 5 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 91 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 452 (2, 4, 8) false, [((mkRat (-192333) 500000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 466 (3, 4, 7) false, [((mkRat (-290887) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 445 (3, 4, 8) false, [((mkRat (-362107) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 470 (0, 1, 5) false, [((mkRat (-13533) 62500), []), (1, [0, 4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 475 (0, 2, 5) true, [((mkRat (-77327) 500000), []), (1, [1, 5])]⟩,
    ⟨.endpoint 467 (3, 5, 7) false, [((mkRat (-88989) 250000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (1, 4, 5) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 473 (3, 4, 6) true, [((mkRat (394517) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 461 (0, 2, 6) true, [((mkRat (-349367) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 474 (3, 6, 7) false, [((mkRat (-219521) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 471 (4, 6, 8) true, [((mkRat (-110931) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 447 (0, 1, 6) false, [((mkRat (-25777) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 472 (4, 8, 9) false, [((mkRat (-131901) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 459 (4, 7, 9) false, [((mkRat (-53687) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (4, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [3, 7]), (1, [4]), (-1, [4, 7]), (1, [5, 6]), (-1, [6])]⟩,
    ⟨.endpoint 476 (0, 3, 5) true, [((mkRat (-80387) 500000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 464 (0, 4, 5) false, [((mkRat (-71941) 250000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 13 (0, 5, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 13]), (1, [5, 12])]⟩,
    ⟨.endpoint 478 (0, 3, 6) true, [((mkRat (-203001) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 462 (0, 3, 6) true, [((mkRat (687477) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(0, 9, 7, 8, 4), true, ((mkRat (5801) 10000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 465, (mkRat (336587) 1000000)⟩, ⟨.record 34, (mkRat (93) 1000)⟩, ⟨.record 32, (mkRat (93) 1000)⟩, ⟨.record 10, (mkRat (347) 500)⟩, ⟨.record 479, (mkRat (670499) 1000000)⟩, ⟨.record 463, (mkRat (323741) 1000000)⟩, ⟨.record 61, (mkRat (529763) 1000000)⟩⟩, true, ⟨.record 104, (mkRat (168213) 200000)⟩⟩, [((mkRat (-168213) 200000), [3, 11]), ((mkRat (143936301) 100000000), [3, 13]), ((mkRat (168213) 200000), [10]), ((mkRat (-143936301) 100000000), [10, 13]), ((mkRat (143936301) 100000000), [11, 12]), ((mkRat (-143936301) 100000000), [12])]⟩,
    ⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 34 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 24 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 22 (1, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 465 (0, 7, 9) false, [((mkRat (-336587) 1000000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 20 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 12 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 457 (2, 4, 5) true, [((mkRat (-182691) 1000000), []), (1, [1]), (-1, [1, 5]), (1, [3, 5]), (-1, [4])]⟩],
    [⟨0, 1, true, ((mkRat (599943) 1000000))⟩,
    ⟨0, 9, true, ((mkRat (264623) 500000))⟩,
    ⟨1, 1, true, ((mkRat (347) 500))⟩,
    ⟨2, 0, true, ((mkRat (92797) 200000))⟩,
    ⟨3, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨4, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨5, 0, true, ((mkRat (347) 500))⟩,
    ⟨6, 10, true, ((mkRat (238833) 500000))⟩,
    ⟨7, 8, true, ((mkRat (71187) 100000))⟩,
    ⟨8, 3, false, ((mkRat (387747) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (587407) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (6653) 8000))⟩,
    ⟨10, 0, false, ((mkRat (943947) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (45877) 200000))⟩,
    ⟨12, 4, false, ((mkRat (791809) 1000000))⟩,
    ⟨12, 5, false, ((mkRat (31721) 50000))⟩,
    ⟨13, 5, true, ((mkRat (77327) 500000))⟩,
    ⟨14, 4, false, ((mkRat (34309) 62500))⟩,
    ⟨15, 3, true, ((mkRat (205847) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (50959) 125000))⟩,
    ⟨16, 6, false, ((mkRat (715271) 1000000))⟩,
    ⟨17, 7, true, ((mkRat (349367) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (22183) 50000))⟩,
    ⟨19, 7, false, ((mkRat (109501) 125000))⟩,
    ⟨20, 6, true, ((mkRat (10923) 100000))⟩,
    ⟨21, 10, true, ((mkRat (590051) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (304969) 500000))⟩,
    ⟨22, 12, true, ((mkRat (324957) 500000))⟩,
    ⟨22, 13, true, ((mkRat (344697) 1000000))⟩,
    ⟨23, 13, false, ((mkRat (298047) 500000))⟩,
    ⟨24, 12, false, ((mkRat (432381) 500000))⟩,
    ⟨25, 6, false, ((mkRat (425709) 1000000))⟩,
    ⟨26, 5, true, ((mkRat (91053) 500000))⟩,
    ⟨27, 4, true, ((mkRat (325249) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (41229) 250000))⟩,
    ⟨29, 5, true, ((mkRat (237189) 1000000))⟩,
    ⟨30, 7, true, ((mkRat (421339) 1000000))⟩,
    ⟨31, 7, false, ((mkRat (10253) 12500))⟩,
    ⟨32, 12, true, ((mkRat (382477) 500000))⟩,
    ⟨33, 1, false, ((mkRat (943947) 1000000))⟩,
    ⟨34, 8, true, ((mkRat (179049) 250000))⟩,
    ⟨35, 13, false, ((mkRat (146083) 250000))⟩,
    ⟨36, 2, true, ((mkRat (49261) 500000))⟩,
    ⟨3, 2, false, ((mkRat (131361) 500000))⟩,
    ⟨3, 9, true, ((mkRat (764561) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (590513) 1000000))⟩,
    ⟨37, 10, false, ((mkRat (881323) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (813757) 1000000))⟩,
    ⟨8, 3, false, ((mkRat (383887) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (703283) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (10779) 12500))⟩,
    ⟨9, 11, true, ((mkRat (55711) 62500))⟩,
    ⟨10, 0, false, ((mkRat (89687) 100000))⟩,
    ⟨14, 4, false, ((mkRat (266983) 500000))⟩,
    ⟨15, 3, true, ((mkRat (15817) 62500))⟩,
    ⟨15, 5, false, ((mkRat (196427) 500000))⟩,
    ⟨18, 6, false, ((mkRat (212593) 500000))⟩,
    ⟨38, 8, true, ((mkRat (858159) 1000000))⟩,
    ⟨21, 13, false, ((mkRat (580101) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (96563) 250000))⟩,
    ⟨39, 1, false, ((mkRat (901543) 1000000))⟩,
    ⟨23, 13, false, ((mkRat (546261) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (429479) 500000))⟩,
    ⟨25, 6, false, ((mkRat (187909) 500000))⟩,
    ⟨27, 4, true, ((mkRat (347789) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (199629) 1000000))⟩,
    ⟨29, 5, true, ((mkRat (132331) 500000))⟩,
    ⟨30, 7, true, ((mkRat (425669) 1000000))⟩,
    ⟨31, 7, false, ((mkRat (786213) 1000000))⟩,
    ⟨32, 12, true, ((mkRat (791749) 1000000))⟩,
    ⟨40, 7, true, ((mkRat (240557) 500000))⟩,
    ⟨41, 9, true, ((mkRat (777747) 1000000))⟩,
    ⟨41, 13, false, ((mkRat (58863) 125000))⟩,
    ⟨33, 1, false, ((mkRat (89687) 100000))⟩,
    ⟨36, 2, true, ((mkRat (103693) 1000000))⟩,
    ⟨3, 2, false, ((mkRat (196141) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (156597) 200000))⟩,
    ⟨37, 10, false, ((mkRat (877411) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (437407) 500000))⟩,
    ⟨8, 3, false, ((mkRat (75421) 200000))⟩,
    ⟨8, 10, true, ((mkRat (376689) 500000))⟩,
    ⟨9, 9, false, ((mkRat (851043) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (465829) 500000))⟩,
    ⟨10, 0, false, ((mkRat (175749) 200000))⟩,
    ⟨12, 4, false, ((mkRat (520917) 1000000))⟩,
    ⟨15, 3, true, ((mkRat (139283) 500000))⟩,
    ⟨15, 4, true, ((mkRat (382661) 1000000))⟩,
    ⟨15, 5, false, ((mkRat (376849) 1000000))⟩,
    ⟨42, 7, false, ((mkRat (386489) 500000))⟩,
    ⟨38, 8, true, ((mkRat (457109) 500000))⟩,
    ⟨22, 2, false, ((mkRat (182091) 1000000))⟩,
    ⟨22, 12, true, ((mkRat (12628) 15625))⟩,
    ⟨22, 13, true, ((mkRat (50979) 125000))⟩,
    ⟨39, 1, false, ((mkRat (800903) 1000000))⟩,
    ⟨24, 12, false, ((mkRat (213661) 250000))⟩,
    ⟨25, 6, false, ((mkRat (352113) 1000000))⟩,
    ⟨28, 6, true, ((mkRat (113511) 500000))⟩,
    ⟨43, 4, true, ((mkRat (196793) 500000))⟩,
    ⟨29, 5, true, ((mkRat (148317) 500000))⟩,
    ⟨31, 7, false, ((mkRat (375797) 500000))⟩,
    ⟨44, 4, false, ((mkRat (197) 400))⟩,
    ⟨40, 7, true, ((mkRat (287397) 500000))⟩,
    ⟨41, 8, false, ((mkRat (23953) 25000))⟩,
    ⟨41, 9, true, ((mkRat (830093) 1000000))⟩,
    ⟨41, 12, true, ((mkRat (166721) 200000))⟩,
    ⟨41, 13, false, ((mkRat (427417) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (196793) 500000), (mkRat (197) 400)), ((mkRat (148317) 500000), (mkRat (376849) 1000000)), ((mkRat (113511) 500000), (mkRat (352113) 1000000)), ((mkRat (287397) 500000), (mkRat (375797) 500000)), ((mkRat (457109) 500000), (mkRat (23953) 25000)), ((mkRat (830093) 1000000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (166721) 200000), (mkRat (213661) 250000)), ((mkRat (50979) 125000), (mkRat (427417) 1000000))]⟩⟩

def bittt_node_rpmmpmmpmEnd : GeometricLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-510677391717) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-63052254849) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-134484782443) 200000000000)),
    .box (0, 5, 8) true ((mkRat (-36036087649) 1000000000000)),
    .box (0, 6, 7) false ((mkRat (-225823717233) 1000000000000)),
    .box (0, 6, 8) false ((mkRat (-20231038533) 250000000000)),
    .box (0, 6, 9) false ((mkRat (-328652070249) 1000000000000)),
    .box (0, 7, 9) false ((mkRat (-11298115969) 40000000000)),
    .box (0, 8, 9) false ((mkRat (-401614389703) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-43666132537) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-10569921) 400000000)),
    .box (1, 3, 9) true ((mkRat (-10982125767) 100000000000)),
    .box (1, 5, 6) true ((mkRat (8938608447) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-2683667597) 7812500000)),
    .box (1, 5, 8) true ((mkRat (-166236723833) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-24688183871) 200000000000)),
    .box (1, 6, 7) true ((mkRat (12142929117) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-1709992671) 500000000000)),
    .box (1, 7, 9) false ((mkRat (-357162782359) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-384129127349) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-22472056267) 500000000000)),
    .box (2, 4, 6) true ((mkRat (-7412324551) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-12846274121) 62500000000)),
    .box (2, 5, 6) false ((mkRat (30079600661) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-14536742857) 62500000000)),
    .box (2, 5, 8) false ((mkRat (-51335655163) 250000000000)),
    .box (2, 5, 9) false ((mkRat (-12358973757) 100000000000)),
    .box (2, 6, 7) false ((mkRat (-410377990583) 1000000000000)),
    .box (2, 6, 8) false ((mkRat (-176325938389) 500000000000)),
    .box (2, 6, 9) false ((mkRat (-50456959167) 250000000000))],
   .unsigned (2, 7, 9) ((mkRat (40051517203) 1000000000000)) ((mkRat (11725751079) 250000000000))⟩

def bittt_node_rpmmpmmpmStage0Input : Box := [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rpmmpmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmpmStage0SignData1 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmmpmmpmStage0Facts1 : List SFact := bittt_node_rpmmpmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts0
theorem bittt_node_rpmmpmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts0 bittt_node_rpmmpmmpmStage0SignData1 = some bittt_node_rpmmpmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0SignData2 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmmpmmpmStage0Facts2 : List SFact := bittt_node_rpmmpmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts1
theorem bittt_node_rpmmpmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts1 bittt_node_rpmmpmmpmStage0SignData2 = some bittt_node_rpmmpmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0SignData3 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmmpmmpmStage0Facts3 : List SFact := bittt_node_rpmmpmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts2
theorem bittt_node_rpmmpmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts2 bittt_node_rpmmpmmpmStage0SignData3 = some bittt_node_rpmmpmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0SignData4 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmmpmmpmStage0Facts4 : List SFact := bittt_node_rpmmpmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts3
theorem bittt_node_rpmmpmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts3 bittt_node_rpmmpmmpmStage0SignData4 = some bittt_node_rpmmpmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0SignData5 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 32).take 8
def bittt_node_rpmmpmmpmStage0Facts5 : List SFact := bittt_node_rpmmpmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts4
theorem bittt_node_rpmmpmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts4 bittt_node_rpmmpmmpmStage0SignData5 = some bittt_node_rpmmpmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0SignData6 : List SignStep := (bittt_node_rpmmpmmpmStage0.signs.drop 40).take 3
def bittt_node_rpmmpmmpmStage0Facts6 : List SFact := bittt_node_rpmmpmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmStage0Facts5
theorem bittt_node_rpmmpmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts5 bittt_node_rpmmpmmpmStage0SignData6 = some bittt_node_rpmmpmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts0 bittt_node_rpmmpmmpmStage0.signs = some bittt_node_rpmmpmmpmStage0Facts6 := by
  let chunks := bittt_node_rpmmpmmpmStage0SignData1 ++ (bittt_node_rpmmpmmpmStage0SignData2 ++ (bittt_node_rpmmpmmpmStage0SignData3 ++ (bittt_node_rpmmpmmpmStage0SignData4 ++ (bittt_node_rpmmpmmpmStage0SignData5 ++ (bittt_node_rpmmpmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmmpmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts0 steps = some bittt_node_rpmmpmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmmpmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmmpmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmmpmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmmpmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmmpmmpmStage0Signs5_checked (bittt_node_rpmmpmmpmStage0Signs6_checked))))))

theorem bittt_node_rpmmpmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.area.seeds (56,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Seeds_checked : bittt_node_rpmmpmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmpmStage0Seeds0_checked, bittt_node_rpmmpmmpmStage0Seeds1_checked, bittt_node_rpmmpmmpmStage0Seeds2_checked, bittt_node_rpmmpmmpmStage0Seeds3_checked, bittt_node_rpmmpmmpmStage0Seeds4_checked, bittt_node_rpmmpmmpmStage0Seeds5_checked, bittt_node_rpmmpmmpmStage0Seeds6_checked, bittt_node_rpmmpmmpmStage0Seeds7_checked]

def bittt_node_rpmmpmmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (279) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨27, false, ((mkRat (11027) 12500))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨79, false, ((mkRat (589124739957) 1000000000000))⟩,
    ⟨124, false, ((mkRat (90232919711) 113375000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨138, false, ((mkRat (219426519253) 250000000000))⟩,
    ⟨148, false, ((mkRat (139121363997) 250000000000))⟩,
    ⟨149, false, ((mkRat (134276060077029) 226750000000000))⟩,
    ⟨248, false, ((mkRat (394577) 500000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨459, false, ((mkRat (48101) 100000))⟩,
    ⟨45, false, ((mkRat (66701) 100000))⟩,
    ⟨479, false, ((mkRat (529769) 1000000))⟩,
    ⟨489, false, ((mkRat (529763) 1000000))⟩,
    ⟨27, true, ((mkRat (512011) 1000000))⟩,
    ⟨29, true, ((mkRat (13021) 100000))⟩,
    ⟨25, true, ((mkRat (29563) 250000))⟩,
    ⟨35, true, ((mkRat (31059) 250000))⟩,
    ⟨245, true, ((mkRat (48767) 500000))⟩,
    ⟨234, true, ((mkRat (95351) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨345, true, ((mkRat (4217) 31250))⟩,
    ⟨249, true, ((mkRat (99303) 500000))⟩,
    ⟨246, true, ((mkRat (55181) 500000))⟩,
    ⟨459, true, ((mkRat (123099) 1000000))⟩,
    ⟨346, true, ((mkRat (135663) 1000000))⟩,
    ⟨469, true, ((mkRat (56963) 500000))⟩,
    ⟨15, true, ((mkRat (21577) 200000))⟩,
    ⟨479, true, ((mkRat (199293) 1000000))⟩,
    ⟨489, true, ((mkRat (199293) 1000000))⟩,
    ⟨29, true, ((mkRat (182591) 1000000))⟩,
    ⟨58, true, ((mkRat (100289) 1000000))⟩,
    ⟨245, true, ((mkRat (6413) 40000))⟩,
    ⟨135, true, ((mkRat (6223) 50000))⟩,
    ⟨159, true, ((mkRat (19159) 125000))⟩,
    ⟨26, false, ((mkRat (398319) 500000))⟩,
    ⟨79, false, ((mkRat (133497) 250000))⟩,
    ⟨89, false, ((mkRat (335341) 500000))⟩,
    ⟨47, true, ((mkRat (71861) 200000))⟩,
    ⟨48, true, ((mkRat (222611) 1000000))⟩,
    ⟨89, true, ((mkRat (286289) 1000000))⟩,
    ⟨347, true, ((mkRat (385293) 1000000))⟩,
    ⟨348, true, ((mkRat (385293) 1000000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨45, false, ((mkRat (60507) 100000))⟩,
    ⟨359, true, ((mkRat (27501) 250000))⟩,
    ⟨345, true, ((mkRat (112043) 500000))⟩,
    ⟨459, true, ((mkRat (191529) 1000000))⟩,
    ⟨15, true, ((mkRat (20697) 100000))⟩,
    ⟨489, true, ((mkRat (103157) 500000))⟩,
    ⟨19, false, ((mkRat (175807) 200000))⟩,
    ⟨246, true, ((mkRat (13131) 100000))⟩,
    ⟨25, true, ((mkRat (27077) 200000))⟩,
    ⟨145, false, ((mkRat (30313) 62500))⟩,
    ⟨56, true, ((mkRat (1456) 15625))⟩,
    ⟨29, true, ((mkRat (22553) 100000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨12, true, ((mkRat (87071) 200000))⟩,
    ⟨45, true, ((mkRat (17449) 62500))⟩,
    ⟨45, false, ((mkRat (69567) 125000))⟩,
    ⟨124, true, ((mkRat (31731) 100000))⟩,
    ⟨348, true, ((mkRat (196157) 500000))⟩,
    ⟨27, true, ((mkRat (64943) 125000))⟩,
    ⟨25, true, ((mkRat (151601) 1000000))⟩,
    ⟨35, true, ((mkRat (19843) 125000))⟩,
    ⟨246, true, ((mkRat (71381) 500000))⟩,
    ⟨346, true, ((mkRat (177489) 1000000))⟩,
    ⟨469, true, ((mkRat (18497) 125000))⟩,
    ⟨58, true, ((mkRat (107873) 1000000))⟩,
    ⟨245, true, ((mkRat (11161) 62500))⟩,
    ⟨56, true, ((mkRat (47181) 500000))⟩,
    ⟨579, true, ((mkRat (53967) 500000))⟩,
    ⟨589, true, ((mkRat (27909) 250000))⟩,
    ⟨479, true, ((mkRat (4323) 20000))⟩,
    ⟨134, false, ((mkRat (699773) 1000000))⟩,
    ⟨26, false, ((mkRat (382119) 500000))⟩,
    ⟨47, true, ((mkRat (397301) 1000000))⟩,
    ⟨48, true, ((mkRat (267627) 1000000))⟩,
    ⟨45, true, ((mkRat (140181) 500000))⟩,
    ⟨79, true, ((mkRat (146967) 500000))⟩,
    ⟨89, true, ((mkRat (312509) 1000000))⟩,
    ⟨347, true, ((mkRat (8043) 20000))⟩,
    ⟨357, true, ((mkRat (155469) 500000))⟩,
    ⟨359, true, ((mkRat (5597) 50000))⟩,
    ⟨345, true, ((mkRat (16219) 62500))⟩,
    ⟨459, true, ((mkRat (3448) 15625))⟩,
    ⟨15, true, ((mkRat (5279) 25000))⟩,
    ⟨25, false, ((mkRat (49609) 100000))⟩,
    ⟨39, false, ((mkRat (109779) 250000))⟩,
    ⟨489, true, ((mkRat (43833) 200000))⟩,
    ⟨26, false, ((mkRat (748689) 1000000))⟩,
    ⟨246, true, ((mkRat (145811) 1000000))⟩,
    ⟨25, true, ((mkRat (37979) 250000))⟩,
    ⟨45, false, ((mkRat (527393) 1000000))⟩,
    ⟨145, false, ((mkRat (476911) 1000000))⟩,
    ⟨56, true, ((mkRat (95849) 1000000))⟩,
    ⟨29, true, ((mkRat (226509) 1000000))⟩,
    ⟨149, false, ((mkRat (295117) 500000))⟩,
    ⟨12, true, ((mkRat (114019) 250000))⟩,
    ⟨45, true, ((mkRat (281849) 1000000))⟩,
    ⟨124, true, ((mkRat (331811) 1000000))⟩,
    ⟨348, true, ((mkRat (81033) 200000))⟩,
    ⟨27, true, ((mkRat (523109) 1000000))⟩,
    ⟨25, true, ((mkRat (152643) 1000000))⟩,
    ⟨35, true, ((mkRat (51) 320))⟩,
    ⟨234, true, ((mkRat (197187) 1000000))⟩,
    ⟨249, true, ((mkRat (101573) 500000))⟩,
    ⟨346, true, ((mkRat (96771) 500000))⟩,
    ⟨469, true, ((mkRat (40323) 250000))⟩,
    ⟨58, true, ((mkRat (109971) 1000000))⟩,
    ⟨245, true, ((mkRat (180421) 1000000))⟩,
    ⟨56, true, ((mkRat (19419) 200000))⟩,
    ⟨579, true, ((mkRat (123393) 1000000))⟩,
    ⟨589, true, ((mkRat (13013) 100000))⟩,
    ⟨479, true, ((mkRat (57627) 250000))⟩,
    ⟨47, true, ((mkRat (207079) 500000))⟩,
    ⟨48, true, ((mkRat (140239) 500000))⟩,
    ⟨45, true, ((mkRat (56619) 200000))⟩,
    ⟨79, true, ((mkRat (309393) 1000000))⟩,
    ⟨89, true, ((mkRat (333101) 1000000))⟩,
    ⟨347, true, ((mkRat (104127) 250000))⟩,
    ⟨357, true, ((mkRat (328333) 1000000))⟩,
    ⟨359, true, ((mkRat (22427) 200000))⟩,
    ⟨345, true, ((mkRat (137037) 500000))⟩,
    ⟨459, true, ((mkRat (232891) 1000000))⟩,
    ⟨15, true, ((mkRat (213133) 1000000))⟩,
    ⟨25, false, ((mkRat (238757) 500000))⟩,
    ⟨39, false, ((mkRat (423657) 1000000))⟩,
    ⟨489, true, ((mkRat (231027) 1000000))⟩,
    ⟨26, false, ((mkRat (731527) 1000000))⟩,
    ⟨246, true, ((mkRat (77097) 500000))⟩,
    ⟨35, true, ((mkRat (159669) 1000000))⟩,
    ⟨45, false, ((mkRat (257587) 500000))⟩,
    ⟨145, false, ((mkRat (94593) 200000))⟩,
    ⟨56, true, ((mkRat (48787) 500000))⟩,
    ⟨29, true, ((mkRat (56743) 250000))⟩,
    ⟨45, true, ((mkRat (141787) 500000))⟩,
    ⟨124, true, ((mkRat (170097) 500000))⟩,
    ⟨348, true, ((mkRat (417027) 1000000))⟩,
    ⟨15, true, ((mkRat (26687) 125000))⟩,
    ⟨27, true, ((mkRat (52469) 100000))⟩,
    ⟨25, true, ((mkRat (9579) 62500))⟩,
    ⟨35, true, ((mkRat (159783) 1000000))⟩,
    ⟨234, true, ((mkRat (204383) 1000000))⟩,
    ⟨249, true, ((mkRat (26023) 125000))⟩,
    ⟨346, true, ((mkRat (200763) 1000000))⟩,
    ⟨469, true, ((mkRat (167323) 1000000))⟩,
    ⟨56, true, ((mkRat (97739) 1000000))⟩,
    ⟨58, true, ((mkRat (111789) 1000000))⟩,
    ⟨245, true, ((mkRat (90727) 500000))⟩,
    ⟨579, true, ((mkRat (66667) 500000))⟩,
    ⟨589, true, ((mkRat (141699) 1000000))⟩,
    ⟨479, true, ((mkRat (242067) 1000000))⟩,
    ⟨47, true, ((mkRat (107129) 250000))⟩,
    ⟨48, true, ((mkRat (14617) 50000))⟩,
    ⟨45, true, ((mkRat (283739) 1000000))⟩,
    ⟨79, true, ((mkRat (159667) 500000))⟩,
    ⟨89, true, ((mkRat (43311) 125000))⟩,
    ⟨347, true, ((mkRat (428067) 1000000))⟩,
    ⟨357, true, ((mkRat (338469) 1000000))⟩,
    ⟨359, true, ((mkRat (22449) 200000))⟩,
    ⟨345, true, ((mkRat (141133) 500000))⟩,
    ⟨459, true, ((mkRat (239739) 1000000))⟩,
    ⟨15, true, ((mkRat (106811) 500000))⟩,
    ⟨25, false, ((mkRat (466689) 1000000))⟩,
    ⟨39, false, ((mkRat (103429) 250000))⟩,
    ⟨489, true, ((mkRat (3761) 15625))⟩,
    ⟨26, false, ((mkRat (144641) 200000))⟩,
    ⟨246, true, ((mkRat (79019) 500000))⟩,
    ⟨35, true, ((mkRat (79911) 500000))⟩,
    ⟨45, false, ((mkRat (254163) 500000))⟩,
    ⟨145, false, ((mkRat (94287) 200000))⟩,
    ⟨56, true, ((mkRat (49057) 500000))⟩,
    ⟨29, true, ((mkRat (227177) 1000000))⟩,
    ⟨45, true, ((mkRat (142057) 500000))⟩,
    ⟨124, true, ((mkRat (172019) 500000))⟩,
    ⟨348, true, ((mkRat (26669) 62500))⟩,
    ⟨15, true, ((mkRat (3342) 15625))⟩,
    ⟨27, true, ((mkRat (526037) 1000000))⟩,
    ⟨25, true, ((mkRat (153479) 1000000))⟩,
    ⟨35, true, ((mkRat (159911) 1000000))⟩,
    ⟨134, false, ((mkRat (699217) 1000000))⟩,
    ⟨234, true, ((mkRat (104647) 500000))⟩,
    ⟨249, true, ((mkRat (105811) 500000))⟩,
    ⟨346, true, ((mkRat (204967) 1000000))⟩,
    ⟨469, true, ((mkRat (17083) 100000))⟩,
    ⟨56, true, ((mkRat (307) 3125))⟩,
    ⟨58, true, ((mkRat (56567) 500000))⟩,
    ⟨245, true, ((mkRat (90963) 500000))⟩,
    ⟨579, true, ((mkRat (27961) 200000))⟩,
    ⟨589, true, ((mkRat (149297) 1000000))⟩,
    ⟨479, true, ((mkRat (250729) 1000000))⟩,
    ⟨47, true, ((mkRat (17603) 40000))⟩,
    ⟨48, true, ((mkRat (302017) 1000000))⟩,
    ⟨45, true, ((mkRat (3553) 12500))⟩,
    ⟨79, true, ((mkRat (65161) 200000))⟩,
    ⟨89, true, ((mkRat (355431) 1000000))⟩,
    ⟨347, true, ((mkRat (436729) 1000000))⟩,
    ⟨357, true, ((mkRat (6901) 20000))⟩,
    ⟨124, false, ((mkRat (395353) 500000))⟩,
    ⟨359, true, ((mkRat (22459) 200000))⟩,
    ⟨345, true, ((mkRat (143483) 500000))⟩,
    ⟨459, true, ((mkRat (243647) 1000000))⟩,
    ⟨15, true, ((mkRat (42797) 200000))⟩,
    ⟨25, false, ((mkRat (459661) 1000000))⟩,
    ⟨39, false, ((mkRat (81449) 200000))⟩,
    ⟨489, true, ((mkRat (248149) 1000000))⟩,
    ⟨26, false, ((mkRat (71819) 100000))⟩,
    ⟨246, true, ((mkRat (160253) 1000000))⟩,
    ⟨25, true, ((mkRat (153513) 1000000))⟩,
    ⟨45, false, ((mkRat (252209) 500000))⟩,
    ⟨145, false, ((mkRat (470563) 1000000))⟩,
    ⟨56, true, ((mkRat (49233) 500000))⟩,
    ⟨29, true, ((mkRat (28419) 125000))⟩,
    ⟨149, false, ((mkRat (294911) 500000))⟩,
    ⟨12, true, ((mkRat (230249) 500000))⟩,
    ⟨45, true, ((mkRat (142233) 500000))⟩,
    ⟨124, true, ((mkRat (346253) 1000000))⟩,
    ⟨348, true, ((mkRat (434149) 1000000))⟩,
    ⟨27, true, ((mkRat (263561) 500000))⟩,
    ⟨25, true, ((mkRat (153633) 1000000))⟩,
    ⟨35, true, ((mkRat (79997) 500000))⟩,
    ⟨134, false, ((mkRat (138111) 200000))⟩,
    ⟨234, true, ((mkRat (212619) 1000000))⟩,
    ⟨249, true, ((mkRat (4279) 20000))⟩,
    ⟨346, true, ((mkRat (207421) 1000000))⟩,
    ⟨469, true, ((mkRat (86437) 500000))⟩,
    ⟨58, true, ((mkRat (114157) 1000000))⟩,
    ⟨245, true, ((mkRat (22777) 125000))⟩,
    ⟨56, true, ((mkRat (49279) 500000))⟩,
    ⟨579, true, ((mkRat (28801) 200000))⟩,
    ⟨589, true, ((mkRat (154323) 1000000))⟩,
    ⟨479, true, ((mkRat (257051) 1000000))⟩,
    ⟨47, true, ((mkRat (448737) 1000000))⟩,
    ⟨48, true, ((mkRat (154731) 500000))⟩,
    ⟨45, true, ((mkRat (142279) 500000))⟩,
    ⟨79, true, ((mkRat (66001) 200000))⟩,
    ⟨89, true, ((mkRat (9037) 25000))⟩,
    ⟨347, true, ((mkRat (443051) 1000000))⟩,
    ⟨357, true, ((mkRat (3493) 10000))⟩,
    ⟨124, false, ((mkRat (787381) 1000000))⟩,
    ⟨359, true, ((mkRat (56163) 500000))⟩,
    ⟨345, true, ((mkRat (72449) 250000))⟩,
    ⟨459, true, ((mkRat (30749) 125000))⟩,
    ⟨15, true, ((mkRat (42843) 200000))⟩,
    ⟨25, false, ((mkRat (455123) 1000000))⟩,
    ⟨39, false, ((mkRat (80609) 200000))⟩,
    ⟨489, true, ((mkRat (126829) 500000))⟩,
    ⟨26, false, ((mkRat (71517) 100000))⟩,
    ⟨246, true, ((mkRat (40387) 250000))⟩,
    ⟨25, true, ((mkRat (76829) 500000))⟩,
    ⟨45, false, ((mkRat (502073) 1000000))⟩,
    ⟨145, false, ((mkRat (469793) 1000000))⟩,
    ⟨458, false, ((mkRat (19827) 31250))⟩,
    ⟨56, true, ((mkRat (6171) 62500))⟩,
    ⟨29, true, ((mkRat (227493) 1000000))⟩,
    ⟨149, false, ((mkRat (583411) 1000000))⟩,
    ⟨12, true, ((mkRat (460873) 1000000))⟩,
    ⟨45, true, ((mkRat (4449) 15625))⟩,
    ⟨124, true, ((mkRat (86887) 250000))⟩,
    ⟨348, true, ((mkRat (219829) 500000))⟩,
    ⟨27, true, ((mkRat (263967) 500000))⟩,
    ⟨25, true, ((mkRat (76877) 500000))⟩,
    ⟨35, true, ((mkRat (80029) 500000))⟩,
    ⟨134, false, ((mkRat (684233) 1000000))⟩,
    ⟨234, true, ((mkRat (42967) 200000))⟩,
    ⟨248, true, ((mkRat (374847) 1000000))⟩,
    ⟨249, true, ((mkRat (215501) 1000000))⟩,
    ⟨346, true, ((mkRat (104457) 500000))⟩,
    ⟨469, true, ((mkRat (43529) 250000))⟩,
    ⟨134, true, ((mkRat (117907) 500000))⟩,
    ⟨128, true, ((mkRat (12861) 25000))⟩,
    ⟨58, true, ((mkRat (114917) 1000000))⟩,
    ⟨245, true, ((mkRat (91199) 500000))⟩,
    ⟨56, true, ((mkRat (1981) 20000))⟩,
    ⟨579, true, ((mkRat (36689) 250000))⟩,
    ⟨589, true, ((mkRat (78847) 500000))⟩,
    ⟨139, true, ((mkRat (112543) 1000000))⟩,
    ⟨479, true, ((mkRat (261553) 1000000))⟩,
    ⟨189, true, ((mkRat (68071) 250000))⟩,
    ⟨47, true, ((mkRat (455059) 1000000))⟩,
    ⟨48, true, ((mkRat (314971) 1000000))⟩,
    ⟨45, true, ((mkRat (5701) 20000))⟩,
    ⟨79, true, ((mkRat (83189) 250000))⟩,
    ⟨89, true, ((mkRat (365611) 1000000))⟩,
    ⟨347, true, ((mkRat (447553) 1000000))⟩,
    ⟨357, true, ((mkRat (176041) 500000))⟩,
    ⟨359, true, ((mkRat (22469) 200000))⟩,
    ⟨345, true, ((mkRat (291547) 1000000))⟩,
    ⟨459, true, ((mkRat (61863) 250000))⟩,
    ⟨15, true, ((mkRat (42913) 200000))⟩,
    ⟨25, false, ((mkRat (56519) 125000))⟩,
    ⟨39, false, ((mkRat (200147) 500000))⟩,
    ⟨489, true, ((mkRat (128817) 500000))⟩,
    ⟨26, false, ((mkRat (713289) 1000000))⟩,
    ⟨246, true, ((mkRat (5073) 31250))⟩,
    ⟨35, true, ((mkRat (40033) 250000))⟩,
    ⟨45, false, ((mkRat (500613) 1000000))⟩,
    ⟨145, false, ((mkRat (116413) 250000))⟩,
    ⟨458, false, ((mkRat (634291) 1000000))⟩,
    ⟨19, false, ((mkRat (219733) 250000))⟩,
    ⟨56, true, ((mkRat (99783) 1000000))⟩,
    ⟨29, true, ((mkRat (227599) 1000000))⟩,
    ⟨149, false, ((mkRat (144683) 250000))⟩,
    ⟨45, true, ((mkRat (285783) 1000000))⟩,
    ⟨124, true, ((mkRat (21771) 62500))⟩,
    ⟨348, true, ((mkRat (221817) 500000))⟩,
    ⟨15, true, ((mkRat (43017) 200000))⟩,
    ⟨27, true, ((mkRat (528527) 1000000))⟩,
    ⟨25, true, ((mkRat (154073) 1000000))⟩,
    ⟨35, true, ((mkRat (80153) 500000))⟩,
    ⟨134, false, ((mkRat (679731) 1000000))⟩,
    ⟨234, true, ((mkRat (216311) 1000000))⟩,
    ⟨248, true, ((mkRat (189647) 500000))⟩,
    ⟨249, true, ((mkRat (108267) 500000))⟩,
    ⟨346, true, ((mkRat (209849) 1000000))⟩,
    ⟨469, true, ((mkRat (34979) 200000))⟩,
    ⟨134, true, ((mkRat (59471) 250000))⟩,
    ⟨56, true, ((mkRat (100033) 1000000))⟩,
    ⟨128, true, ((mkRat (103621) 200000))⟩,
    ⟨58, true, ((mkRat (57801) 500000))⟩,
    ⟨245, true, ((mkRat (22817) 125000))⟩,
    ⟨579, true, ((mkRat (14857) 100000))⟩,
    ⟨589, true, ((mkRat (31997) 200000))⟩,
    ⟨139, true, ((mkRat (113067) 1000000))⟩,
    ⟨479, true, ((mkRat (52943) 200000))⟩,
    ⟨189, true, ((mkRat (138407) 500000))⟩,
    ⟨47, true, ((mkRat (459561) 1000000))⟩,
    ⟨48, true, ((mkRat (318947) 1000000))⟩,
    ⟨45, true, ((mkRat (286033) 1000000))⟩,
    ⟨79, true, ((mkRat (33457) 100000))⟩,
    ⟨89, true, ((mkRat (368587) 1000000))⟩,
    ⟨347, true, ((mkRat (90143) 200000))⟩,
    ⟨357, true, ((mkRat (70783) 200000))⟩,
    ⟨359, true, ((mkRat (2809) 25000))⟩,
    ⟨345, true, ((mkRat (146331) 500000))⟩,
    ⟨459, true, ((mkRat (7763) 31250))⟩,
    ⟨15, true, ((mkRat (215277) 1000000))⟩,
    ⟨25, false, ((mkRat (225097) 500000))⟩,
    ⟨39, false, ((mkRat (4981) 12500))⟩,
    ⟨489, true, ((mkRat (260453) 1000000))⟩,
    ⟨26, false, ((mkRat (71209) 100000))⟩,
    ⟨246, true, ((mkRat (40709) 250000))⟩,
    ⟨35, true, ((mkRat (32073) 200000))⟩,
    ⟨45, false, ((mkRat (499649) 1000000))⟩,
    ⟨145, false, ((mkRat (92533) 200000))⟩,
    ⟨458, false, ((mkRat (79243) 125000))⟩,
    ⟨19, false, ((mkRat (878861) 1000000))⟩,
    ⟨56, true, ((mkRat (3149) 31250))⟩,
    ⟨29, true, ((mkRat (56919) 250000))⟩,
    ⟨149, false, ((mkRat (2877) 5000))⟩,
    ⟨45, true, ((mkRat (17923) 62500))⟩,
    ⟨124, true, ((mkRat (87209) 250000))⟩,
    ⟨348, true, ((mkRat (446453) 1000000))⟩,
    ⟨15, true, ((mkRat (215797) 1000000))⟩,
    ⟨27, true, ((mkRat (10579) 20000))⟩,
    ⟨25, true, ((mkRat (77183) 500000))⟩,
    ⟨35, true, ((mkRat (160539) 1000000))⟩,
    ⟨134, false, ((mkRat (676569) 1000000))⟩,
    ⟨234, true, ((mkRat (13581) 62500))⟩,
    ⟨248, true, ((mkRat (95613) 250000))⟩,
    ⟨249, true, ((mkRat (27153) 125000))⟩,
    ⟨346, true, ((mkRat (210461) 1000000))⟩,
    ⟨469, true, ((mkRat (43853) 250000))⟩,
    ⟨134, true, ((mkRat (119709) 500000))⟩,
    ⟨56, true, ((mkRat (5051) 50000))⟩,
    ⟨128, true, ((mkRat (260333) 500000))⟩,
    ⟨245, true, ((mkRat (45657) 250000))⟩,
    ⟨579, true, ((mkRat (9361) 62500))⟩,
    ⟨139, true, ((mkRat (28357) 250000))⟩,
    ⟨479, true, ((mkRat (53383) 200000))⟩,
    ⟨189, true, ((mkRat (35009) 125000))⟩,
    ⟨47, true, ((mkRat (462723) 1000000))⟩,
    ⟨48, true, ((mkRat (160883) 500000))⟩,
    ⟨45, true, ((mkRat (14351) 50000))⟩,
    ⟨79, true, ((mkRat (10493) 31250))⟩,
    ⟨347, true, ((mkRat (90583) 200000))⟩,
    ⟨357, true, ((mkRat (5549) 15625))⟩,
    ⟨359, true, ((mkRat (112369) 1000000))⟩,
    ⟨345, true, ((mkRat (58679) 200000))⟩,
    ⟨459, true, ((mkRat (249071) 1000000))⟩,
    ⟨15, true, ((mkRat (21599) 100000))⟩,
    ⟨25, false, ((mkRat (44889) 100000))⟩,
    ⟨39, false, ((mkRat (198637) 500000))⟩,
    ⟨489, true, ((mkRat (65607) 250000))⟩,
    ⟨26, false, ((mkRat (711291) 1000000))⟩,
    ⟨246, true, ((mkRat (163167) 1000000))⟩,
    ⟨35, true, ((mkRat (80299) 500000))⟩,
    ⟨45, false, ((mkRat (249497) 500000))⟩,
    ⟨145, false, ((mkRat (460551) 1000000))⟩,
    ⟨19, false, ((mkRat (878813) 1000000))⟩,
    ⟨36, true, ((mkRat (405109) 1000000))⟩,
    ⟨56, true, ((mkRat (101573) 1000000))⟩,
    ⟨29, true, ((mkRat (227731) 1000000))⟩,
    ⟨149, false, ((mkRat (573059) 1000000))⟩,
    ⟨45, true, ((mkRat (287573) 1000000))⟩,
    ⟨124, true, ((mkRat (349167) 1000000))⟩,
    ⟨348, true, ((mkRat (112107) 250000))⟩,
    ⟨15, true, ((mkRat (108191) 500000))⟩,
    ⟨16, true, ((mkRat (25777) 250000))⟩,
    ⟨27, true, ((mkRat (264623) 500000))⟩,
    ⟨25, true, ((mkRat (154603) 1000000))⟩,
    ⟨35, true, ((mkRat (160729) 1000000))⟩,
    ⟨234, true, ((mkRat (54489) 250000))⟩,
    ⟨248, true, ((mkRat (192333) 500000))⟩,
    ⟨249, true, ((mkRat (108843) 500000))⟩,
    ⟨346, true, ((mkRat (105437) 500000))⟩,
    ⟨469, true, ((mkRat (43941) 250000))⟩,
    ⟨56, true, ((mkRat (25441) 250000))⟩,
    ⟨245, true, ((mkRat (182691) 1000000))⟩,
    ⟨579, true, ((mkRat (150587) 1000000))⟩,
    ⟨479, true, ((mkRat (53687) 200000))⟩,
    ⟨12, true, ((mkRat (92797) 200000))⟩,
    ⟨26, true, ((mkRat (349367) 1000000))⟩,
    ⟨36, false, ((mkRat (687477) 1000000))⟩,
    ⟨48, true, ((mkRat (323741) 1000000))⟩,
    ⟨45, true, ((mkRat (71941) 250000))⟩,
    ⟨79, true, ((mkRat (336587) 1000000))⟩,
    ⟨347, true, ((mkRat (90887) 200000))⟩,
    ⟨357, true, ((mkRat (88989) 250000))⟩,
    ⟨345, true, ((mkRat (29389) 100000))⟩,
    ⟨459, true, ((mkRat (3119) 12500))⟩,
    ⟨15, true, ((mkRat (13533) 62500))⟩,
    ⟨468, true, ((mkRat (110931) 1000000))⟩,
    ⟨489, true, ((mkRat (131901) 500000))⟩,
    ⟨346, true, ((mkRat (105483) 500000))⟩,
    ⟨367, true, ((mkRat (219521) 500000))⟩,
    ⟨25, true, ((mkRat (77327) 500000))⟩,
    ⟨35, true, ((mkRat (80387) 500000))⟩,
    ⟨145, false, ((mkRat (459071) 1000000))⟩,
    ⟨36, true, ((mkRat (203001) 500000))⟩,
    ⟨89, false, ((mkRat (670499) 1000000))⟩]
theorem bittt_node_rpmmpmmpmStage0Records_eq : bittt_node_rpmmpmmpmStage0Records = bittt_node_rpmmpmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmmpmmpmStage0Area0_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area1_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area2_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area3_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area4_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area5_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area6_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area7_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area8_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area9_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area10_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area11_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area12_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area13_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area14_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area15_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area16_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area17_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area18_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area19_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area20_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area21_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area22_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area23_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area24_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area25_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area26_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area27_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area28_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area29_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area30_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area31_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area32_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area33_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area34_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area35_checked :
    bittt_node_rpmmpmmpmStage0.area.checkSlice .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records (420,3) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Area_checked :
    bittt_node_rpmmpmmpmStage0.area.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmmpmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 3)] bittt_node_rpmmpmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmmpmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmpmStage0Area0_checked, bittt_node_rpmmpmmpmStage0Area1_checked, bittt_node_rpmmpmmpmStage0Area2_checked, bittt_node_rpmmpmmpmStage0Area3_checked, bittt_node_rpmmpmmpmStage0Area4_checked, bittt_node_rpmmpmmpmStage0Area5_checked, bittt_node_rpmmpmmpmStage0Area6_checked, bittt_node_rpmmpmmpmStage0Area7_checked, bittt_node_rpmmpmmpmStage0Area8_checked, bittt_node_rpmmpmmpmStage0Area9_checked, bittt_node_rpmmpmmpmStage0Area10_checked, bittt_node_rpmmpmmpmStage0Area11_checked, bittt_node_rpmmpmmpmStage0Area12_checked, bittt_node_rpmmpmmpmStage0Area13_checked, bittt_node_rpmmpmmpmStage0Area14_checked, bittt_node_rpmmpmmpmStage0Area15_checked, bittt_node_rpmmpmmpmStage0Area16_checked, bittt_node_rpmmpmmpmStage0Area17_checked, bittt_node_rpmmpmmpmStage0Area18_checked, bittt_node_rpmmpmmpmStage0Area19_checked, bittt_node_rpmmpmmpmStage0Area20_checked, bittt_node_rpmmpmmpmStage0Area21_checked, bittt_node_rpmmpmmpmStage0Area22_checked, bittt_node_rpmmpmmpmStage0Area23_checked, bittt_node_rpmmpmmpmStage0Area24_checked, bittt_node_rpmmpmmpmStage0Area25_checked, bittt_node_rpmmpmmpmStage0Area26_checked, bittt_node_rpmmpmmpmStage0Area27_checked, bittt_node_rpmmpmmpmStage0Area28_checked, bittt_node_rpmmpmmpmStage0Area29_checked, bittt_node_rpmmpmmpmStage0Area30_checked, bittt_node_rpmmpmmpmStage0Area31_checked, bittt_node_rpmmpmmpmStage0Area32_checked, bittt_node_rpmmpmmpmStage0Area33_checked, bittt_node_rpmmpmmpmStage0Area34_checked, bittt_node_rpmmpmmpmStage0Area35_checked]

theorem bittt_node_rpmmpmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors4_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors5_checked :
    (listSlice bittt_node_rpmmpmmpmStage0.coordinate.factors (40,5)).all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Factors_checked : bittt_node_rpmmpmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmmpmmpmStage0Factors0_checked, bittt_node_rpmmpmmpmStage0Factors1_checked, bittt_node_rpmmpmmpmStage0Factors2_checked, bittt_node_rpmmpmmpmStage0Factors3_checked, bittt_node_rpmmpmmpmStage0Factors4_checked, bittt_node_rpmmpmmpmStage0Factors5_checked]

def bittt_node_rpmmpmmpmStage0CutData1 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmmpmmpmStage0CutBox1 : Box := [((mkRat (92797) 200000), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (264623) 500000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0CutData1 = some bittt_node_rpmmpmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData2 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmmpmmpmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (238833) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox1 bittt_node_rpmmpmmpmStage0CutData2 = some bittt_node_rpmmpmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData3 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmmpmmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (387747) 1000000)), ((mkRat (45877) 200000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (587407) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox2 bittt_node_rpmmpmmpmStage0CutData3 = some bittt_node_rpmmpmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData4 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmmpmmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (45877) 200000), (mkRat (34309) 62500)), ((mkRat (77327) 500000), (mkRat (31721) 50000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (587407) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox3 bittt_node_rpmmpmmpmStage0CutData4 = some bittt_node_rpmmpmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData5 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmmpmmpmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (45877) 200000), (mkRat (34309) 62500)), ((mkRat (77327) 500000), (mkRat (50959) 125000)), ((mkRat (93) 1000), (mkRat (22183) 50000)), ((mkRat (349367) 1000000), (mkRat (109501) 125000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (587407) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox4 bittt_node_rpmmpmmpmStage0CutData5 = some bittt_node_rpmmpmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData6 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmmpmmpmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (45877) 200000), (mkRat (34309) 62500)), ((mkRat (77327) 500000), (mkRat (50959) 125000)), ((mkRat (10923) 100000), (mkRat (22183) 50000)), ((mkRat (349367) 1000000), (mkRat (109501) 125000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (590051) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (324957) 500000), (mkRat (441077) 500000)), ((mkRat (344697) 1000000), (mkRat (304969) 500000))]
theorem bittt_node_rpmmpmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox5 bittt_node_rpmmpmmpmStage0CutData6 = some bittt_node_rpmmpmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData7 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmmpmmpmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (325249) 1000000), (mkRat (34309) 62500)), ((mkRat (91053) 500000), (mkRat (50959) 125000)), ((mkRat (10923) 100000), (mkRat (425709) 1000000)), ((mkRat (349367) 1000000), (mkRat (109501) 125000)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (590051) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (324957) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (298047) 500000))]
theorem bittt_node_rpmmpmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox6 bittt_node_rpmmpmmpmStage0CutData7 = some bittt_node_rpmmpmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData8 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmmpmmpmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (325249) 1000000), (mkRat (34309) 62500)), ((mkRat (237189) 1000000), (mkRat (50959) 125000)), ((mkRat (41229) 250000), (mkRat (425709) 1000000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (71187) 100000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (590051) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (382477) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (298047) 500000))]
theorem bittt_node_rpmmpmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox7 bittt_node_rpmmpmmpmStage0CutData8 = some bittt_node_rpmmpmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData9 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmmpmmpmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (205847) 1000000), (mkRat (387747) 1000000)), ((mkRat (325249) 1000000), (mkRat (34309) 62500)), ((mkRat (237189) 1000000), (mkRat (50959) 125000)), ((mkRat (41229) 250000), (mkRat (425709) 1000000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (179049) 250000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (590051) 1000000), (mkRat (441077) 500000)), ((mkRat (6653) 8000), 1), ((mkRat (382477) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (146083) 250000))]
theorem bittt_node_rpmmpmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox8 bittt_node_rpmmpmmpmStage0CutData9 = some bittt_node_rpmmpmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData10 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmmpmmpmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (205847) 1000000), (mkRat (383887) 1000000)), ((mkRat (325249) 1000000), (mkRat (34309) 62500)), ((mkRat (237189) 1000000), (mkRat (50959) 125000)), ((mkRat (41229) 250000), (mkRat (425709) 1000000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (813757) 1000000), 1), ((mkRat (764561) 1000000), (mkRat (11027) 12500)), ((mkRat (590513) 1000000), (mkRat (881323) 1000000)), ((mkRat (6653) 8000), 1), ((mkRat (382477) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (146083) 250000))]
theorem bittt_node_rpmmpmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox9 bittt_node_rpmmpmmpmStage0CutData10 = some bittt_node_rpmmpmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData11 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmmpmmpmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (205847) 1000000), (mkRat (383887) 1000000)), ((mkRat (325249) 1000000), (mkRat (266983) 500000)), ((mkRat (237189) 1000000), (mkRat (50959) 125000)), ((mkRat (41229) 250000), (mkRat (425709) 1000000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (813757) 1000000), 1), ((mkRat (764561) 1000000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (881323) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (382477) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (146083) 250000))]
theorem bittt_node_rpmmpmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox10 bittt_node_rpmmpmmpmStage0CutData11 = some bittt_node_rpmmpmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData12 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmmpmmpmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (943947) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (15817) 62500), (mkRat (383887) 1000000)), ((mkRat (325249) 1000000), (mkRat (266983) 500000)), ((mkRat (237189) 1000000), (mkRat (196427) 500000)), ((mkRat (41229) 250000), (mkRat (212593) 500000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (858159) 1000000), 1), ((mkRat (764561) 1000000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (881323) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (382477) 500000), (mkRat (432381) 500000)), ((mkRat (344697) 1000000), (mkRat (580101) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox11 bittt_node_rpmmpmmpmStage0CutData12 = some bittt_node_rpmmpmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData13 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmmpmmpmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (901543) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (15817) 62500), (mkRat (383887) 1000000)), ((mkRat (325249) 1000000), (mkRat (266983) 500000)), ((mkRat (237189) 1000000), (mkRat (196427) 500000)), ((mkRat (41229) 250000), (mkRat (187909) 500000)), ((mkRat (421339) 1000000), (mkRat (10253) 12500)), ((mkRat (858159) 1000000), 1), ((mkRat (764561) 1000000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (881323) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (382477) 500000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (546261) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox12 bittt_node_rpmmpmmpmStage0CutData13 = some bittt_node_rpmmpmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData14 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmmpmmpmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (901543) 1000000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (15817) 62500), (mkRat (383887) 1000000)), ((mkRat (347789) 1000000), (mkRat (266983) 500000)), ((mkRat (132331) 500000), (mkRat (196427) 500000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (425669) 1000000), (mkRat (786213) 1000000)), ((mkRat (858159) 1000000), 1), ((mkRat (764561) 1000000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (881323) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (382477) 500000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (546261) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox13 bittt_node_rpmmpmmpmStage0CutData14 = some bittt_node_rpmmpmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData15 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmmpmmpmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (49261) 500000), (mkRat (131361) 500000)), ((mkRat (15817) 62500), (mkRat (383887) 1000000)), ((mkRat (347789) 1000000), (mkRat (266983) 500000)), ((mkRat (132331) 500000), (mkRat (196427) 500000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (240557) 500000), (mkRat (786213) 1000000)), ((mkRat (858159) 1000000), 1), ((mkRat (777747) 1000000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (881323) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (791749) 1000000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox14 bittt_node_rpmmpmmpmStage0CutData15 = some bittt_node_rpmmpmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData16 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmmpmmpmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (103693) 1000000), (mkRat (196141) 1000000)), ((mkRat (15817) 62500), (mkRat (383887) 1000000)), ((mkRat (347789) 1000000), (mkRat (266983) 500000)), ((mkRat (132331) 500000), (mkRat (196427) 500000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (240557) 500000), (mkRat (786213) 1000000)), ((mkRat (437407) 500000), 1), ((mkRat (156597) 200000), (mkRat (10779) 12500)), ((mkRat (703283) 1000000), (mkRat (877411) 1000000)), ((mkRat (55711) 62500), 1), ((mkRat (791749) 1000000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox15 bittt_node_rpmmpmmpmStage0CutData16 = some bittt_node_rpmmpmmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData17 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmmpmmpmStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (103693) 1000000), (mkRat (196141) 1000000)), ((mkRat (15817) 62500), (mkRat (75421) 200000)), ((mkRat (347789) 1000000), (mkRat (266983) 500000)), ((mkRat (132331) 500000), (mkRat (196427) 500000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (240557) 500000), (mkRat (786213) 1000000)), ((mkRat (437407) 500000), 1), ((mkRat (156597) 200000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (791749) 1000000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut17_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox16 bittt_node_rpmmpmmpmStage0CutData17 = some bittt_node_rpmmpmmpmStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData18 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmmpmmpmStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (89687) 100000)), ((mkRat (103693) 1000000), (mkRat (196141) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (382661) 1000000), (mkRat (520917) 1000000)), ((mkRat (132331) 500000), (mkRat (376849) 1000000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (240557) 500000), (mkRat (386489) 500000)), ((mkRat (437407) 500000), 1), ((mkRat (156597) 200000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (791749) 1000000), (mkRat (429479) 500000)), ((mkRat (96563) 250000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut18_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox17 bittt_node_rpmmpmmpmStage0CutData18 = some bittt_node_rpmmpmmpmStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData19 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmmpmmpmStage0CutBox19 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (382661) 1000000), (mkRat (520917) 1000000)), ((mkRat (132331) 500000), (mkRat (376849) 1000000)), ((mkRat (199629) 1000000), (mkRat (187909) 500000)), ((mkRat (240557) 500000), (mkRat (386489) 500000)), ((mkRat (457109) 500000), 1), ((mkRat (156597) 200000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (12628) 15625), (mkRat (429479) 500000)), ((mkRat (50979) 125000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut19_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox18 bittt_node_rpmmpmmpmStage0CutData19 = some bittt_node_rpmmpmmpmStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData20 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmmpmmpmStage0CutBox20 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (196793) 500000), (mkRat (520917) 1000000)), ((mkRat (148317) 500000), (mkRat (376849) 1000000)), ((mkRat (113511) 500000), (mkRat (352113) 1000000)), ((mkRat (240557) 500000), (mkRat (386489) 500000)), ((mkRat (457109) 500000), 1), ((mkRat (156597) 200000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (12628) 15625), (mkRat (213661) 250000)), ((mkRat (50979) 125000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut20_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox19 bittt_node_rpmmpmmpmStage0CutData20 = some bittt_node_rpmmpmmpmStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData21 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 100).take 5
def bittt_node_rpmmpmmpmStage0CutBox21 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (196793) 500000), (mkRat (197) 400)), ((mkRat (148317) 500000), (mkRat (376849) 1000000)), ((mkRat (113511) 500000), (mkRat (352113) 1000000)), ((mkRat (287397) 500000), (mkRat (375797) 500000)), ((mkRat (457109) 500000), (mkRat (23953) 25000)), ((mkRat (830093) 1000000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (12628) 15625), (mkRat (213661) 250000)), ((mkRat (50979) 125000), (mkRat (58863) 125000))]
theorem bittt_node_rpmmpmmpmStage0Cut21_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox20 bittt_node_rpmmpmmpmStage0CutData21 = some bittt_node_rpmmpmmpmStage0CutBox21 := by
  decide +kernel

def bittt_node_rpmmpmmpmStage0CutData22 : List Cut := (bittt_node_rpmmpmmpmStage0.coordinate.updates.drop 105).take 2
def bittt_node_rpmmpmmpmStage0CutBox22 : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (196793) 500000), (mkRat (197) 400)), ((mkRat (148317) 500000), (mkRat (376849) 1000000)), ((mkRat (113511) 500000), (mkRat (352113) 1000000)), ((mkRat (287397) 500000), (mkRat (375797) 500000)), ((mkRat (457109) 500000), (mkRat (23953) 25000)), ((mkRat (830093) 1000000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (166721) 200000), (mkRat (213661) 250000)), ((mkRat (50979) 125000), (mkRat (427417) 1000000))]
theorem bittt_node_rpmmpmmpmStage0Cut22_checked : fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0CutBox21 bittt_node_rpmmpmmpmStage0CutData22 = some bittt_node_rpmmpmmpmStage0CutBox22 := by
  decide +kernel

theorem bittt_node_rpmmpmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0.coordinate.updates = some bittt_node_rpmmpmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmmpmmpmStage0CutData1 ++ (bittt_node_rpmmpmmpmStage0CutData2 ++ (bittt_node_rpmmpmmpmStage0CutData3 ++ (bittt_node_rpmmpmmpmStage0CutData4 ++ (bittt_node_rpmmpmmpmStage0CutData5 ++ (bittt_node_rpmmpmmpmStage0CutData6 ++ (bittt_node_rpmmpmmpmStage0CutData7 ++ (bittt_node_rpmmpmmpmStage0CutData8 ++ (bittt_node_rpmmpmmpmStage0CutData9 ++ (bittt_node_rpmmpmmpmStage0CutData10 ++ (bittt_node_rpmmpmmpmStage0CutData11 ++ (bittt_node_rpmmpmmpmStage0CutData12 ++ (bittt_node_rpmmpmmpmStage0CutData13 ++ (bittt_node_rpmmpmmpmStage0CutData14 ++ (bittt_node_rpmmpmmpmStage0CutData15 ++ (bittt_node_rpmmpmmpmStage0CutData16 ++ (bittt_node_rpmmpmmpmStage0CutData17 ++ (bittt_node_rpmmpmmpmStage0CutData18 ++ (bittt_node_rpmmpmmpmStage0CutData19 ++ (bittt_node_rpmmpmmpmStage0CutData20 ++ (bittt_node_rpmmpmmpmStage0CutData21 ++ (bittt_node_rpmmpmmpmStage0CutData22)))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmmpmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmmpmmpmStage0CutBox22 = bittt_node_rpmmpmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0Input updates = some bittt_node_rpmmpmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmmpmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmmpmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut20_checked (fastRefineBox_compose bittt_node_rpmmpmmpmStage0Cut21_checked (bittt_node_rpmmpmmpmStage0Cut22_checked)))))))))))))))))))))))

theorem bittt_node_rpmmpmmpmStage0Coordinate_checked :
    bittt_node_rpmmpmmpmStage0.coordinate.check .bittt bittt_node_rpmmpmmpmStage0Input bittt_node_rpmmpmmpmStage0Facts6 bittt_node_rpmmpmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmmpmmpmStage0Factors_checked bittt_node_rpmmpmmpmStage0Cuts_checked

theorem bittt_node_rpmmpmmpmStage0_checked : bittt_node_rpmmpmmpmStage0.check .bittt bittt_node_rpmmpmmpmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmmpmmpmStage0Signs_checked bittt_node_rpmmpmmpmStage0Area_checked (bittt_node_rpmmpmmpmStage0Records_eq ▸ bittt_node_rpmmpmmpmStage0Coordinate_checked)

def bittt_node_rpmmpmmpmEndInput : Box := [((mkRat (347) 500), (mkRat (175749) 200000)), ((mkRat (347) 500), (mkRat (800903) 1000000)), ((mkRat (103693) 1000000), (mkRat (182091) 1000000)), ((mkRat (139283) 500000), (mkRat (75421) 200000)), ((mkRat (196793) 500000), (mkRat (197) 400)), ((mkRat (148317) 500000), (mkRat (376849) 1000000)), ((mkRat (113511) 500000), (mkRat (352113) 1000000)), ((mkRat (287397) 500000), (mkRat (375797) 500000)), ((mkRat (457109) 500000), (mkRat (23953) 25000)), ((mkRat (830093) 1000000), (mkRat (851043) 1000000)), ((mkRat (376689) 500000), (mkRat (877411) 1000000)), ((mkRat (465829) 500000), 1), ((mkRat (166721) 200000), (mkRat (213661) 250000)), ((mkRat (50979) 125000), (mkRat (427417) 1000000))]

def bittt_node_rpmmpmmpmEndFacts0 : List SFact := (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))

def bittt_node_rpmmpmmpmEndSignData1 : List SignStep := (bittt_node_rpmmpmmpmEnd.signs.drop 0).take 8
def bittt_node_rpmmpmmpmEndFacts1 : List SFact := bittt_node_rpmmpmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmEndFacts0
theorem bittt_node_rpmmpmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts0 bittt_node_rpmmpmmpmEndSignData1 = some bittt_node_rpmmpmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmmpmmpmEndSignData2 : List SignStep := (bittt_node_rpmmpmmpmEnd.signs.drop 8).take 8
def bittt_node_rpmmpmmpmEndFacts2 : List SFact := bittt_node_rpmmpmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmEndFacts1
theorem bittt_node_rpmmpmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts1 bittt_node_rpmmpmmpmEndSignData2 = some bittt_node_rpmmpmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmmpmmpmEndSignData3 : List SignStep := (bittt_node_rpmmpmmpmEnd.signs.drop 16).take 8
def bittt_node_rpmmpmmpmEndFacts3 : List SFact := bittt_node_rpmmpmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmEndFacts2
theorem bittt_node_rpmmpmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts2 bittt_node_rpmmpmmpmEndSignData3 = some bittt_node_rpmmpmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmmpmmpmEndSignData4 : List SignStep := (bittt_node_rpmmpmmpmEnd.signs.drop 24).take 6
def bittt_node_rpmmpmmpmEndFacts4 : List SFact := bittt_node_rpmmpmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmmpmmpmEndFacts3
theorem bittt_node_rpmmpmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts3 bittt_node_rpmmpmmpmEndSignData4 = some bittt_node_rpmmpmmpmEndFacts4 := by
  decide +kernel

theorem bittt_node_rpmmpmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts0 bittt_node_rpmmpmmpmEnd.signs = some bittt_node_rpmmpmmpmEndFacts4 := by
  let chunks := bittt_node_rpmmpmmpmEndSignData1 ++ (bittt_node_rpmmpmmpmEndSignData2 ++ (bittt_node_rpmmpmmpmEndSignData3 ++ (bittt_node_rpmmpmmpmEndSignData4)))
  have hSteps : chunks = bittt_node_rpmmpmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmmpmmpmEndInput bittt_node_rpmmpmmpmEndFacts0 steps = some bittt_node_rpmmpmmpmEndFacts4)
    hSteps (replaySigns_compose bittt_node_rpmmpmmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmmpmmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmmpmmpmEndSigns3_checked (bittt_node_rpmmpmmpmEndSigns4_checked))))

theorem bittt_node_rpmmpmmpmEnd_checked : bittt_node_rpmmpmmpmEnd.check .bittt bittt_node_rpmmpmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  apply GeometricLeaf.check_of_parts bittt_node_rpmmpmmpmEndSigns_checked
  decide +kernel

def bittt_node_rpmmpmmpm : Branch :=
  .refine bittt_node_rpmmpmmpmStage0 (.geometry bittt_node_rpmmpmmpmEnd)

theorem bittt_node_rpmmpmmpm_checked : bittt_node_rpmmpmmpm.check .bittt [((mkRat (170789) 500000), 1), ((mkRat (170789) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (2263) 20000), (mkRat (401739) 500000)), ((mkRat (51761) 500000), (mkRat (15877) 20000)), ((mkRat (93) 1000), (mkRat (14639) 20000)), ((mkRat (292933) 1000000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (156691) 500000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) = true := by
  change bittt_node_rpmmpmmpmStage0.check .bittt bittt_node_rpmmpmmpmStage0Input (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))) && (bittt_node_rpmmpmmpmEnd.check .bittt bittt_node_rpmmpmmpmEndInput (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 4, 6) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (4, 5, 6) false :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))) = true
  rw [bittt_node_rpmmpmmpmStage0_checked, bittt_node_rpmmpmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
