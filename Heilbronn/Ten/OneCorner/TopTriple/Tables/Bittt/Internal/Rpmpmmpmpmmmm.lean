module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpmpmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmpmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-34384565163) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (3376584877) 45350000000)),
    .box (0, 4, 9) false ((mkRat (-48727011741) 113375000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 8, 9) false ((mkRat (231972273) 2500000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 6, 7) false ((mkRat (16048945681) 200000000000)),
    .box (3, 5, 8) false ((mkRat (7905102487) 500000000000)),
    .box (4, 5, 7) true ((mkRat (6051676171) 200000000000)),
    .box (5, 8, 9) false ((mkRat (85372203489) 1000000000000)),
    .support ⟨(0, 1, 5), [], 8, ((1, 5, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (321641887) 500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 8) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (813404077) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (953336227) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (47734427) 50000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (813272341) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (37776600279) 50000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (724911636059) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (77784387157) 113375000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (321641887) 500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (20146707043) 31250000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (154950405519) 250000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [68, 48, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (581337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [3, 20, 4, 19, 73], ⟨areaIndex (0, 1, 5), true, ((mkRat (124827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 23, 12, 13, 71], ⟨areaIndex (0, 3, 6), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [10, 19, 11, 18, 72], ⟨areaIndex (0, 3, 5), true, ((mkRat (14971) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 20, 16, 19, 73], ⟨areaIndex (0, 4, 5), true, ((mkRat (124827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [31, 1, 35, 0, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [84, 81, 30, 9, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (13387) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [43, 11, 48, 9, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [42, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (63869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [85, 83, 49, 9, 74], ⟨areaIndex (0, 4, 6), true, ((mkRat (66543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [43, 4, 36, 86, 71], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [48, 4, 89, 26, 79], ⟨areaIndex (1, 8, 9), true, ((mkRat (19719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 26, 48, 16, 79], ⟨areaIndex (4, 8, 9), true, ((mkRat (19457) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [87, 21, 33, 10, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (126127) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 6 8 9), [44, 25, 48, 21, 45, 24, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [50, 25, 91, 18, 51, 24, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (123877) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [27, 22, 30, 8, 29, 11, 61], ⟨areaIndex (2, 3, 6), true, ((mkRat (13199) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [40, 22, 49, 11, 92, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (15711) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [87, 23, 33, 86, 30, 16, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (134549) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [87, 26, 42, 4, 35, 86, 71], ⟨areaIndex (1, 3, 8), true, ((mkRat (145237) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 9), [88, 89, 23, 87, 16, 30, 59], ⟨areaIndex (4, 6, 9), true, ((mkRat (56569) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [9, 37, 83, 30, 82, 33, 74], ⟨areaIndex (0, 1, 6), true, ((mkRat (36689) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [42, 100, 15, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (6629) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 100, 16, 30, 86, 33, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (48773) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 42, 24, 40, 19, 41, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (65433) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [2, 48, 25, 98, 4, 46, 68], ⟨areaIndex (1, 7, 9), true, ((mkRat (81869) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 42, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (162619) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 9), [102, 83, 23, 32, 4, 49, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (82821) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [30, 15, 81, 35, 106, 42, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (24649) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [1, 55, 36, 17, 4, 49, 71], ⟨areaIndex (1, 5, 6), true, ((mkRat (47971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [101, 106, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (195611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [97, 66, 88], ⟨areaIndex (0, 3, 6), false, ((mkRat (180929) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [96, 82, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (42307) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [47, 86, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [48, 68, 86], ⟨areaIndex (0, 8, 9), false, ((mkRat (26451) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [107, 88, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (162341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 103], ⟨areaIndex (0, 7, 8), true, ((mkRat (158433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 94], ⟨areaIndex (0, 8, 9), true, ((mkRat (309877) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [95, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (31799) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 89, 90], ⟨areaIndex (1, 3, 8), true, ((mkRat (174059) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [108, 102, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (35811) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [97, 96, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (353237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 105], ⟨areaIndex (3, 4, 7), true, ((mkRat (348619) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (42707) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 93], ⟨areaIndex (3, 6, 8), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [49, 107, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (71149) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 99, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (149569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [59, 30, 111, 106, 58, 63], ⟨areaIndex (0, 2, 6), false, ((mkRat (50501) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 111, 106, 14, 34, 121], ⟨areaIndex (4, 6, 7), true, ((mkRat (95617) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 111, 106, 16, 36, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [62, 119, 20, 80, 5, 117, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (116719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [62, 102, 23, 106, 5, 117, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (164157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [126, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (105207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [66, 120, 83, 82, 115, 46, 52], ⟨areaIndex (5, 7, 8), true, ((mkRat (172767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [110, 96, 17, 82, 9, 88], ⟨areaIndex (0, 4, 5), true, ((mkRat (129717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 1, false⟩, [68, 48, 116, 86, 59, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (877841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 116, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (44263) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 116, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (27523) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 116, 86, 1, 87, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (104291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 8, 9, true⟩, [71, 125, 20, 133, 116, 91], ⟨areaIndex (5, 8, 9), true, ((mkRat (125639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [71, 128, 23, 88, 64, 135], ⟨areaIndex (0, 2, 6), false, ((mkRat (31197) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [71, 128, 23, 88, 115, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (5283) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [72, 132, 19, 18, 68, 46], ⟨areaIndex (3, 5, 8), false, ((mkRat (707193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [72, 132, 19, 18, 69, 52], ⟨areaIndex (4, 5, 7), false, ((mkRat (177053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [113, 138, 20, 19, 109, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (76311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [113, 138, 20, 19, 114, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (4477) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 1, 3, false⟩, [113, 138, 20, 19, 59, 118, 89], ⟨areaIndex (1, 3, 5), false, ((mkRat (328037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [113, 138, 20, 19, 66, 122, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (651381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 8, true⟩, [145, 96, 108, 30, 35, 122, 124], ⟨areaIndex (4, 6, 8), true, ((mkRat (156521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [146, 49, 96, 97, 75, 141], ⟨areaIndex (3, 6, 8), false, ((mkRat (611801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [75, 91, 48, 43, 66, 70], ⟨areaIndex (0, 4, 9), false, ((mkRat (419703) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [76, 56, 47, 131, 122, 124, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (156647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [76, 56, 47, 131, 123, 54, 140], ⟨areaIndex (6, 8, 9), true, ((mkRat (12667) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 138, 48, 131, 146, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (282363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [148, 151, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (324683) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [142, 53, 127, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (121449) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [77, 54, 147, 49, 105, 56, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (51521) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [152, 55, 128, 49, 1, 143, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (207693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [152, 55, 128, 49, 144, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (152061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [147, 157, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (200791) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [149, 128, 23], ⟨areaIndex (0, 4, 6), false, ((mkRat (411513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 132], ⟨areaIndex (0, 7, 8), true, ((mkRat (358767) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 5), [19, 20, 138], ⟨areaIndex (0, 8, 9), true, ((mkRat (311639) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [130, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (350157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 150], ⟨areaIndex (3, 4, 8), true, ((mkRat (342647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [47, 131, 56], ⟨areaIndex (3, 5, 7), true, ((mkRat (291207) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [47, 45, 155], ⟨areaIndex (3, 6, 7), true, ((mkRat (144521) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 147, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (342521) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 128, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 144, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (69711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [158, 20, 16, 19, 153], ⟨areaIndex (0, 4, 5), true, ((mkRat (31381) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [163, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (16877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 128, 169, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (155657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 23, 128, 17, 159], ⟨areaIndex (5, 6, 9), true, ((mkRat (96701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [43, 4, 137, 86, 149], ⟨areaIndex (1, 3, 9), true, ((mkRat (50811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 161, 48, 16, 136], ⟨areaIndex (4, 8, 9), true, ((mkRat (84951) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [170, 21, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (69011) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [166, 25, 174, 18, 167, 160, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (21971) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [120, 22, 49, 11, 175, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (135537) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [177, 160, 165, 19, 164, 22, 68], ⟨areaIndex (5, 6, 7), true, ((mkRat (10761) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [163, 156, 158, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (43641) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 156, 16, 30, 86, 33, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (103263) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 4 7 8), [52, 4, 160, 137, 158, 104, 69], ⟨areaIndex (1, 8, 9), true, ((mkRat (21959) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [170, 6, 9, 28, 1, 129, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (2027) 20000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [163, 6, 158, 129, 11, 182, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (1203) 8000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 163, 160, 120, 19, 121, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (48171) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 163, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (42207) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [185, 22, 25, 147, 16, 140, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (127703) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [179, 156, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (475257) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [183, 6, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (2691) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [177, 168, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (367959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 169, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (44049) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [147, 171, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (202589) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 178], ⟨areaIndex (0, 6, 7), true, ((mkRat (29361) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 172], ⟨areaIndex (0, 6, 9), true, ((mkRat (282701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 184], ⟨areaIndex (0, 7, 8), true, ((mkRat (94671) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 176], ⟨areaIndex (0, 8, 9), true, ((mkRat (45221) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 173, 181], ⟨areaIndex (1, 3, 8), true, ((mkRat (185147) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [175, 177, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (366559) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 185], ⟨areaIndex (3, 4, 7), true, ((mkRat (88707) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 174], ⟨areaIndex (3, 4, 8), true, ((mkRat (177951) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 186], ⟨areaIndex (3, 6, 8), true, ((mkRat (313703) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 128, 172], ⟨areaIndex (4, 5, 9), true, ((mkRat (169297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 189, 156, 14, 34, 198], ⟨areaIndex (4, 6, 7), true, ((mkRat (25409) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 189, 156, 191, 35, 199], ⟨areaIndex (4, 6, 8), true, ((mkRat (35327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 189, 156, 16, 137, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (153047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 180, 193, 156, 5, 162, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (35163) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [139, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (105647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 195, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (337841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 195, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (498569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 195, 86, 1, 170, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (6809) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 8, true⟩, [68, 48, 195, 86, 187, 196], ⟨areaIndex (1, 8, 9), true, ((mkRat (186879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [68, 48, 195, 86, 191, 199], ⟨areaIndex (4, 8, 9), true, ((mkRat (87291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 201, 20, 169, 194, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (208237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 204, 193, 171, 64, 207], ⟨areaIndex (0, 2, 6), false, ((mkRat (189383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 204, 193, 171, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (201829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [149, 204, 193, 171, 194, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (2267) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [153, 176, 20, 19, 187, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (167457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [153, 176, 20, 19, 191, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (7871) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [153, 176, 20, 19, 66, 199, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (128621) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [76, 56, 47, 206, 200, 54, 215], ⟨areaIndex (6, 8, 9), true, ((mkRat (133461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 176, 48, 206, 218, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (559519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [154, 219, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (129417) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [190, 178, 202, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (606571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [220, 172, 204, 49, 1, 216, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (213261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [220, 172, 204, 49, 217, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (39603) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [203, 224, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (428047) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 212], ⟨areaIndex (0, 7, 8), true, ((mkRat (394237) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [205, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (72363) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [48, 173, 210], ⟨areaIndex (1, 3, 8), true, ((mkRat (381501) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (180291) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [49, 202, 178], ⟨areaIndex (4, 5, 7), true, ((mkRat (201941) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 203, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (72527) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 204, 172], ⟨areaIndex (4, 5, 9), true, ((mkRat (85687) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 217, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (145131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [225, 20, 16, 19, 221], ⟨areaIndex (0, 4, 5), true, ((mkRat (80631) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [229, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (137067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 204, 234, 220], ⟨areaIndex (0, 4, 6), true, ((mkRat (159463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 193, 204, 17, 214], ⟨areaIndex (5, 6, 9), true, ((mkRat (100393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 195, 48, 16, 208], ⟨areaIndex (4, 8, 9), true, ((mkRat (24617) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [235, 192, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (140597) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [231, 25, 238, 18, 232, 226, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (196047) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [203, 25, 238, 192, 204, 226, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (140973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [197, 22, 49, 11, 239, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (27471) 200000))⟩⟩,
    ⟨.relation (.six 0 8 4 5 6 7), [49, 226, 202, 19, 230, 22, 70], ⟨areaIndex (5, 6, 7), true, ((mkRat (114511) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 8), [7, 228, 22, 227, 188, 30, 59], ⟨areaIndex (2, 6, 8), true, ((mkRat (17137) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [229, 223, 225, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (182829) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 223, 16, 30, 86, 33, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (20757) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 229, 226, 197, 19, 198, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (42577) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 229, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (170577) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [1, 237, 209, 17, 4, 49, 149], ⟨areaIndex (1, 5, 6), true, ((mkRat (100083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [245, 223, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (48909) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [242, 233, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (187743) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 234, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (700427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [203, 236, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (214549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 243], ⟨areaIndex (0, 6, 7), true, ((mkRat (300511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 237], ⟨areaIndex (0, 6, 9), true, ((mkRat (286393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 247], ⟨areaIndex (0, 7, 8), true, ((mkRat (79777) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 240], ⟨areaIndex (0, 8, 9), true, ((mkRat (382047) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [244, 29, 245], ⟨areaIndex (1, 2, 8), true, ((mkRat (447199) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [249, 245, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (46989) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [239, 242, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (46369) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 248], ⟨areaIndex (3, 4, 7), true, ((mkRat (356577) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 238], ⟨areaIndex (3, 4, 8), true, ((mkRat (47867) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 204, 237], ⟨areaIndex (4, 5, 9), true, ((mkRat (8661) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 251, 223, 14, 34, 261], ⟨areaIndex (4, 6, 7), true, ((mkRat (205103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 251, 223, 253, 35, 262], ⟨areaIndex (4, 6, 8), true, ((mkRat (186089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 251, 223, 16, 209, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (154879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 246, 255, 223, 5, 227, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (1807) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [213, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (5301) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 257, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (66297) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 257, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (47829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 257, 86, 1, 235, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (110659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 263, 20, 234, 256, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (54811) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 266, 255, 236, 64, 269], ⟨areaIndex (0, 2, 6), false, ((mkRat (93933) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 266, 255, 236, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (199067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [221, 240, 20, 19, 250, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (34007) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [221, 240, 20, 19, 253, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (161413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [221, 240, 20, 19, 66, 262, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (79749) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 238, 48, 43, 30, 33, 245], ⟨areaIndex (1, 6, 9), true, ((mkRat (104671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 240, 48, 268, 277, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (69757) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [222, 241, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (129349) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [252, 243, 264, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (605869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [279, 237, 266, 49, 1, 275, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (26817) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [279, 237, 266, 49, 276, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (40113) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [265, 283, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (439541) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 272], ⟨areaIndex (0, 7, 8), true, ((mkRat (101311) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [267, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (3667) 10000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 265, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (372089) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 266, 237], ⟨areaIndex (4, 5, 9), true, ((mkRat (21767) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 276, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (73371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [284, 20, 16, 19, 280], ⟨areaIndex (0, 4, 5), true, ((mkRat (162999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [262, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (17453) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 266, 290, 279], ⟨areaIndex (0, 4, 6), true, ((mkRat (40223) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 254, 264, 17, 274], ⟨areaIndex (5, 6, 7), true, ((mkRat (59053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 255, 266, 17, 274], ⟨areaIndex (5, 6, 9), true, ((mkRat (25769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 257, 48, 16, 270], ⟨areaIndex (4, 8, 9), true, ((mkRat (209229) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [28, 11, 259, 5, 258, 289, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (41281) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [291, 254, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (142311) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [287, 25, 295, 18, 288, 285, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (102231) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [265, 25, 295, 254, 266, 285, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (14973) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [260, 22, 49, 11, 297, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (138053) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [262, 282, 284, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (189209) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 262, 285, 260, 19, 261, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (55253) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 262, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (86379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [301, 282, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (99349) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [296, 6, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (87781) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [300, 289, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (75559) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 290, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (69869) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [265, 292, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (439981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 293], ⟨areaIndex (0, 6, 7), true, ((mkRat (152053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 294], ⟨areaIndex (0, 6, 9), true, ((mkRat (72269) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 302], ⟨areaIndex (0, 7, 8), true, ((mkRat (101753) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 298], ⟨areaIndex (0, 8, 9), true, ((mkRat (195231) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [297, 300, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (93341) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 303], ⟨areaIndex (3, 4, 7), true, ((mkRat (179379) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 295], ⟨areaIndex (3, 4, 8), true, ((mkRat (395229) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 266, 294], ⟨areaIndex (4, 5, 9), true, ((mkRat (70191) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 306, 282, 14, 34, 314], ⟨areaIndex (4, 6, 7), true, ((mkRat (205907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 306, 282, 308, 35, 315], ⟨areaIndex (4, 6, 8), true, ((mkRat (47527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 306, 282, 16, 271, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (38891) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 278, 310, 282, 5, 286, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (18313) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [273, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (53063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 312, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (131539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 312, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (3759) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 312, 86, 1, 291, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (22419) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 316, 20, 290, 311, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (7009) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 319, 310, 292, 64, 322], ⟨areaIndex (0, 2, 6), false, ((mkRat (749063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 319, 310, 292, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (197383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [280, 298, 20, 19, 304, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (6849) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [280, 298, 20, 19, 308, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (163063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [280, 298, 20, 19, 66, 315, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (636039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 295, 48, 43, 30, 33, 301], ⟨areaIndex (1, 6, 9), true, ((mkRat (211) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 298, 48, 321, 330, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (139353) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [281, 299, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (64639) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [307, 293, 317, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (302793) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [332, 294, 319, 49, 1, 328, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (215103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [332, 294, 319, 49, 329, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (10081) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [318, 336, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (111101) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 325], ⟨areaIndex (0, 7, 8), true, ((mkRat (25643) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [320, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (36913) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 318, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (94027) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 319, 294], ⟨areaIndex (4, 5, 9), true, ((mkRat (8791) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 329, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (147407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [337, 20, 16, 19, 333], ⟨areaIndex (0, 4, 5), true, ((mkRat (163789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [315, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (141029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 319, 343, 332], ⟨areaIndex (0, 4, 6), true, ((mkRat (161499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 309, 317, 17, 327], ⟨areaIndex (5, 6, 7), true, ((mkRat (2403) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 310, 319, 17, 327], ⟨areaIndex (5, 6, 9), true, ((mkRat (104749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 312, 48, 16, 323], ⟨areaIndex (4, 8, 9), true, ((mkRat (107321) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [344, 309, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (3581) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [340, 25, 348, 18, 341, 338, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (52167) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [318, 25, 348, 309, 319, 338, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (76873) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [313, 22, 49, 11, 349, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (34609) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [344, 312, 315, 4, 35, 86, 149], ⟨areaIndex (1, 3, 8), true, ((mkRat (414421) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 8), [7, 353, 22, 339, 305, 30, 59], ⟨areaIndex (2, 6, 8), true, ((mkRat (182607) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [315, 335, 337, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (192551) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 315, 338, 313, 19, 314, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (45051) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 315, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (173957) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [1, 347, 324, 17, 4, 49, 149], ⟨areaIndex (1, 5, 6), true, ((mkRat (50457) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [355, 335, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (250327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [352, 342, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (378843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 343, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (6979) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [318, 345, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (444607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 346], ⟨areaIndex (0, 6, 7), true, ((mkRat (6123) 20000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 347], ⟨areaIndex (0, 6, 9), true, ((mkRat (290749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 356], ⟨areaIndex (0, 7, 8), true, ((mkRat (82251) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 350], ⟨areaIndex (0, 8, 9), true, ((mkRat (98667) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [354, 29, 355], ⟨areaIndex (1, 2, 8), true, ((mkRat (234079) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [358, 355, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (77293) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [349, 352, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (93669) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 357], ⟨areaIndex (3, 4, 7), true, ((mkRat (359957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 348], ⟨areaIndex (3, 4, 8), true, ((mkRat (200321) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 319, 347], ⟨areaIndex (4, 5, 9), true, ((mkRat (353313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 360, 335, 14, 34, 370], ⟨areaIndex (4, 6, 7), true, ((mkRat (51579) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 360, 335, 362, 35, 371], ⟨areaIndex (4, 6, 8), true, ((mkRat (95937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 360, 335, 16, 324, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (156127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 331, 364, 335, 5, 339, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (23057) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [326, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (13271) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 366, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (655059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 366, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (465669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 366, 86, 1, 344, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (112883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 372, 20, 343, 365, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (56739) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 375, 364, 345, 64, 378], ⟨areaIndex (0, 2, 6), false, ((mkRat (373819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 375, 364, 345, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (39253) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [333, 350, 20, 19, 359, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (85941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [333, 350, 20, 19, 362, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (81909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [333, 350, 20, 19, 66, 371, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (127013) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 348, 48, 43, 30, 33, 355], ⟨areaIndex (1, 6, 9), true, ((mkRat (52967) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 350, 48, 377, 386, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (557073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [334, 351, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (646247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [361, 346, 373, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (605457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [388, 347, 375, 49, 1, 384, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (215441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [388, 347, 375, 49, 385, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (161771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [374, 392, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (89329) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 381], ⟨areaIndex (0, 7, 8), true, ((mkRat (103239) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [376, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (46307) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 374, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (188937) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 375, 347], ⟨areaIndex (4, 5, 9), true, ((mkRat (88469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 385, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (2308) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [393, 20, 16, 19, 389], ⟨areaIndex (0, 4, 5), true, ((mkRat (164147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [371, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (8853) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 375, 399, 388], ⟨areaIndex (0, 4, 6), true, ((mkRat (161863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 363, 373, 17, 383], ⟨areaIndex (5, 6, 7), true, ((mkRat (24283) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 364, 375, 17, 383], ⟨areaIndex (5, 6, 9), true, ((mkRat (847) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [43, 4, 380, 86, 149], ⟨areaIndex (1, 3, 9), true, ((mkRat (103659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [348, 4, 380, 366, 149], ⟨areaIndex (1, 8, 9), true, ((mkRat (46107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 366, 48, 16, 379], ⟨areaIndex (4, 8, 9), true, ((mkRat (10871) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [28, 11, 368, 5, 367, 398, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (33927) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [400, 363, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (71859) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [396, 25, 406, 18, 397, 394, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (211061) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [374, 25, 406, 363, 375, 394, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (155947) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [369, 22, 49, 11, 408, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (1733) 12500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [371, 391, 393, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (194073) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 371, 394, 369, 19, 370, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (227427) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 371, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (34897) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [412, 391, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (251257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [407, 6, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (71127) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [411, 398, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (47419) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 399, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (348771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [374, 401, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (446737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 402], ⟨areaIndex (0, 6, 7), true, ((mkRat (61483) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 403], ⟨areaIndex (0, 6, 9), true, ((mkRat (467) 1600))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 413], ⟨areaIndex (0, 7, 8), true, ((mkRat (413427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 409], ⟨areaIndex (0, 8, 9), true, ((mkRat (397061) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 404, 405], ⟨areaIndex (1, 3, 8), true, ((mkRat (213597) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [408, 411, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (187679) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 414], ⟨areaIndex (3, 4, 7), true, ((mkRat (72097) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 406], ⟨areaIndex (3, 4, 8), true, ((mkRat (20171) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 375, 403], ⟨areaIndex (4, 5, 9), true, ((mkRat (177501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 417, 391, 14, 34, 426], ⟨areaIndex (4, 6, 7), true, ((mkRat (5163) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 417, 391, 419, 35, 427], ⟨areaIndex (4, 6, 8), true, ((mkRat (96387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 417, 391, 16, 380, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (31287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 387, 421, 391, 5, 395, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (185251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [382, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (106193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 423, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (653559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 423, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (115819) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 423, 86, 1, 400, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (113261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 428, 20, 399, 422, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (45703) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 431, 421, 401, 64, 434], ⟨areaIndex (0, 2, 6), false, ((mkRat (46677) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 431, 421, 401, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (48887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [389, 409, 20, 19, 415, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (172187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [389, 409, 20, 19, 419, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (513) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [389, 409, 20, 19, 66, 427, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (317293) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 406, 48, 43, 30, 33, 412], ⟨areaIndex (1, 6, 9), true, ((mkRat (26533) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 409, 48, 433, 442, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (556897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [390, 410, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (646181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [418, 402, 429, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (605397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [444, 403, 431, 49, 1, 440, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (215609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [444, 403, 431, 49, 441, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (162009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [430, 448, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (447783) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 437], ⟨areaIndex (0, 7, 8), true, ((mkRat (82903) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [432, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (371251) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 430, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (189387) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 431, 403], ⟨areaIndex (4, 5, 9), true, ((mkRat (35531) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 441, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (2957) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [449, 20, 16, 19, 445], ⟨areaIndex (0, 4, 5), true, ((mkRat (20541) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [427, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (70983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 431, 455, 444], ⟨areaIndex (0, 4, 6), true, ((mkRat (20257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 420, 429, 17, 439], ⟨areaIndex (5, 6, 7), true, ((mkRat (12221) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 421, 431, 17, 439], ⟨areaIndex (5, 6, 9), true, ((mkRat (21321) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 423, 48, 16, 435], ⟨areaIndex (4, 8, 9), true, ((mkRat (13689) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [456, 420, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (28799) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [452, 25, 460, 18, 453, 450, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (42501) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [430, 25, 460, 420, 431, 450, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (39307) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [425, 22, 49, 11, 461, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (111) 800))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 8), [7, 424, 22, 451, 416, 30, 59], ⟨areaIndex (2, 6, 8), true, ((mkRat (186787) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [427, 447, 449, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (48713) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 427, 450, 425, 19, 426, 66], ⟨areaIndex (5, 7, 8), true, ((mkRat (228611) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 427, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (43689) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [1, 459, 436, 17, 4, 49, 149], ⟨areaIndex (1, 5, 6), true, ((mkRat (101249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [466, 447, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (503461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [464, 454, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (949) 2500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 455, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (697361) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [430, 457, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (44783) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 458], ⟨areaIndex (0, 6, 7), true, ((mkRat (30821) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 459], ⟨areaIndex (0, 6, 9), true, ((mkRat (58521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 467], ⟨areaIndex (0, 7, 8), true, ((mkRat (414611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 462], ⟨areaIndex (0, 8, 9), true, ((mkRat (79701) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [465, 29, 466], ⟨areaIndex (1, 2, 8), true, ((mkRat (474639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [469, 466, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (389101) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [461, 464, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (75149) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 468], ⟨areaIndex (3, 4, 7), true, ((mkRat (90189) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 460], ⟨areaIndex (3, 4, 8), true, ((mkRat (12657) 31250))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 431, 459], ⟨areaIndex (4, 5, 9), true, ((mkRat (8901) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 471, 447, 14, 34, 481], ⟨areaIndex (4, 6, 7), true, ((mkRat (206623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 471, 447, 473, 35, 482], ⟨areaIndex (4, 6, 8), true, ((mkRat (96637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 471, 447, 16, 436, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (19573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 443, 475, 447, 5, 451, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (185747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [438, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (106207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 477, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (326327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 477, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (57729) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 477, 86, 1, 456, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (28367) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 483, 20, 455, 476, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (229413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 486, 475, 457, 64, 489], ⟨areaIndex (0, 2, 6), false, ((mkRat (933) 1250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 486, 475, 457, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (390217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [445, 462, 20, 19, 470, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (172341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [445, 462, 20, 19, 473, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (32867) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [445, 462, 20, 19, 66, 482, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (634319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 460, 48, 43, 30, 33, 466], ⟨areaIndex (1, 6, 9), true, ((mkRat (106233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 462, 48, 488, 497, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (139199) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [446, 463, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (646151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [472, 458, 484, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (75671) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [499, 459, 486, 49, 1, 495, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (43139) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [499, 459, 486, 49, 496, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (162131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [485, 503, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (89681) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 492], ⟨areaIndex (0, 7, 8), true, ((mkRat (415413) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [487, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (371747) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 485, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (189637) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 486, 459], ⟨areaIndex (4, 5, 9), true, ((mkRat (356189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 496, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (147921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [504, 20, 16, 19, 500], ⟨areaIndex (0, 4, 5), true, ((mkRat (6577) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [482, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (142149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 486, 510, 499], ⟨areaIndex (0, 4, 6), true, ((mkRat (40539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 474, 484, 17, 494], ⟨areaIndex (5, 6, 7), true, ((mkRat (122699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 475, 486, 17, 494], ⟨areaIndex (5, 6, 9), true, ((mkRat (53527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [43, 4, 491, 86, 149], ⟨areaIndex (1, 3, 9), true, ((mkRat (51899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 8⟩), [460, 4, 491, 477, 149], ⟨areaIndex (1, 8, 9), true, ((mkRat (29369) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 477, 48, 16, 490], ⟨areaIndex (4, 8, 9), true, ((mkRat (219999) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [28, 11, 479, 5, 478, 509, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (170937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [511, 474, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (36041) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [507, 25, 517, 18, 508, 505, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (42673) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [485, 25, 517, 474, 486, 505, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (31597) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [480, 22, 49, 11, 519, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (138813) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [482, 502, 504, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (97647) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 482, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (174913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [523, 502, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (503989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [518, 6, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (356937) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [522, 509, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (189867) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [69, 510, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (43579) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [485, 512, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (44843) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 513], ⟨areaIndex (0, 6, 7), true, ((mkRat (308699) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 514], ⟨areaIndex (0, 6, 9), true, ((mkRat (146527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 520], ⟨areaIndex (0, 8, 9), true, ((mkRat (79873) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [48, 515, 516], ⟨areaIndex (1, 3, 8), true, ((mkRat (1727) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [519, 522, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (375977) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 524], ⟨areaIndex (3, 4, 7), true, ((mkRat (360913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 517], ⟨areaIndex (3, 4, 8), true, ((mkRat (405999) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 486, 514], ⟨areaIndex (4, 5, 9), true, ((mkRat (178319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 527, 502, 14, 34, 535], ⟨areaIndex (4, 6, 7), true, ((mkRat (5167) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 527, 502, 529, 35, 536], ⟨areaIndex (4, 6, 8), true, ((mkRat (193567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 527, 502, 16, 491, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (31333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 2, 3, false⟩, [134, 498, 531, 502, 5, 506, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (37211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [493, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (21243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [68, 48, 532, 86, 63, 65], ⟨areaIndex (0, 2, 9), false, ((mkRat (130423) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 532, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (115243) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [68, 48, 532, 86, 1, 511, 35], ⟨areaIndex (1, 4, 9), true, ((mkRat (113589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 537, 20, 510, 505, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (229983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [149, 540, 531, 512, 64, 543], ⟨areaIndex (0, 2, 6), false, ((mkRat (373079) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 540, 531, 512, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (389687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [500, 520, 20, 19, 525, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (6897) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [500, 520, 20, 19, 529, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (164429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [500, 520, 20, 19, 66, 536, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (317081) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [75, 517, 48, 43, 30, 33, 523], ⟨areaIndex (1, 6, 9), true, ((mkRat (106291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 520, 48, 542, 551, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (8699) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [501, 521, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (80767) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [528, 513, 538, 49, 75, 141, 46], ⟨areaIndex (3, 6, 8), false, ((mkRat (605351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [553, 514, 540, 49, 1, 549, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (3371) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [553, 514, 540, 49, 550, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (162199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [523, 556, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (252019) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [539, 557, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (224383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 546], ⟨areaIndex (0, 7, 8), true, ((mkRat (415983) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [541, 29, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (74411) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 539, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (379567) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 540, 514], ⟨areaIndex (4, 5, 9), true, ((mkRat (356719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [558, 20, 4, 19, 554], ⟨areaIndex (0, 1, 5), true, ((mkRat (43109) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 550, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (73979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [559, 20, 16, 19, 554], ⟨areaIndex (0, 4, 5), true, ((mkRat (164481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [536, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (142261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 540, 566, 553], ⟨areaIndex (0, 4, 6), true, ((mkRat (81107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 530, 538, 17, 548], ⟨areaIndex (5, 6, 7), true, ((mkRat (30749) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 531, 540, 17, 548], ⟨areaIndex (5, 6, 9), true, ((mkRat (53663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 532, 48, 16, 544], ⟨areaIndex (4, 8, 9), true, ((mkRat (220583) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [567, 530, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (36067) 250000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [562, 25, 571, 18, 563, 560, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (106947) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [539, 25, 571, 530, 540, 560, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (39611) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [534, 22, 49, 11, 572, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (34713) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 6 8), [7, 533, 22, 561, 526, 30, 59], ⟨areaIndex (2, 6, 8), true, ((mkRat (94127) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [536, 556, 559, 30, 11, 33, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (4889) 25000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 536, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (5469) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 9), [1, 570, 545, 17, 4, 49, 149], ⟨areaIndex (1, 5, 6), true, ((mkRat (20273) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [577, 556, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (31519) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [575, 565, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (37981) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [539, 568, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (448781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 569], ⟨areaIndex (0, 6, 7), true, ((mkRat (77249) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 570], ⟨areaIndex (0, 6, 9), true, ((mkRat (146663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 573], ⟨areaIndex (0, 8, 9), true, ((mkRat (199947) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 8)), [576, 29, 577], ⟨areaIndex (1, 2, 8), true, ((mkRat (238407) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [579, 577, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (15597) 40000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [579, 552, 570], ⟨areaIndex (1, 5, 9), true, ((mkRat (157491) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [572, 575, 49], ⟨areaIndex (3, 4, 5), true, ((mkRat (9403) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 578], ⟨areaIndex (3, 4, 7), true, ((mkRat (22563) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 571], ⟨areaIndex (3, 4, 8), true, ((mkRat (406583) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 540, 570], ⟨areaIndex (4, 5, 9), true, ((mkRat (356991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [59, 30, 581, 556, 14, 34, 590], ⟨areaIndex (4, 6, 7), true, ((mkRat (103357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 581, 556, 582, 35, 591], ⟨areaIndex (4, 6, 8), true, ((mkRat (193741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [59, 30, 581, 556, 16, 545, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (19589) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [134, 588, 20, 564, 5, 561, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (122563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [547, 39, 17, 6, 86, 38, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (106219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [68, 48, 585, 86, 68], ⟨areaIndex (0, 3, 9), false, ((mkRat (460443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [149, 592, 20, 566, 560, 52, 57], ⟨areaIndex (5, 7, 8), true, ((mkRat (230361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [149, 595, 584, 568, 149], ⟨areaIndex (0, 4, 6), false, ((mkRat (48671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [554, 573, 20, 19, 580, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (86237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [554, 573, 20, 19, 582, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (164483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [554, 573, 20, 19, 66, 591, 43], ⟨areaIndex (3, 4, 5), false, ((mkRat (63407) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [141, 573, 48, 597, 603, 77], ⟨areaIndex (4, 5, 9), false, ((mkRat (556701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [555, 574, 48, 45, 68, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (646127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [604, 570, 595, 49, 1, 601, 4], ⟨areaIndex (0, 1, 6), true, ((mkRat (53943) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [604, 570, 595, 49, 602, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (81119) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [577, 606, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (126083) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [594, 607, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (448979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 599], ⟨areaIndex (0, 7, 8), true, ((mkRat (416361) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [49, 594, 54], ⟨areaIndex (4, 5, 8), true, ((mkRat (379741) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [49, 595, 570], ⟨areaIndex (4, 5, 9), true, ((mkRat (178519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 8, 9⟩), [608, 20, 4, 19, 605], ⟨areaIndex (0, 1, 5), true, ((mkRat (172481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 112, 602, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (7399) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [609, 20, 16, 19, 605], ⟨areaIndex (0, 4, 5), true, ((mkRat (82257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [591, 1, 35, 9, 70], ⟨areaIndex (1, 3, 4), true, ((mkRat (17791) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [49, 16, 595, 615, 604], ⟨areaIndex (0, 4, 6), true, ((mkRat (162247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [49, 583, 593, 17, 600], ⟨areaIndex (5, 6, 7), true, ((mkRat (15397) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [49, 584, 595, 17, 600], ⟨areaIndex (5, 6, 9), true, ((mkRat (10749) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [43, 585, 48, 16, 598], ⟨areaIndex (4, 8, 9), true, ((mkRat (13809) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [28, 11, 587, 5, 586, 614, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (171363) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [616, 583, 33, 112, 30, 14, 60], ⟨areaIndex (3, 4, 6), true, ((mkRat (144331) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [611, 25, 620, 18, 612, 610, 69], ⟨areaIndex (5, 8, 9), true, ((mkRat (214227) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [594, 25, 620, 583, 595, 610, 69], ⟨areaIndex (6, 8, 9), true, ((mkRat (158729) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [589, 22, 49, 11, 622, 19, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (1111) 8000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [590, 606, 14, 30, 112, 33, 66], ⟨areaIndex (1, 6, 7), true, ((mkRat (179803) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [616, 6, 9, 28, 1, 596, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (51287) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 48, 25, 591, 16, 46, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (35013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [28, 6, 613], ⟨areaIndex (0, 1, 2), true, ((mkRat (358481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [626, 606, 583], ⟨areaIndex (0, 1, 7), true, ((mkRat (704571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [627, 6, 615], ⟨areaIndex (0, 2, 4), true, ((mkRat (45011) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [621, 6, 19], ⟨areaIndex (0, 2, 8), true, ((mkRat (357363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [625, 614, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (75971) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [594, 617, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (112247) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 618], ⟨areaIndex (0, 6, 7), true, ((mkRat (38647) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 47, 628], ⟨areaIndex (3, 4, 7), true, ((mkRat (72213) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [43, 48, 620], ⟨areaIndex (3, 4, 8), true, ((mkRat (12717) 31250))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [48, 597, 623], ⟨areaIndex (3, 5, 8), true, ((mkRat (206723) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [48, 45, 624], ⟨areaIndex (3, 6, 8), true, ((mkRat (344729) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [49, 595, 619], ⟨areaIndex (4, 5, 9), true, ((mkRat (178601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [59, 30, 633, 606, 634, 35, 637], ⟨areaIndex (4, 6, 8), true, ((mkRat (193847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 4, false⟩, [149, 640, 20, 615, 149], ⟨areaIndex (0, 4, 5), false, ((mkRat (97301) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 632 (0, 2, 8) true, [((mkRat (-357363) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 631 (0, 2, 4) true, [((mkRat (-45011) 125000), []), (1, [1])]⟩,
    ⟨.endpoint 629 (0, 1, 2) false, [((mkRat (-358481) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 630 (0, 1, 7) false, [((mkRat (-704571) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 634 (0, 4, 8) false, [((mkRat (-112247) 250000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 636 (3, 4, 7) false, [((mkRat (-272213) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 637 (3, 4, 8) false, [((mkRat (-43967) 31250), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 611 (4, 5, 8) true, [((mkRat (-379741) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 641 (4, 6, 8) true, [((mkRat (-193847) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 620 (4, 8, 9) false, [((mkRat (-13809) 62500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 4 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 49 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 18 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 19 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 633 (0, 3, 6) true, [((mkRat (-75971) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 642 (0, 4, 5) false, [((mkRat (97301) 250000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 638 (3, 5, 8) false, [((mkRat (-206723) 500000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 639 (3, 6, 8) false, [((mkRat (-344729) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 635 (0, 6, 7) false, [((mkRat (-38647) 125000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 7 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩],
    [⟨0, 1, true, ((mkRat (357363) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (45011) 125000))⟩,
    ⟨2, 0, true, ((mkRat (358481) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 0, true, ((mkRat (704571) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (517869) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (491087) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (54167) 100000))⟩,
    ⟨8, 5, false, ((mkRat (1297) 2500))⟩,
    ⟨8, 10, true, ((mkRat (557831) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (754361) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (28801) 40000))⟩,
    ⟨11, 0, true, ((mkRat (78671) 100000))⟩,
    ⟨12, 6, true, ((mkRat (29307) 125000))⟩,
    ⟨13, 5, true, ((mkRat (183777) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (48879) 250000))⟩,
    ⟨15, 7, true, ((mkRat (401659) 1000000))⟩,
    ⟨16, 4, false, ((mkRat (597981) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (532367) 1000000))⟩,
    ⟨18, 6, false, ((mkRat (579821) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (212157) 500000))⟩,
    ⟨20, 11, true, ((mkRat (372939) 500000))⟩,
    ⟨21, 8, true, ((mkRat (739671) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (558241) 1000000))⟩,
    ⟨22, 1, true, ((mkRat (369849) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (237791) 1000000))⟩,
    ⟨13, 5, true, ((mkRat (37803) 200000))⟩,
    ⟨14, 4, true, ((mkRat (39703) 200000))⟩,
    ⟨17, 4, false, ((mkRat (265843) 500000))⟩,
    ⟨18, 6, false, ((mkRat (576877) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (13311) 31250))⟩,
    ⟨20, 11, true, ((mkRat (186479) 250000))⟩,
    ⟨8, 10, true, ((mkRat (280623) 500000))⟩,
    ⟨12, 6, true, ((mkRat (119817) 500000))⟩,
    ⟨13, 5, true, ((mkRat (23811) 125000))⟩,
    ⟨14, 4, true, ((mkRat (19991) 100000))⟩,
    ⟨17, 4, false, ((mkRat (106299) 200000))⟩,
    ⟨18, 6, false, ((mkRat (72083) 125000))⟩,
    ⟨19, 7, true, ((mkRat (426857) 1000000))⟩],
    [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19991) 100000), (mkRat (106299) 200000)), ((mkRat (23811) 125000), (mkRat (1297) 2500)), ((mkRat (119817) 500000), (mkRat (72083) 125000)), ((mkRat (426857) 1000000), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (280623) 500000), (mkRat (441077) 500000)), ((mkRat (186479) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]⟩⟩

def bittt_node_rpmpmmpmpmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-22084905707) 113375000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 5) false ((mkRat (20103887) 2267500000)),
    .box (0, 4, 6) false ((mkRat (14497677389) 226750000000)),
    .box (0, 4, 9) false ((mkRat (-3930853631) 9070000000)),
    .box (1, 2, 9) true ((mkRat (-1461) 40000)),
    .box (1, 5, 7) true ((mkRat (-1641724449) 40000000000)),
    .box (1, 5, 8) true ((mkRat (-12868160883) 100000000000)),
    .box (1, 5, 9) true ((mkRat (11566897563) 200000000000)),
    .box (1, 6, 8) true ((mkRat (4328594791) 500000000000)),
    .box (1, 8, 9) false ((mkRat (33503184043) 500000000000)),
    .box (2, 4, 9) false ((mkRat (20313659119) 226750000000)),
    .box (2, 5, 7) false ((mkRat (4509436389) 62500000000)),
    .box (2, 5, 9) false ((mkRat (4909070319) 100000000000)),
    .box (2, 6, 7) false ((mkRat (12291405473) 500000000000)),
    .box (2, 6, 9) false ((mkRat (7618391) 100000000)),
    .box (3, 4, 5) true ((mkRat (-7746687) 200000000)),
    .box (3, 5, 8) false ((mkRat (-4982485147433) 45350000000000)),
    .box (3, 6, 8) false ((mkRat (6885968209) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-17604455853) 200000000000)),
    .box (4, 5, 9) true ((mkRat (-429258879) 200000000000)),
    .box (4, 6, 7) true ((mkRat (87295279463) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (79239694111) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (4282413) 100000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 7), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [9], 6, ((5, 6, 7), false)⟩ false ((mkRat (1578497561) 2500000000)),
    .plucker ⟨0, 1, 5, 6, 9⟩ ((0, 6, 9), false),
    .plucker ⟨7, 0, 1, 6, 9⟩ ((6, 7, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (78671) 100000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (1572711961) 10000000000))),
    (.floor (0, 1, 6) false, ((mkRat (9426123207) 50000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (22076892033) 50000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [5], ((mkRat (279) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 2, 6) true .box, ((mkRat (754361) 1000000))),
    (.cap (0, 2, 8) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (473902061) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (954328909) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (203195953) 250000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (362189692799) 500000000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (353135083637) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (15646884109) 22675000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (41262452567) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (1578497561) 2500000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (39926852053) 62500000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [63, 45, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (115161) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [9, 23, 12, 13, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [10, 19, 11, 18, 67], ⟨areaIndex (0, 3, 5), true, ((mkRat (124919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 20, 16, 19, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (64061) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [30, 1, 33, 0, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (112351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [40, 0, 78, 11, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (150029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 11, 45, 9, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [40, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (25563) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [47, 4, 32, 24, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (94819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [41, 6, 34, 80, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 26, 45, 16, 74], ⟨areaIndex (4, 8, 9), true, ((mkRat (4911) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [81, 21, 31, 10, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (126149) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [38, 22, 46, 11, 85, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (62883) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [81, 23, 31, 80, 28, 16, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (67287) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 6), [77, 28, 46, 0, 17, 81, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (3513) 25000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 7 8), [18, 79, 24, 27, 19, 29, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (131693) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [39, 3, 14, 28, 10, 31, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (28867) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [41, 3, 16, 28, 80, 31, 62], ⟨areaIndex (1, 6, 9), true, ((mkRat (12683) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 40, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (10223) 62500))⟩⟩,
    ⟨.relation (.six 4 7 0 1 8 9), [5, 92, 26, 32, 6, 47, 64], ⟨areaIndex (1, 8, 9), true, ((mkRat (170497) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 6), [28, 15, 75, 33, 3, 40, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (104979) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 46, 81, 17, 1, 86, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (97591) 1000000))⟩⟩,
    ⟨.relation (.six 5 9 0 1 7 8), [82, 20, 24, 35, 5, 51, 55], ⟨areaIndex (5, 8, 9), true, ((mkRat (63861) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [82, 23, 24, 91, 5, 52, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (3833) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [86, 76, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (68737) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [44, 80, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (192531) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [45, 63, 80], ⟨areaIndex (0, 8, 9), false, ((mkRat (655743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [94, 88, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (338499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (317693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 96], ⟨areaIndex (0, 8, 9), true, ((mkRat (156861) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [95, 90, 48], ⟨areaIndex (1, 5, 7), true, ((mkRat (167463) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [87, 86, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (17667) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 92], ⟨areaIndex (3, 4, 7), true, ((mkRat (5462) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (21447) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [45, 42, 97], ⟨areaIndex (3, 6, 8), true, ((mkRat (11273) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [46, 94, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (290979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 98, 3, 14, 32, 106], ⟨areaIndex (4, 6, 7), true, ((mkRat (197261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 98, 3, 101, 33, 107], ⟨areaIndex (4, 6, 8), true, ((mkRat (16299) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 98, 3, 16, 34, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (148893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 5, 0, 3, false⟩, [55, 104, 18, 2, 0, 99], ⟨areaIndex (0, 3, 5), true, ((mkRat (133723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [60, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (4243) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 105, 77, 113, 102, 43, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (34617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 103, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (541083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 103, 80, 1, 81, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (104523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 112, 23, 88, 102, 47, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (6611) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 4, true⟩, [67, 115, 19, 18, 62, 106, 107], ⟨areaIndex (3, 4, 5), false, ((mkRat (129573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 3, 8, true⟩, [67, 115, 19, 18, 63, 43], ⟨areaIndex (3, 5, 8), false, ((mkRat (43281) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 5, 4, 7, false⟩, [67, 115, 19, 18, 64, 47], ⟨areaIndex (4, 5, 7), false, ((mkRat (139469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [100, 96, 20, 19, 5, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (80523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [100, 96, 20, 19, 101, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (2288) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [70, 45, 93, 83, 54, 56], ⟨areaIndex (0, 1, 9), false, ((mkRat (873403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [119, 46, 86, 87, 71, 120], ⟨areaIndex (3, 6, 8), false, ((mkRat (76023) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [71, 84, 45, 41, 62, 65], ⟨areaIndex (0, 4, 9), false, ((mkRat (419671) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [72, 51, 44, 114, 107, 109, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (79503) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 51, 44, 114, 108, 49, 118], ⟨areaIndex (6, 8, 9), true, ((mkRat (127401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 96, 45, 114, 119, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (22379) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [125, 128, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (321859) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 48, 110, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (601323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 7, 9, true⟩, [73, 49, 111, 46, 92, 51, 53], ⟨areaIndex (6, 7, 9), true, ((mkRat (103273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [129, 50, 112, 46, 1, 122, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (211011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [129, 50, 112, 46, 123, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (154331) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [111, 134, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (410321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [126, 112, 23], ⟨areaIndex (0, 4, 6), false, ((mkRat (411449) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 115], ⟨areaIndex (0, 7, 8), true, ((mkRat (71817) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 45, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (172503) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [44, 114, 51], ⟨areaIndex (3, 5, 7), true, ((mkRat (11683) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [44, 42, 132], ⟨areaIndex (3, 6, 7), true, ((mkRat (289273) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 111, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (34899) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 112, 50], ⟨areaIndex (4, 5, 9), true, ((mkRat (334893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 123, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (140753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [135, 20, 16, 19, 130], ⟨areaIndex (0, 4, 5), true, ((mkRat (19943) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [138, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (135367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 112, 144, 129], ⟨areaIndex (0, 4, 6), true, ((mkRat (157821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 23, 112, 17, 136], ⟨areaIndex (5, 6, 9), true, ((mkRat (24179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 103, 45, 16, 116], ⟨areaIndex (4, 8, 9), true, ((mkRat (43301) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [145, 21, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (3453) 25000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [141, 25, 148, 18, 142, 137, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (88449) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [105, 22, 46, 11, 149, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (67821) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 5 6 7), [151, 137, 140, 19, 139, 22, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (6777) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 6), [145, 23, 31, 80, 28, 16, 124], ⟨areaIndex (3, 4, 6), true, ((mkRat (69167) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [138, 133, 135, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (177033) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 138, 137, 105, 19, 106, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (24143) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 138, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (34009) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [156, 22, 25, 111, 16, 118, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (64303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [154, 133, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (120261) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [151, 143, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (73879) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [111, 146, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (413811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 152], ⟨areaIndex (0, 6, 7), true, ((mkRat (9201) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 147], ⟨areaIndex (0, 6, 9), true, ((mkRat (70679) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 155], ⟨areaIndex (0, 7, 8), true, ((mkRat (47393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 150], ⟨areaIndex (0, 8, 9), true, ((mkRat (181449) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [153, 151, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (5734) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 156], ⟨areaIndex (3, 4, 7), true, ((mkRat (71209) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 148], ⟨areaIndex (3, 4, 8), true, ((mkRat (89801) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [45, 42, 157], ⟨areaIndex (3, 6, 8), true, ((mkRat (157303) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 112, 147], ⟨areaIndex (4, 5, 9), true, ((mkRat (338609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 159, 133, 14, 32, 166], ⟨areaIndex (4, 6, 7), true, ((mkRat (102199) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 159, 133, 160, 33, 167], ⟨areaIndex (4, 6, 8), true, ((mkRat (179007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 159, 133, 16, 117, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (153149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 164, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (491907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 164, 80, 1, 145, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (109221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [63, 45, 164, 80, 160, 167], ⟨areaIndex (4, 8, 9), true, ((mkRat (22267) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 169, 20, 144, 163, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (52109) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 172, 162, 146, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (403477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [126, 172, 162, 146, 163, 47, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (14521) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [130, 150, 20, 19, 158, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (84881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [130, 150, 20, 19, 160, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (160049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [130, 150, 20, 19, 62, 167, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (639573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 6, 8, true⟩, [72, 51, 44, 114, 168, 49, 178], ⟨areaIndex (6, 8, 9), true, ((mkRat (33603) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 150, 45, 114, 181, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (553567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [131, 182, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (640249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 152, 170, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (120217) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [183, 147, 172, 46, 1, 179, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (43041) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [183, 147, 172, 46, 180, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (160871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [171, 187, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (216439) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 176], ⟨areaIndex (0, 7, 8), true, ((mkRat (98609) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 45, 175], ⟨areaIndex (3, 4, 8), true, ((mkRat (45517) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 171, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (365007) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 172, 147], ⟨areaIndex (4, 5, 9), true, ((mkRat (68573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 180, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (146247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [188, 20, 16, 19, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (32737) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [190, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (34389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 172, 194, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (161877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 161, 170, 17, 177], ⟨areaIndex (5, 6, 7), true, ((mkRat (57489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 162, 172, 17, 177], ⟨areaIndex (5, 6, 9), true, ((mkRat (20093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 164, 45, 16, 173], ⟨areaIndex (4, 8, 9), true, ((mkRat (199817) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [195, 161, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (140853) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [191, 25, 199, 18, 192, 189, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (12297) 62500))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [171, 25, 199, 161, 172, 189, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (14239) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [165, 22, 46, 11, 200, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (27503) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [190, 186, 188, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (184761) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 190, 189, 165, 19, 166, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (53393) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 190, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (85961) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [204, 186, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (246483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [203, 193, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (188381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [171, 196, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (108471) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 197], ⟨areaIndex (0, 6, 7), true, ((mkRat (150489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 198], ⟨areaIndex (0, 6, 9), true, ((mkRat (57293) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 205], ⟨areaIndex (0, 7, 8), true, ((mkRat (99893) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 201], ⟨areaIndex (0, 8, 9), true, ((mkRat (11961) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [200, 203, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (46421) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (178961) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (385817) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 172, 198], ⟨areaIndex (4, 5, 9), true, ((mkRat (173307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 208, 186, 14, 32, 215], ⟨areaIndex (4, 6, 7), true, ((mkRat (41181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 208, 186, 209, 33, 216], ⟨areaIndex (4, 6, 8), true, ((mkRat (187717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 208, 186, 16, 174, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (38751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 213, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (660559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 213, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (472053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 213, 80, 1, 195, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (110993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 217, 20, 194, 212, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (219601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 220, 211, 196, 59, 221], ⟨areaIndex (0, 2, 6), false, ((mkRat (374931) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 220, 211, 196, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (397873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [184, 201, 20, 19, 207, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (172413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [184, 201, 20, 19, 209, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (163831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [184, 201, 20, 19, 62, 216, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (633801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 201, 45, 114, 229, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (551609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [185, 202, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (640127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [121, 197, 218, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (300517) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [230, 198, 220, 46, 1, 227, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (108321) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [230, 198, 220, 46, 228, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (163043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [219, 234, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (5547) 12500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 224], ⟨areaIndex (0, 7, 8), true, ((mkRat (405601) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 219, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (373717) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 220, 198], ⟨areaIndex (4, 5, 9), true, ((mkRat (348469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 228, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (147773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [235, 20, 16, 19, 231], ⟨areaIndex (0, 4, 5), true, ((mkRat (165297) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [216, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (140037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 220, 240, 230], ⟨areaIndex (0, 4, 6), true, ((mkRat (32691) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 210, 218, 17, 226], ⟨areaIndex (5, 6, 7), true, ((mkRat (1481) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 211, 220, 17, 226], ⟨areaIndex (5, 6, 9), true, ((mkRat (10319) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 213, 45, 16, 222], ⟨areaIndex (4, 8, 9), true, ((mkRat (53033) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [241, 210, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (57) 400))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [237, 25, 245, 18, 238, 236, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (102597) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [219, 25, 245, 210, 220, 236, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (75537) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [214, 22, 46, 11, 246, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69103) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [216, 233, 235, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (23881) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 216, 236, 214, 19, 215, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (13857) 62500))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 216, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (174049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [250, 233, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (50069) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [249, 239, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (378979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 240, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (21751) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [219, 242, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (111043) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 243], ⟨areaIndex (0, 6, 7), true, ((mkRat (1903) 6250))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 244], ⟨areaIndex (0, 6, 9), true, ((mkRat (28919) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 251], ⟨areaIndex (0, 7, 8), true, ((mkRat (12741) 31250))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 247], ⟨areaIndex (0, 8, 9), true, ((mkRat (195597) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [246, 249, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (186853) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 252], ⟨areaIndex (3, 4, 7), true, ((mkRat (360049) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (99533) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 220, 244], ⟨areaIndex (4, 5, 9), true, ((mkRat (175597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 254, 233, 14, 32, 262], ⟨areaIndex (4, 6, 7), true, ((mkRat (206747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 254, 233, 256, 33, 263], ⟨areaIndex (4, 6, 8), true, ((mkRat (191763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 254, 233, 16, 223, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (155711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [225, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (53077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 260, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (163809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 260, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (463611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 260, 80, 1, 241, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (112413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 264, 20, 240, 259, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (5617) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 267, 258, 242, 59, 269], ⟨areaIndex (0, 2, 6), false, ((mkRat (149469) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 267, 258, 242, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (394441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [231, 247, 20, 19, 253, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (2712) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [231, 247, 20, 19, 256, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (165357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [231, 247, 20, 19, 62, 263, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (78993) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 247, 45, 268, 277, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (550997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [232, 248, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (640101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [255, 243, 265, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (60079) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [278, 244, 267, 46, 1, 275, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (27151) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [278, 244, 267, 46, 276, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (81933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [266, 282, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (448629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 272], ⟨areaIndex (0, 7, 8), true, ((mkRat (10267) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 266, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (377763) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 267, 244], ⟨areaIndex (4, 5, 9), true, ((mkRat (351901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 276, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (148389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [283, 20, 16, 19, 279], ⟨areaIndex (0, 4, 5), true, ((mkRat (41503) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [263, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (70723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 267, 288, 278], ⟨areaIndex (0, 4, 6), true, ((mkRat (164051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 257, 265, 17, 274], ⟨areaIndex (5, 6, 7), true, ((mkRat (24107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 258, 267, 17, 274], ⟨areaIndex (5, 6, 9), true, ((mkRat (104897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 260, 45, 16, 270], ⟨areaIndex (4, 8, 9), true, ((mkRat (217689) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [289, 257, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (7171) 50000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [285, 25, 293, 18, 286, 284, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (104731) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [266, 25, 293, 257, 267, 284, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (155149) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [261, 22, 46, 11, 294, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69289) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [263, 281, 283, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (194423) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 263, 284, 261, 19, 262, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (112969) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 263, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (87629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [298, 281, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (504631) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [297, 287, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (379967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 288, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (695317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [266, 290, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (224407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 291], ⟨areaIndex (0, 6, 7), true, ((mkRat (61307) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 292], ⟨areaIndex (0, 6, 9), true, ((mkRat (290897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 299], ⟨areaIndex (0, 7, 8), true, ((mkRat (205969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 295], ⟨areaIndex (0, 8, 9), true, ((mkRat (197731) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [294, 297, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (187499) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 300], ⟨areaIndex (3, 4, 7), true, ((mkRat (180629) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 293], ⟨areaIndex (3, 4, 8), true, ((mkRat (403689) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 267, 292], ⟨areaIndex (4, 5, 9), true, ((mkRat (44201) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 302, 281, 14, 32, 310], ⟨areaIndex (4, 6, 7), true, ((mkRat (5179) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 302, 281, 304, 33, 311], ⟨areaIndex (4, 6, 8), true, ((mkRat (96787) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 302, 281, 16, 271, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (156269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [273, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (53099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 308, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (130509) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 308, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (459343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 308, 80, 1, 289, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (113213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 312, 20, 288, 307, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (113683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 315, 306, 290, 59, 317], ⟨areaIndex (0, 2, 6), false, ((mkRat (745909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 315, 306, 290, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (24511) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [279, 295, 20, 19, 301, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (43537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [279, 295, 20, 19, 304, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (83019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [279, 295, 20, 19, 62, 311, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (315561) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 295, 45, 316, 325, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (275353) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [280, 296, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (79997) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [303, 291, 313, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (300329) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [326, 292, 315, 46, 1, 323, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (2719) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [326, 292, 315, 46, 324, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (164313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [314, 330, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (450887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 320], ⟨areaIndex (0, 7, 8), true, ((mkRat (206683) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 314, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (189787) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 315, 292], ⟨areaIndex (4, 5, 9), true, ((mkRat (177083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 324, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (148663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [331, 20, 16, 19, 327], ⟨areaIndex (0, 4, 5), true, ((mkRat (41593) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [311, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (71041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 315, 336, 326], ⟨areaIndex (0, 4, 6), true, ((mkRat (20551) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 305, 313, 17, 322], ⟨areaIndex (5, 6, 7), true, ((mkRat (15227) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 306, 315, 17, 322], ⟨areaIndex (5, 6, 9), true, ((mkRat (2651) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 308, 45, 16, 318], ⟨areaIndex (4, 8, 9), true, ((mkRat (8823) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [337, 305, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (28781) 200000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [333, 25, 341, 18, 334, 332, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (211891) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [314, 25, 341, 305, 315, 332, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (157401) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [309, 22, 46, 11, 342, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69391) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [311, 329, 331, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (195979) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 311, 332, 309, 19, 310, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (57031) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 311, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (175803) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [346, 329, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (506499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [345, 335, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (76089) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 336, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (694957) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [314, 338, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (225491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 339], ⟨areaIndex (0, 6, 7), true, ((mkRat (38477) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 340], ⟨areaIndex (0, 6, 9), true, ((mkRat (7301) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 347], ⟨areaIndex (0, 7, 8), true, ((mkRat (103531) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 343], ⟨areaIndex (0, 8, 9), true, ((mkRat (397891) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [342, 345, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (375687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 348], ⟨areaIndex (3, 4, 7), true, ((mkRat (361803) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 341], ⟨areaIndex (3, 4, 8), true, ((mkRat (16263) 40000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 315, 340], ⟨areaIndex (4, 5, 9), true, ((mkRat (355309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 350, 329, 14, 32, 358], ⟨areaIndex (4, 6, 7), true, ((mkRat (207363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 350, 329, 352, 33, 359], ⟨areaIndex (4, 6, 8), true, ((mkRat (194501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 350, 329, 16, 319, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (78291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [321, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (106223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 356, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (325507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 356, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (228457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 356, 80, 1, 337, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (28401) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 360, 20, 336, 355, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (228937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 363, 354, 338, 59, 365], ⟨areaIndex (0, 2, 6), false, ((mkRat (745089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 363, 354, 338, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (1221) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [327, 343, 20, 19, 349, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (87227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [327, 343, 20, 19, 352, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (83193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [327, 343, 20, 19, 62, 359, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (78829) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 343, 45, 364, 373, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (550529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [328, 344, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (159977) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [351, 339, 361, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (600591) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [374, 340, 363, 46, 1, 371, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (217693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [374, 340, 363, 46, 372, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (2057) 12500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [362, 378, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (452061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 368], ⟨areaIndex (0, 7, 8), true, ((mkRat (414937) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 362, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (380501) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 363, 340], ⟨areaIndex (4, 5, 9), true, ((mkRat (177811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 372, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (37201) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [379, 20, 16, 19, 375], ⟨areaIndex (0, 4, 5), true, ((mkRat (1041) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [359, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (35603) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 363, 384, 374], ⟨areaIndex (0, 4, 6), true, ((mkRat (164609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 353, 361, 17, 370], ⟨areaIndex (5, 6, 7), true, ((mkRat (122623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 354, 363, 17, 370], ⟨areaIndex (5, 6, 9), true, ((mkRat (106781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 356, 45, 16, 366], ⟨areaIndex (4, 8, 9), true, ((mkRat (111121) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [385, 353, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (144189) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [381, 25, 389, 18, 382, 380, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (2667) 12500))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [362, 25, 389, 353, 363, 380, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (79359) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [357, 22, 46, 11, 390, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (138893) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [359, 377, 379, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (98397) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 359, 380, 357, 19, 358, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (229329) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 359, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (88043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [394, 377, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (507487) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [393, 383, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (380697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 384, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (694769) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [362, 386, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (45211) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 387], ⟨areaIndex (0, 6, 7), true, ((mkRat (308623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 388], ⟨areaIndex (0, 6, 9), true, ((mkRat (292781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 395], ⟨areaIndex (0, 7, 8), true, ((mkRat (415329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 391], ⟨areaIndex (0, 8, 9), true, ((mkRat (1248) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [390, 393, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (188041) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 396], ⟨areaIndex (3, 4, 7), true, ((mkRat (181043) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 389], ⟨areaIndex (3, 4, 8), true, ((mkRat (204121) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 363, 388], ⟨areaIndex (4, 5, 9), true, ((mkRat (356363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 398, 377, 14, 32, 406], ⟨areaIndex (4, 6, 7), true, ((mkRat (207471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 398, 377, 400, 33, 407], ⟨areaIndex (4, 6, 8), true, ((mkRat (195023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 398, 377, 16, 367, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (2449) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [369, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (53119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 404, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (650087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 404, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (91089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 404, 80, 1, 385, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (113819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 408, 20, 384, 403, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (57463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 411, 402, 386, 59, 413], ⟨areaIndex (0, 2, 6), false, ((mkRat (2327) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 411, 402, 386, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (15593) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [375, 391, 20, 19, 397, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (21827) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [375, 391, 20, 19, 400, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (20821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [375, 391, 20, 19, 62, 407, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (630351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 391, 45, 412, 421, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (22017) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [376, 392, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (319937) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [399, 387, 409, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (150139) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [422, 388, 411, 46, 1, 419, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (43557) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [422, 388, 411, 46, 420, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (164689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [410, 426, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (56589) 125000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 416], ⟨areaIndex (0, 7, 8), true, ((mkRat (103963) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 410, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (381023) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 411, 388], ⟨areaIndex (4, 5, 9), true, ((mkRat (356517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 420, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (148877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [427, 20, 16, 19, 423], ⟨areaIndex (0, 4, 5), true, ((mkRat (20833) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [407, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (142603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 411, 432, 422], ⟨areaIndex (0, 4, 6), true, ((mkRat (41179) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 401, 409, 17, 418], ⟨areaIndex (5, 6, 7), true, ((mkRat (123123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 402, 411, 17, 418], ⟨areaIndex (5, 6, 9), true, ((mkRat (2681) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 404, 45, 16, 414], ⟨areaIndex (4, 8, 9), true, ((mkRat (223259) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [433, 401, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (144363) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [429, 25, 437, 18, 430, 428, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (214241) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [410, 25, 437, 401, 411, 428, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (159503) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [405, 22, 46, 11, 438, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69479) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [407, 425, 427, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (197259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 407, 428, 405, 19, 406, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (28753) 125000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 407, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (141) 800))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [442, 425, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (127011) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [441, 431, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (76167) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [64, 432, 18], ⟨areaIndex (4, 5, 7), false, ((mkRat (138933) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [410, 434, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (452739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 435], ⟨areaIndex (0, 6, 7), true, ((mkRat (309123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 436], ⟨areaIndex (0, 6, 9), true, ((mkRat (7331) 25000))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 443], ⟨areaIndex (0, 7, 8), true, ((mkRat (52003) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 439], ⟨areaIndex (0, 8, 9), true, ((mkRat (400241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [438, 441, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (376321) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 444], ⟨areaIndex (3, 4, 7), true, ((mkRat (1449) 4000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 437], ⟨areaIndex (3, 4, 8), true, ((mkRat (409259) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 411, 436], ⟨areaIndex (4, 5, 9), true, ((mkRat (22311) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 446, 425, 14, 32, 454], ⟨areaIndex (4, 6, 7), true, ((mkRat (207531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 446, 425, 448, 33, 455], ⟨areaIndex (4, 6, 8), true, ((mkRat (48833) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 446, 425, 16, 415, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (156821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [417, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (53123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 2, true⟩, [63, 45, 452, 80, 58, 61], ⟨areaIndex (0, 2, 9), false, ((mkRat (162383) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 452, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (113641) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 45, 452, 80, 1, 433, 33], ⟨areaIndex (1, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 456, 20, 432, 451, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (230383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 2, true⟩, [126, 459, 450, 434, 59, 461], ⟨areaIndex (0, 2, 6), false, ((mkRat (148877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 459, 450, 434, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (389281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [423, 439, 20, 19, 445, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (87353) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [423, 439, 20, 19, 448, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (41667) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [423, 439, 20, 19, 62, 455, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (78773) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 439, 45, 460, 469, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (550363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [424, 440, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (39991) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [447, 435, 457, 46, 71, 120, 43], ⟨areaIndex (3, 6, 8), false, ((mkRat (600537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [470, 436, 459, 46, 1, 467, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (108919) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [470, 436, 459, 46, 468, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (82381) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [458, 474, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (226547) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 464], ⟨areaIndex (0, 7, 8), true, ((mkRat (416383) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 458, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (95333) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 459, 436], ⟨areaIndex (4, 5, 9), true, ((mkRat (357061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 468, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (74459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [475, 20, 16, 19, 471], ⟨areaIndex (0, 4, 5), true, ((mkRat (41681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [455, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (142719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 459, 480, 470], ⟨areaIndex (0, 4, 6), true, ((mkRat (82389) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 449, 457, 17, 466], ⟨areaIndex (5, 6, 7), true, ((mkRat (123429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [46, 450, 459, 17, 466], ⟨areaIndex (5, 6, 9), true, ((mkRat (336) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 452, 45, 16, 462], ⟨areaIndex (4, 8, 9), true, ((mkRat (3498) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [481, 449, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (14447) 100000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [477, 25, 485, 18, 478, 476, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (107383) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [458, 25, 485, 449, 459, 476, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (159973) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [453, 22, 46, 11, 486, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69499) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [455, 473, 475, 28, 11, 31, 62], ⟨areaIndex (1, 6, 8), true, ((mkRat (9877) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 7 8), [18, 455, 476, 453, 19, 454, 62], ⟨areaIndex (5, 7, 8), true, ((mkRat (230437) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 455, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (176349) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [490, 473, 22], ⟨areaIndex (0, 1, 8), true, ((mkRat (254189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [489, 479, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (95229) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [458, 482, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (45311) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 483], ⟨areaIndex (0, 6, 7), true, ((mkRat (309429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [20, 17, 484], ⟨areaIndex (0, 6, 9), true, ((mkRat (3669) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 7, 8)), [18, 19, 491], ⟨areaIndex (0, 7, 8), true, ((mkRat (416437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [19, 20, 487], ⟨areaIndex (0, 8, 9), true, ((mkRat (200383) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [486, 489, 46], ⟨areaIndex (3, 4, 5), true, ((mkRat (94117) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 492], ⟨areaIndex (3, 4, 7), true, ((mkRat (362349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 485], ⟨areaIndex (3, 4, 8), true, ((mkRat (25617) 62500))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [46, 459, 484], ⟨areaIndex (4, 5, 9), true, ((mkRat (357341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [54, 28, 494, 473, 14, 32, 501], ⟨areaIndex (4, 6, 7), true, ((mkRat (207567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 494, 473, 495, 33, 502], ⟨areaIndex (4, 6, 8), true, ((mkRat (48879) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 28, 494, 473, 16, 463, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (156871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [465, 37, 17, 7, 80, 36, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (17) 160))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [63, 45, 499, 80, 63], ⟨areaIndex (0, 3, 9), false, ((mkRat (454039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [126, 503, 20, 480, 498, 47, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (230699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [126, 506, 497, 482, 126], ⟨areaIndex (0, 4, 6), false, ((mkRat (388951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 1, true⟩, [471, 487, 20, 19, 493, 6], ⟨areaIndex (0, 1, 5), true, ((mkRat (174759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 0, 4, true⟩, [471, 487, 20, 19, 495, 16], ⟨areaIndex (0, 4, 5), true, ((mkRat (83363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 8), 5, 3, 4, true⟩, [471, 487, 20, 19, 62, 502, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (126017) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [120, 487, 45, 507, 513, 73], ⟨areaIndex (4, 5, 9), false, ((mkRat (22013) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 8, false⟩, [472, 488, 45, 42, 63, 22], ⟨areaIndex (0, 8, 9), false, ((mkRat (319923) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 1, true⟩, [514, 484, 506, 46, 1, 511, 6], ⟨areaIndex (0, 1, 6), true, ((mkRat (217869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 4, true⟩, [514, 484, 506, 46, 512, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (32961) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [505, 517, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (453321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 5), [18, 19, 509], ⟨areaIndex (0, 7, 8), true, ((mkRat (416699) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [46, 505, 49], ⟨areaIndex (4, 5, 8), true, ((mkRat (95379) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [46, 506, 484], ⟨areaIndex (4, 5, 9), true, ((mkRat (357391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [9, 18, 99, 512, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (148941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [518, 20, 16, 19, 515], ⟨areaIndex (0, 4, 5), true, ((mkRat (4169) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [502, 1, 33, 9, 65], ⟨areaIndex (1, 3, 4), true, ((mkRat (14279) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 9⟩), [46, 16, 506, 523, 514], ⟨areaIndex (0, 4, 6), true, ((mkRat (82407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 7⟩), [46, 496, 504, 17, 510], ⟨areaIndex (5, 6, 7), true, ((mkRat (3863) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 499, 45, 16, 508], ⟨areaIndex (4, 8, 9), true, ((mkRat (112119) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [524, 496, 31, 99, 28, 14, 55], ⟨areaIndex (3, 4, 6), true, ((mkRat (18067) 125000))⟩⟩,
    ⟨.relation (.six 0 7 4 5 8 9), [520, 25, 527, 18, 521, 519, 64], ⟨areaIndex (5, 8, 9), true, ((mkRat (107541) 500000))⟩⟩,
    ⟨.relation (.six 0 7 4 6 8 9), [505, 25, 527, 496, 506, 519, 64], ⟨areaIndex (6, 8, 9), true, ((mkRat (32051) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [500, 22, 46, 11, 528, 19, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (69511) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [14, 45, 25, 502, 16, 43, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (176409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [531, 522, 17], ⟨areaIndex (0, 3, 6), true, ((mkRat (380963) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [505, 525, 22], ⟨areaIndex (0, 4, 8), true, ((mkRat (45333) 100000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [18, 17, 526], ⟨areaIndex (0, 6, 7), true, ((mkRat (19351) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 44, 532], ⟨areaIndex (3, 4, 7), true, ((mkRat (362409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 45, 527], ⟨areaIndex (3, 4, 8), true, ((mkRat (205119) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [45, 507, 529], ⟨areaIndex (3, 5, 8), true, ((mkRat (103583) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [45, 42, 530], ⟨areaIndex (3, 6, 8), true, ((mkRat (69251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [54, 28, 533, 516, 534, 33, 537], ⟨areaIndex (4, 6, 8), true, ((mkRat (195627) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 536 (3, 4, 7) false, [((mkRat (-1362409) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 520 (4, 5, 8) true, [((mkRat (-95379) 250000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 540 (4, 6, 8) true, [((mkRat (-195627) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 527 (4, 8, 9) false, [((mkRat (-112119) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 46 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 18 (0, 5, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 19 (0, 5, 8) true, [((mkRat (-93) 1000), []), (1, [4, 11]), (-1, [5, 10])]⟩,
    ⟨.endpoint 538 (3, 5, 8) false, [((mkRat (-103583) 250000), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 539 (3, 6, 8) false, [((mkRat (-69251) 200000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 535 (0, 6, 7) false, [((mkRat (-19351) 62500), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 8 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩],
    [⟨0, 11, true, ((mkRat (149239) 200000))⟩,
    ⟨1, 9, true, ((mkRat (61571) 125000))⟩,
    ⟨2, 5, false, ((mkRat (516551) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (564291) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (376053) 500000))⟩,
    ⟨4, 13, false, ((mkRat (715851) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (120311) 500000))⟩,
    ⟨6, 5, true, ((mkRat (191469) 1000000))⟩,
    ⟨7, 4, true, ((mkRat (50261) 250000))⟩,
    ⟨8, 4, false, ((mkRat (530391) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (35929) 62500))⟩,
    ⟨10, 7, true, ((mkRat (214069) 500000))⟩,
    ⟨0, 11, true, ((mkRat (746479) 1000000))⟩,
    ⟨11, 8, true, ((mkRat (23119) 31250))⟩,
    ⟨2, 10, true, ((mkRat (564863) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (185479) 500000))⟩,
    ⟨5, 6, true, ((mkRat (241149) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (192027) 1000000))⟩,
    ⟨7, 4, true, ((mkRat (50367) 250000))⟩,
    ⟨8, 4, false, ((mkRat (265159) 500000))⟩,
    ⟨9, 6, false, ((mkRat (287349) 500000))⟩,
    ⟨10, 7, true, ((mkRat (214199) 500000))⟩,
    ⟨0, 11, true, ((mkRat (186633) 250000))⟩,
    ⟨2, 10, true, ((mkRat (565189) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (241381) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (48059) 250000))⟩,
    ⟨7, 4, true, ((mkRat (201649) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (530291) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (71833) 125000))⟩,
    ⟨10, 7, true, ((mkRat (13391) 31250))⟩],
    [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]⟩⟩

def bittt_node_rpmpmmpmpmmmmStage0Input : Box := [((mkRat (170583) 500000), 1), ((mkRat (170583) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]

def bittt_node_rpmpmmpmpmmmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpmpmmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts0
theorem bittt_node_rpmpmmpmpmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts0 bittt_node_rpmpmmpmpmmmmStage0SignData1 = some bittt_node_rpmpmmpmpmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts1
theorem bittt_node_rpmpmmpmpmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts1 bittt_node_rpmpmmpmpmmmmStage0SignData2 = some bittt_node_rpmpmmpmpmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts2
theorem bittt_node_rpmpmmpmpmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts2 bittt_node_rpmpmmpmpmmmmStage0SignData3 = some bittt_node_rpmpmmpmpmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts3
theorem bittt_node_rpmpmmpmpmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts3 bittt_node_rpmpmmpmpmmmmStage0SignData4 = some bittt_node_rpmpmmpmpmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts4
theorem bittt_node_rpmpmmpmpmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts4 bittt_node_rpmpmmpmpmmmmStage0SignData5 = some bittt_node_rpmpmmpmpmmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage0.signs.drop 40).take 3
def bittt_node_rpmpmmpmpmmmmStage0Facts6 : List SFact := bittt_node_rpmpmmpmpmmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage0Facts5
theorem bittt_node_rpmpmmpmpmmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts5 bittt_node_rpmpmmpmpmmmmStage0SignData6 = some bittt_node_rpmpmmpmpmmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts0 bittt_node_rpmpmmpmpmmmmStage0.signs = some bittt_node_rpmpmmpmpmmmmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmStage0SignData1 ++ (bittt_node_rpmpmmpmpmmmmStage0SignData2 ++ (bittt_node_rpmpmmpmpmmmmStage0SignData3 ++ (bittt_node_rpmpmmpmpmmmmStage0SignData4 ++ (bittt_node_rpmpmmpmpmmmmStage0SignData5 ++ (bittt_node_rpmpmmpmpmmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts0 steps = some bittt_node_rpmpmmpmpmmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage0Signs5_checked (bittt_node_rpmpmmpmpmmmmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Seeds_checked : bittt_node_rpmpmmpmpmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage0Seeds0_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds1_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds2_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds3_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds4_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds5_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds6_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds7_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds8_checked, bittt_node_rpmpmmpmpmmmmStage0Seeds9_checked]

def bittt_node_rpmpmmpmpmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (813404077) 1000000000))⟩,
    ⟨38, false, ((mkRat (953336227) 1000000000))⟩,
    ⟨47, false, ((mkRat (47734427) 50000000))⟩,
    ⟨48, false, ((mkRat (813272341) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (37776600279) 50000000000))⟩,
    ⟨89, false, ((mkRat (724911636059) 1000000000000))⟩,
    ⟨345, false, ((mkRat (77784387157) 113375000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (321641887) 500000000))⟩,
    ⟨458, false, ((mkRat (20146707043) 31250000000))⟩,
    ⟨459, false, ((mkRat (154950405519) 250000000000))⟩,
    ⟨39, false, ((mkRat (581337) 1000000))⟩,
    ⟨15, true, ((mkRat (124827) 1000000))⟩,
    ⟨36, true, ((mkRat (35531) 125000))⟩,
    ⟨35, true, ((mkRat (14971) 125000))⟩,
    ⟨45, true, ((mkRat (124827) 1000000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨346, true, ((mkRat (13387) 125000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (63869) 500000))⟩,
    ⟨46, true, ((mkRat (66543) 500000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨189, true, ((mkRat (19719) 125000))⟩,
    ⟨489, true, ((mkRat (19457) 125000))⟩,
    ⟨346, true, ((mkRat (126127) 1000000))⟩,
    ⟨689, true, ((mkRat (95697) 1000000))⟩,
    ⟨589, true, ((mkRat (123877) 1000000))⟩,
    ⟨236, true, ((mkRat (13199) 100000))⟩,
    ⟨356, true, ((mkRat (15711) 125000))⟩,
    ⟨346, true, ((mkRat (134549) 1000000))⟩,
    ⟨138, true, ((mkRat (145237) 500000))⟩,
    ⟨469, true, ((mkRat (56569) 500000))⟩,
    ⟨16, true, ((mkRat (36689) 250000))⟩,
    ⟨168, true, ((mkRat (6629) 50000))⟩,
    ⟨169, true, ((mkRat (48773) 500000))⟩,
    ⟨578, true, ((mkRat (65433) 500000))⟩,
    ⟨179, true, ((mkRat (81869) 500000))⟩,
    ⟨479, true, ((mkRat (162619) 1000000))⟩,
    ⟨16, true, ((mkRat (82821) 500000))⟩,
    ⟨468, true, ((mkRat (24649) 250000))⟩,
    ⟨156, true, ((mkRat (47971) 500000))⟩,
    ⟨18, true, ((mkRat (195611) 500000))⟩,
    ⟨36, false, ((mkRat (180929) 250000))⟩,
    ⟨36, true, ((mkRat (42307) 125000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (26451) 40000))⟩,
    ⟨48, true, ((mkRat (162341) 500000))⟩,
    ⟨78, true, ((mkRat (158433) 500000))⟩,
    ⟨89, true, ((mkRat (309877) 1000000))⟩,
    ⟨123, true, ((mkRat (31799) 100000))⟩,
    ⟨138, true, ((mkRat (174059) 500000))⟩,
    ⟨159, true, ((mkRat (35811) 125000))⟩,
    ⟨345, true, ((mkRat (353237) 1000000))⟩,
    ⟨347, true, ((mkRat (348619) 1000000))⟩,
    ⟨348, true, ((mkRat (42707) 125000))⟩,
    ⟨368, true, ((mkRat (281697) 1000000))⟩,
    ⟨458, true, ((mkRat (71149) 250000))⟩,
    ⟨459, true, ((mkRat (149569) 500000))⟩,
    ⟨26, false, ((mkRat (50501) 62500))⟩,
    ⟨467, true, ((mkRat (95617) 500000))⟩,
    ⟨469, true, ((mkRat (148893) 1000000))⟩,
    ⟨235, true, ((mkRat (116719) 1000000))⟩,
    ⟨236, true, ((mkRat (164157) 1000000))⟩,
    ⟨359, true, ((mkRat (105207) 1000000))⟩,
    ⟨578, true, ((mkRat (172767) 1000000))⟩,
    ⟨45, true, ((mkRat (129717) 1000000))⟩,
    ⟨19, false, ((mkRat (877841) 1000000))⟩,
    ⟨29, false, ((mkRat (44263) 62500))⟩,
    ⟨39, false, ((mkRat (27523) 50000))⟩,
    ⟨149, true, ((mkRat (104291) 1000000))⟩,
    ⟨589, true, ((mkRat (125639) 1000000))⟩,
    ⟨26, false, ((mkRat (31197) 40000))⟩,
    ⟨678, true, ((mkRat (5283) 40000))⟩,
    ⟨358, false, ((mkRat (707193) 1000000))⟩,
    ⟨457, false, ((mkRat (177053) 250000))⟩,
    ⟨15, true, ((mkRat (76311) 500000))⟩,
    ⟨45, true, ((mkRat (4477) 31250))⟩,
    ⟨135, false, ((mkRat (328037) 500000))⟩,
    ⟨345, false, ((mkRat (651381) 1000000))⟩,
    ⟨468, true, ((mkRat (156521) 1000000))⟩,
    ⟨368, false, ((mkRat (611801) 1000000))⟩,
    ⟨49, false, ((mkRat (419703) 500000))⟩,
    ⟨489, true, ((mkRat (156647) 1000000))⟩,
    ⟨689, true, ((mkRat (12667) 100000))⟩,
    ⟨459, false, ((mkRat (282363) 500000))⟩,
    ⟨89, false, ((mkRat (324683) 500000))⟩,
    ⟨368, false, ((mkRat (121449) 200000))⟩,
    ⟨679, true, ((mkRat (51521) 500000))⟩,
    ⟨16, true, ((mkRat (207693) 1000000))⟩,
    ⟨46, true, ((mkRat (152061) 1000000))⟩,
    ⟨48, true, ((mkRat (200791) 500000))⟩,
    ⟨46, false, ((mkRat (411513) 1000000))⟩,
    ⟨78, true, ((mkRat (358767) 1000000))⟩,
    ⟨89, true, ((mkRat (311639) 1000000))⟩,
    ⟨123, true, ((mkRat (350157) 1000000))⟩,
    ⟨348, true, ((mkRat (342647) 1000000))⟩,
    ⟨357, true, ((mkRat (291207) 1000000))⟩,
    ⟨367, true, ((mkRat (144521) 500000))⟩,
    ⟨458, true, ((mkRat (342521) 1000000))⟩,
    ⟨459, true, ((mkRat (334893) 1000000))⟩,
    ⟨35, true, ((mkRat (69711) 500000))⟩,
    ⟨45, true, ((mkRat (31381) 200000))⟩,
    ⟨134, true, ((mkRat (16877) 125000))⟩,
    ⟨46, true, ((mkRat (155657) 1000000))⟩,
    ⟨569, true, ((mkRat (96701) 1000000))⟩,
    ⟨139, true, ((mkRat (50811) 500000))⟩,
    ⟨489, true, ((mkRat (84951) 500000))⟩,
    ⟨346, true, ((mkRat (69011) 500000))⟩,
    ⟨589, true, ((mkRat (21971) 125000))⟩,
    ⟨356, true, ((mkRat (135537) 1000000))⟩,
    ⟨567, true, ((mkRat (10761) 100000))⟩,
    ⟨168, true, ((mkRat (43641) 250000))⟩,
    ⟨169, true, ((mkRat (103263) 1000000))⟩,
    ⟨189, true, ((mkRat (21959) 125000))⟩,
    ⟨245, true, ((mkRat (2027) 20000))⟩,
    ⟨258, true, ((mkRat (1203) 8000))⟩,
    ⟨578, true, ((mkRat (48171) 250000))⟩,
    ⟨479, true, ((mkRat (42207) 250000))⟩,
    ⟨689, true, ((mkRat (127703) 1000000))⟩,
    ⟨18, true, ((mkRat (475257) 1000000))⟩,
    ⟨28, true, ((mkRat (2691) 8000))⟩,
    ⟨36, true, ((mkRat (367959) 1000000))⟩,
    ⟨457, false, ((mkRat (44049) 62500))⟩,
    ⟨48, true, ((mkRat (202589) 500000))⟩,
    ⟨67, true, ((mkRat (29361) 100000))⟩,
    ⟨69, true, ((mkRat (282701) 1000000))⟩,
    ⟨78, true, ((mkRat (94671) 250000))⟩,
    ⟨89, true, ((mkRat (45221) 125000))⟩,
    ⟨138, true, ((mkRat (185147) 500000))⟩,
    ⟨345, true, ((mkRat (366559) 1000000))⟩,
    ⟨347, true, ((mkRat (88707) 250000))⟩,
    ⟨348, true, ((mkRat (177951) 500000))⟩,
    ⟨368, true, ((mkRat (313703) 1000000))⟩,
    ⟨459, true, ((mkRat (169297) 500000))⟩,
    ⟨467, true, ((mkRat (25409) 125000))⟩,
    ⟨468, true, ((mkRat (35327) 200000))⟩,
    ⟨469, true, ((mkRat (153047) 1000000))⟩,
    ⟨236, true, ((mkRat (35163) 200000))⟩,
    ⟨359, true, ((mkRat (105647) 1000000))⟩,
    ⟨29, false, ((mkRat (337841) 500000))⟩,
    ⟨39, false, ((mkRat (498569) 1000000))⟩,
    ⟨149, true, ((mkRat (6809) 62500))⟩,
    ⟨189, true, ((mkRat (186879) 1000000))⟩,
    ⟨489, true, ((mkRat (87291) 500000))⟩,
    ⟨578, true, ((mkRat (208237) 1000000))⟩,
    ⟨26, false, ((mkRat (189383) 250000))⟩,
    ⟨46, false, ((mkRat (201829) 500000))⟩,
    ⟨678, true, ((mkRat (2267) 15625))⟩,
    ⟨15, true, ((mkRat (167457) 1000000))⟩,
    ⟨45, true, ((mkRat (7871) 50000))⟩,
    ⟨345, false, ((mkRat (128621) 200000))⟩,
    ⟨689, true, ((mkRat (133461) 1000000))⟩,
    ⟨459, false, ((mkRat (559519) 1000000))⟩,
    ⟨89, false, ((mkRat (129417) 200000))⟩,
    ⟨368, false, ((mkRat (606571) 1000000))⟩,
    ⟨16, true, ((mkRat (213261) 1000000))⟩,
    ⟨46, true, ((mkRat (39603) 250000))⟩,
    ⟨48, true, ((mkRat (428047) 1000000))⟩,
    ⟨78, true, ((mkRat (394237) 1000000))⟩,
    ⟨123, true, ((mkRat (72363) 200000))⟩,
    ⟨138, true, ((mkRat (381501) 1000000))⟩,
    ⟨348, true, ((mkRat (180291) 500000))⟩,
    ⟨457, true, ((mkRat (201941) 500000))⟩,
    ⟨458, true, ((mkRat (72527) 200000))⟩,
    ⟨459, true, ((mkRat (85687) 250000))⟩,
    ⟨35, true, ((mkRat (145131) 1000000))⟩,
    ⟨45, true, ((mkRat (80631) 500000))⟩,
    ⟨134, true, ((mkRat (137067) 1000000))⟩,
    ⟨46, true, ((mkRat (159463) 1000000))⟩,
    ⟨569, true, ((mkRat (100393) 1000000))⟩,
    ⟨489, true, ((mkRat (24617) 125000))⟩,
    ⟨346, true, ((mkRat (140597) 1000000))⟩,
    ⟨589, true, ((mkRat (196047) 1000000))⟩,
    ⟨689, true, ((mkRat (140973) 1000000))⟩,
    ⟨356, true, ((mkRat (27471) 200000))⟩,
    ⟨567, true, ((mkRat (114511) 1000000))⟩,
    ⟨268, true, ((mkRat (17137) 100000))⟩,
    ⟨168, true, ((mkRat (182829) 1000000))⟩,
    ⟨169, true, ((mkRat (20757) 200000))⟩,
    ⟨578, true, ((mkRat (42577) 200000))⟩,
    ⟨479, true, ((mkRat (170577) 1000000))⟩,
    ⟨156, true, ((mkRat (100083) 1000000))⟩,
    ⟨18, true, ((mkRat (48909) 100000))⟩,
    ⟨36, true, ((mkRat (187743) 500000))⟩,
    ⟨457, false, ((mkRat (700427) 1000000))⟩,
    ⟨48, true, ((mkRat (214549) 500000))⟩,
    ⟨67, true, ((mkRat (300511) 1000000))⟩,
    ⟨69, true, ((mkRat (286393) 1000000))⟩,
    ⟨78, true, ((mkRat (79777) 200000))⟩,
    ⟨89, true, ((mkRat (382047) 1000000))⟩,
    ⟨128, true, ((mkRat (447199) 1000000))⟩,
    ⟨158, true, ((mkRat (46989) 125000))⟩,
    ⟨345, true, ((mkRat (46369) 125000))⟩,
    ⟨347, true, ((mkRat (356577) 1000000))⟩,
    ⟨348, true, ((mkRat (47867) 125000))⟩,
    ⟨459, true, ((mkRat (8661) 25000))⟩,
    ⟨467, true, ((mkRat (205103) 1000000))⟩,
    ⟨468, true, ((mkRat (186089) 1000000))⟩,
    ⟨469, true, ((mkRat (154879) 1000000))⟩,
    ⟨236, true, ((mkRat (1807) 10000))⟩,
    ⟨359, true, ((mkRat (5301) 50000))⟩,
    ⟨29, false, ((mkRat (66297) 100000))⟩,
    ⟨39, false, ((mkRat (47829) 100000))⟩,
    ⟨149, true, ((mkRat (110659) 1000000))⟩,
    ⟨578, true, ((mkRat (54811) 250000))⟩,
    ⟨26, false, ((mkRat (93933) 125000))⟩,
    ⟨46, false, ((mkRat (199067) 500000))⟩,
    ⟨15, true, ((mkRat (34007) 200000))⟩,
    ⟨45, true, ((mkRat (161413) 1000000))⟩,
    ⟨345, false, ((mkRat (79749) 125000))⟩,
    ⟨169, true, ((mkRat (104671) 1000000))⟩,
    ⟨459, false, ((mkRat (69757) 125000))⟩,
    ⟨89, false, ((mkRat (129349) 200000))⟩,
    ⟨368, false, ((mkRat (605869) 1000000))⟩,
    ⟨16, true, ((mkRat (26817) 125000))⟩,
    ⟨46, true, ((mkRat (40113) 250000))⟩,
    ⟨48, true, ((mkRat (439541) 1000000))⟩,
    ⟨78, true, ((mkRat (101311) 250000))⟩,
    ⟨123, true, ((mkRat (3667) 10000))⟩,
    ⟨458, true, ((mkRat (372089) 1000000))⟩,
    ⟨459, true, ((mkRat (21767) 62500))⟩,
    ⟨35, true, ((mkRat (73371) 500000))⟩,
    ⟨45, true, ((mkRat (162999) 1000000))⟩,
    ⟨134, true, ((mkRat (17453) 125000))⟩,
    ⟨46, true, ((mkRat (40223) 250000))⟩,
    ⟨567, true, ((mkRat (59053) 500000))⟩,
    ⟨569, true, ((mkRat (25769) 250000))⟩,
    ⟨489, true, ((mkRat (209229) 1000000))⟩,
    ⟨258, true, ((mkRat (41281) 250000))⟩,
    ⟨346, true, ((mkRat (142311) 1000000))⟩,
    ⟨589, true, ((mkRat (102231) 500000))⟩,
    ⟨689, true, ((mkRat (14973) 100000))⟩,
    ⟨356, true, ((mkRat (138053) 1000000))⟩,
    ⟨168, true, ((mkRat (189209) 1000000))⟩,
    ⟨578, true, ((mkRat (55253) 250000))⟩,
    ⟨479, true, ((mkRat (86379) 500000))⟩,
    ⟨18, true, ((mkRat (99349) 200000))⟩,
    ⟨28, true, ((mkRat (87781) 250000))⟩,
    ⟨36, true, ((mkRat (75559) 200000))⟩,
    ⟨457, false, ((mkRat (69869) 100000))⟩,
    ⟨48, true, ((mkRat (439981) 1000000))⟩,
    ⟨67, true, ((mkRat (152053) 500000))⟩,
    ⟨69, true, ((mkRat (72269) 250000))⟩,
    ⟨78, true, ((mkRat (101753) 250000))⟩,
    ⟨89, true, ((mkRat (195231) 500000))⟩,
    ⟨345, true, ((mkRat (93341) 250000))⟩,
    ⟨347, true, ((mkRat (179379) 500000))⟩,
    ⟨348, true, ((mkRat (395229) 1000000))⟩,
    ⟨459, true, ((mkRat (70191) 200000))⟩,
    ⟨467, true, ((mkRat (205907) 1000000))⟩,
    ⟨468, true, ((mkRat (47527) 250000))⟩,
    ⟨469, true, ((mkRat (38891) 250000))⟩,
    ⟨236, true, ((mkRat (18313) 100000))⟩,
    ⟨359, true, ((mkRat (53063) 500000))⟩,
    ⟨29, false, ((mkRat (131539) 200000))⟩,
    ⟨39, false, ((mkRat (3759) 8000))⟩,
    ⟨149, true, ((mkRat (22419) 200000))⟩,
    ⟨578, true, ((mkRat (7009) 31250))⟩,
    ⟨26, false, ((mkRat (749063) 1000000))⟩,
    ⟨46, false, ((mkRat (197383) 500000))⟩,
    ⟨15, true, ((mkRat (6849) 40000))⟩,
    ⟨45, true, ((mkRat (163063) 1000000))⟩,
    ⟨345, false, ((mkRat (636039) 1000000))⟩,
    ⟨169, true, ((mkRat (211) 2000))⟩,
    ⟨459, false, ((mkRat (139353) 250000))⟩,
    ⟨89, false, ((mkRat (64639) 100000))⟩,
    ⟨368, false, ((mkRat (302793) 500000))⟩,
    ⟨16, true, ((mkRat (215103) 1000000))⟩,
    ⟨46, true, ((mkRat (10081) 62500))⟩,
    ⟨48, true, ((mkRat (111101) 250000))⟩,
    ⟨78, true, ((mkRat (25643) 62500))⟩,
    ⟨123, true, ((mkRat (36913) 100000))⟩,
    ⟨458, true, ((mkRat (94027) 250000))⟩,
    ⟨459, true, ((mkRat (8791) 25000))⟩,
    ⟨35, true, ((mkRat (147407) 1000000))⟩,
    ⟨45, true, ((mkRat (163789) 1000000))⟩,
    ⟨134, true, ((mkRat (141029) 1000000))⟩,
    ⟨46, true, ((mkRat (161499) 1000000))⟩,
    ⟨567, true, ((mkRat (2403) 20000))⟩,
    ⟨569, true, ((mkRat (104749) 1000000))⟩,
    ⟨489, true, ((mkRat (107321) 500000))⟩,
    ⟨346, true, ((mkRat (3581) 25000))⟩,
    ⟨589, true, ((mkRat (52167) 250000))⟩,
    ⟨689, true, ((mkRat (76873) 500000))⟩,
    ⟨356, true, ((mkRat (34609) 250000))⟩,
    ⟨138, true, ((mkRat (414421) 1000000))⟩,
    ⟨268, true, ((mkRat (182607) 1000000))⟩,
    ⟨168, true, ((mkRat (192551) 1000000))⟩,
    ⟨578, true, ((mkRat (45051) 200000))⟩,
    ⟨479, true, ((mkRat (173957) 1000000))⟩,
    ⟨156, true, ((mkRat (50457) 500000))⟩,
    ⟨18, true, ((mkRat (250327) 500000))⟩,
    ⟨36, true, ((mkRat (378843) 1000000))⟩,
    ⟨457, false, ((mkRat (6979) 10000))⟩,
    ⟨48, true, ((mkRat (444607) 1000000))⟩,
    ⟨67, true, ((mkRat (6123) 20000))⟩,
    ⟨69, true, ((mkRat (290749) 1000000))⟩,
    ⟨78, true, ((mkRat (82251) 200000))⟩,
    ⟨89, true, ((mkRat (98667) 250000))⟩,
    ⟨128, true, ((mkRat (234079) 500000))⟩,
    ⟨158, true, ((mkRat (77293) 200000))⟩,
    ⟨345, true, ((mkRat (93669) 250000))⟩,
    ⟨347, true, ((mkRat (359957) 1000000))⟩,
    ⟨348, true, ((mkRat (200321) 500000))⟩,
    ⟨459, true, ((mkRat (353313) 1000000))⟩,
    ⟨467, true, ((mkRat (51579) 250000))⟩,
    ⟨468, true, ((mkRat (95937) 500000))⟩,
    ⟨469, true, ((mkRat (156127) 1000000))⟩,
    ⟨236, true, ((mkRat (23057) 125000))⟩,
    ⟨359, true, ((mkRat (13271) 125000))⟩,
    ⟨29, false, ((mkRat (655059) 1000000))⟩,
    ⟨39, false, ((mkRat (465669) 1000000))⟩,
    ⟨149, true, ((mkRat (112883) 1000000))⟩,
    ⟨578, true, ((mkRat (56739) 250000))⟩,
    ⟨26, false, ((mkRat (373819) 500000))⟩,
    ⟨46, false, ((mkRat (39253) 100000))⟩,
    ⟨15, true, ((mkRat (85941) 500000))⟩,
    ⟨45, true, ((mkRat (81909) 500000))⟩,
    ⟨345, false, ((mkRat (127013) 200000))⟩,
    ⟨169, true, ((mkRat (52967) 500000))⟩,
    ⟨459, false, ((mkRat (557073) 1000000))⟩,
    ⟨89, false, ((mkRat (646247) 1000000))⟩,
    ⟨368, false, ((mkRat (605457) 1000000))⟩,
    ⟨16, true, ((mkRat (215441) 1000000))⟩,
    ⟨46, true, ((mkRat (161771) 1000000))⟩,
    ⟨48, true, ((mkRat (89329) 200000))⟩,
    ⟨78, true, ((mkRat (103239) 250000))⟩,
    ⟨123, true, ((mkRat (46307) 125000))⟩,
    ⟨458, true, ((mkRat (188937) 500000))⟩,
    ⟨459, true, ((mkRat (88469) 250000))⟩,
    ⟨35, true, ((mkRat (2308) 15625))⟩,
    ⟨45, true, ((mkRat (164147) 1000000))⟩,
    ⟨134, true, ((mkRat (8853) 62500))⟩,
    ⟨46, true, ((mkRat (161863) 1000000))⟩,
    ⟨567, true, ((mkRat (24283) 200000))⟩,
    ⟨569, true, ((mkRat (847) 8000))⟩,
    ⟨139, true, ((mkRat (103659) 1000000))⟩,
    ⟨189, true, ((mkRat (46107) 200000))⟩,
    ⟨489, true, ((mkRat (10871) 50000))⟩,
    ⟨258, true, ((mkRat (33927) 200000))⟩,
    ⟨346, true, ((mkRat (71859) 500000))⟩,
    ⟨589, true, ((mkRat (211061) 1000000))⟩,
    ⟨689, true, ((mkRat (155947) 1000000))⟩,
    ⟨356, true, ((mkRat (1733) 12500))⟩,
    ⟨168, true, ((mkRat (194073) 1000000))⟩,
    ⟨578, true, ((mkRat (227427) 1000000))⟩,
    ⟨479, true, ((mkRat (34897) 200000))⟩,
    ⟨18, true, ((mkRat (251257) 500000))⟩,
    ⟨28, true, ((mkRat (71127) 200000))⟩,
    ⟨36, true, ((mkRat (47419) 125000))⟩,
    ⟨457, false, ((mkRat (348771) 500000))⟩,
    ⟨48, true, ((mkRat (446737) 1000000))⟩,
    ⟨67, true, ((mkRat (61483) 200000))⟩,
    ⟨69, true, ((mkRat (467) 1600))⟩,
    ⟨78, true, ((mkRat (413427) 1000000))⟩,
    ⟨89, true, ((mkRat (397061) 1000000))⟩,
    ⟨138, true, ((mkRat (213597) 500000))⟩,
    ⟨345, true, ((mkRat (187679) 500000))⟩,
    ⟨347, true, ((mkRat (72097) 200000))⟩,
    ⟨348, true, ((mkRat (20171) 50000))⟩,
    ⟨459, true, ((mkRat (177501) 500000))⟩,
    ⟨467, true, ((mkRat (5163) 25000))⟩,
    ⟨468, true, ((mkRat (96387) 500000))⟩,
    ⟨469, true, ((mkRat (31287) 200000))⟩,
    ⟨236, true, ((mkRat (185251) 1000000))⟩,
    ⟨359, true, ((mkRat (106193) 1000000))⟩,
    ⟨29, false, ((mkRat (653559) 1000000))⟩,
    ⟨39, false, ((mkRat (115819) 250000))⟩,
    ⟨149, true, ((mkRat (113261) 1000000))⟩,
    ⟨578, true, ((mkRat (45703) 200000))⟩,
    ⟨26, false, ((mkRat (46677) 62500))⟩,
    ⟨46, false, ((mkRat (48887) 125000))⟩,
    ⟨15, true, ((mkRat (172187) 1000000))⟩,
    ⟨45, true, ((mkRat (513) 3125))⟩,
    ⟨345, false, ((mkRat (317293) 500000))⟩,
    ⟨169, true, ((mkRat (26533) 250000))⟩,
    ⟨459, false, ((mkRat (556897) 1000000))⟩,
    ⟨89, false, ((mkRat (646181) 1000000))⟩,
    ⟨368, false, ((mkRat (605397) 1000000))⟩,
    ⟨16, true, ((mkRat (215609) 1000000))⟩,
    ⟨46, true, ((mkRat (162009) 1000000))⟩,
    ⟨48, true, ((mkRat (447783) 1000000))⟩,
    ⟨78, true, ((mkRat (82903) 200000))⟩,
    ⟨123, true, ((mkRat (371251) 1000000))⟩,
    ⟨458, true, ((mkRat (189387) 500000))⟩,
    ⟨459, true, ((mkRat (35531) 100000))⟩,
    ⟨35, true, ((mkRat (2957) 20000))⟩,
    ⟨45, true, ((mkRat (20541) 125000))⟩,
    ⟨134, true, ((mkRat (70983) 500000))⟩,
    ⟨46, true, ((mkRat (20257) 125000))⟩,
    ⟨567, true, ((mkRat (12221) 100000))⟩,
    ⟨569, true, ((mkRat (21321) 200000))⟩,
    ⟨489, true, ((mkRat (13689) 62500))⟩,
    ⟨346, true, ((mkRat (28799) 200000))⟩,
    ⟨589, true, ((mkRat (42501) 200000))⟩,
    ⟨689, true, ((mkRat (39307) 250000))⟩,
    ⟨356, true, ((mkRat (111) 800))⟩,
    ⟨268, true, ((mkRat (186787) 1000000))⟩,
    ⟨168, true, ((mkRat (48713) 250000))⟩,
    ⟨578, true, ((mkRat (228611) 1000000))⟩,
    ⟨479, true, ((mkRat (43689) 250000))⟩,
    ⟨156, true, ((mkRat (101249) 1000000))⟩,
    ⟨18, true, ((mkRat (503461) 1000000))⟩,
    ⟨36, true, ((mkRat (949) 2500))⟩,
    ⟨457, false, ((mkRat (697361) 1000000))⟩,
    ⟨48, true, ((mkRat (44783) 100000))⟩,
    ⟨67, true, ((mkRat (30821) 100000))⟩,
    ⟨69, true, ((mkRat (58521) 200000))⟩,
    ⟨78, true, ((mkRat (414611) 1000000))⟩,
    ⟨89, true, ((mkRat (79701) 200000))⟩,
    ⟨128, true, ((mkRat (474639) 1000000))⟩,
    ⟨158, true, ((mkRat (389101) 1000000))⟩,
    ⟨345, true, ((mkRat (75149) 200000))⟩,
    ⟨347, true, ((mkRat (90189) 250000))⟩,
    ⟨348, true, ((mkRat (12657) 31250))⟩,
    ⟨459, true, ((mkRat (8901) 25000))⟩,
    ⟨467, true, ((mkRat (206623) 1000000))⟩,
    ⟨468, true, ((mkRat (96637) 500000))⟩,
    ⟨469, true, ((mkRat (19573) 125000))⟩,
    ⟨236, true, ((mkRat (185747) 1000000))⟩,
    ⟨359, true, ((mkRat (106207) 1000000))⟩,
    ⟨29, false, ((mkRat (326327) 500000))⟩,
    ⟨39, false, ((mkRat (57729) 125000))⟩,
    ⟨149, true, ((mkRat (28367) 250000))⟩,
    ⟨578, true, ((mkRat (229413) 1000000))⟩,
    ⟨26, false, ((mkRat (933) 1250))⟩,
    ⟨46, false, ((mkRat (390217) 1000000))⟩,
    ⟨15, true, ((mkRat (172341) 1000000))⟩,
    ⟨45, true, ((mkRat (32867) 200000))⟩,
    ⟨345, false, ((mkRat (634319) 1000000))⟩,
    ⟨169, true, ((mkRat (106233) 1000000))⟩,
    ⟨459, false, ((mkRat (139199) 250000))⟩,
    ⟨89, false, ((mkRat (646151) 1000000))⟩,
    ⟨368, false, ((mkRat (75671) 125000))⟩,
    ⟨16, true, ((mkRat (43139) 200000))⟩,
    ⟨46, true, ((mkRat (162131) 1000000))⟩,
    ⟨48, true, ((mkRat (89681) 200000))⟩,
    ⟨78, true, ((mkRat (415413) 1000000))⟩,
    ⟨123, true, ((mkRat (371747) 1000000))⟩,
    ⟨458, true, ((mkRat (189637) 500000))⟩,
    ⟨459, true, ((mkRat (356189) 1000000))⟩,
    ⟨35, true, ((mkRat (147921) 1000000))⟩,
    ⟨45, true, ((mkRat (6577) 40000))⟩,
    ⟨134, true, ((mkRat (142149) 1000000))⟩,
    ⟨46, true, ((mkRat (40539) 250000))⟩,
    ⟨567, true, ((mkRat (122699) 1000000))⟩,
    ⟨569, true, ((mkRat (53527) 500000))⟩,
    ⟨139, true, ((mkRat (51899) 500000))⟩,
    ⟨189, true, ((mkRat (29369) 125000))⟩,
    ⟨489, true, ((mkRat (219999) 1000000))⟩,
    ⟨258, true, ((mkRat (170937) 1000000))⟩,
    ⟨346, true, ((mkRat (36041) 250000))⟩,
    ⟨589, true, ((mkRat (42673) 200000))⟩,
    ⟨689, true, ((mkRat (31597) 200000))⟩,
    ⟨356, true, ((mkRat (138813) 1000000))⟩,
    ⟨168, true, ((mkRat (97647) 500000))⟩,
    ⟨479, true, ((mkRat (174913) 1000000))⟩,
    ⟨18, true, ((mkRat (503989) 1000000))⟩,
    ⟨28, true, ((mkRat (356937) 1000000))⟩,
    ⟨36, true, ((mkRat (189867) 500000))⟩,
    ⟨457, false, ((mkRat (43579) 62500))⟩,
    ⟨48, true, ((mkRat (44843) 100000))⟩,
    ⟨67, true, ((mkRat (308699) 1000000))⟩,
    ⟨69, true, ((mkRat (146527) 500000))⟩,
    ⟨89, true, ((mkRat (79873) 200000))⟩,
    ⟨138, true, ((mkRat (1727) 4000))⟩,
    ⟨345, true, ((mkRat (375977) 1000000))⟩,
    ⟨347, true, ((mkRat (360913) 1000000))⟩,
    ⟨348, true, ((mkRat (405999) 1000000))⟩,
    ⟨459, true, ((mkRat (178319) 500000))⟩,
    ⟨467, true, ((mkRat (5167) 25000))⟩,
    ⟨468, true, ((mkRat (193567) 1000000))⟩,
    ⟨469, true, ((mkRat (31333) 200000))⟩,
    ⟨236, true, ((mkRat (37211) 200000))⟩,
    ⟨359, true, ((mkRat (21243) 200000))⟩,
    ⟨29, false, ((mkRat (130423) 200000))⟩,
    ⟨39, false, ((mkRat (115243) 250000))⟩,
    ⟨149, true, ((mkRat (113589) 1000000))⟩,
    ⟨578, true, ((mkRat (229983) 1000000))⟩,
    ⟨26, false, ((mkRat (373079) 500000))⟩,
    ⟨46, false, ((mkRat (389687) 1000000))⟩,
    ⟨15, true, ((mkRat (6897) 40000))⟩,
    ⟨45, true, ((mkRat (164429) 1000000))⟩,
    ⟨345, false, ((mkRat (317081) 500000))⟩,
    ⟨169, true, ((mkRat (106291) 1000000))⟩,
    ⟨459, false, ((mkRat (8699) 15625))⟩,
    ⟨89, false, ((mkRat (80767) 125000))⟩,
    ⟨368, false, ((mkRat (605351) 1000000))⟩,
    ⟨16, true, ((mkRat (3371) 15625))⟩,
    ⟨46, true, ((mkRat (162199) 1000000))⟩,
    ⟨18, true, ((mkRat (252019) 500000))⟩,
    ⟨48, true, ((mkRat (224383) 500000))⟩,
    ⟨78, true, ((mkRat (415983) 1000000))⟩,
    ⟨123, true, ((mkRat (74411) 200000))⟩,
    ⟨458, true, ((mkRat (379567) 1000000))⟩,
    ⟨459, true, ((mkRat (356719) 1000000))⟩,
    ⟨15, true, ((mkRat (43109) 250000))⟩,
    ⟨35, true, ((mkRat (73979) 500000))⟩,
    ⟨45, true, ((mkRat (164481) 1000000))⟩,
    ⟨134, true, ((mkRat (142261) 1000000))⟩,
    ⟨46, true, ((mkRat (81107) 500000))⟩,
    ⟨567, true, ((mkRat (30749) 250000))⟩,
    ⟨569, true, ((mkRat (53663) 500000))⟩,
    ⟨489, true, ((mkRat (220583) 1000000))⟩,
    ⟨346, true, ((mkRat (36067) 250000))⟩,
    ⟨589, true, ((mkRat (106947) 500000))⟩,
    ⟨689, true, ((mkRat (39611) 250000))⟩,
    ⟨356, true, ((mkRat (34713) 250000))⟩,
    ⟨268, true, ((mkRat (94127) 500000))⟩,
    ⟨168, true, ((mkRat (4889) 25000))⟩,
    ⟨479, true, ((mkRat (5469) 31250))⟩,
    ⟨156, true, ((mkRat (20273) 200000))⟩,
    ⟨18, true, ((mkRat (31519) 62500))⟩,
    ⟨36, true, ((mkRat (37981) 100000))⟩,
    ⟨48, true, ((mkRat (448781) 1000000))⟩,
    ⟨67, true, ((mkRat (77249) 250000))⟩,
    ⟨69, true, ((mkRat (146663) 500000))⟩,
    ⟨89, true, ((mkRat (199947) 500000))⟩,
    ⟨128, true, ((mkRat (238407) 500000))⟩,
    ⟨158, true, ((mkRat (15597) 40000))⟩,
    ⟨159, true, ((mkRat (157491) 500000))⟩,
    ⟨345, true, ((mkRat (9403) 25000))⟩,
    ⟨347, true, ((mkRat (22563) 62500))⟩,
    ⟨348, true, ((mkRat (406583) 1000000))⟩,
    ⟨459, true, ((mkRat (356991) 1000000))⟩,
    ⟨467, true, ((mkRat (103357) 500000))⟩,
    ⟨468, true, ((mkRat (193741) 1000000))⟩,
    ⟨469, true, ((mkRat (19589) 125000))⟩,
    ⟨235, true, ((mkRat (122563) 1000000))⟩,
    ⟨359, true, ((mkRat (106219) 1000000))⟩,
    ⟨39, false, ((mkRat (460443) 1000000))⟩,
    ⟨578, true, ((mkRat (230361) 1000000))⟩,
    ⟨46, false, ((mkRat (48671) 125000))⟩,
    ⟨15, true, ((mkRat (86237) 500000))⟩,
    ⟨45, true, ((mkRat (164483) 1000000))⟩,
    ⟨345, false, ((mkRat (63407) 100000))⟩,
    ⟨459, false, ((mkRat (556701) 1000000))⟩,
    ⟨89, false, ((mkRat (646127) 1000000))⟩,
    ⟨16, true, ((mkRat (53943) 250000))⟩,
    ⟨46, true, ((mkRat (81119) 500000))⟩,
    ⟨18, true, ((mkRat (126083) 250000))⟩,
    ⟨48, true, ((mkRat (448979) 1000000))⟩,
    ⟨78, true, ((mkRat (416361) 1000000))⟩,
    ⟨458, true, ((mkRat (379741) 1000000))⟩,
    ⟨459, true, ((mkRat (178519) 500000))⟩,
    ⟨15, true, ((mkRat (172481) 1000000))⟩,
    ⟨35, true, ((mkRat (7399) 50000))⟩,
    ⟨45, true, ((mkRat (82257) 500000))⟩,
    ⟨134, true, ((mkRat (17791) 125000))⟩,
    ⟨46, true, ((mkRat (162247) 1000000))⟩,
    ⟨567, true, ((mkRat (15397) 125000))⟩,
    ⟨569, true, ((mkRat (10749) 100000))⟩,
    ⟨489, true, ((mkRat (13809) 62500))⟩,
    ⟨258, true, ((mkRat (171363) 1000000))⟩,
    ⟨346, true, ((mkRat (144331) 1000000))⟩,
    ⟨589, true, ((mkRat (214227) 1000000))⟩,
    ⟨689, true, ((mkRat (158729) 1000000))⟩,
    ⟨356, true, ((mkRat (1111) 8000))⟩,
    ⟨167, true, ((mkRat (179803) 1000000))⟩,
    ⟨245, true, ((mkRat (51287) 500000))⟩,
    ⟨479, true, ((mkRat (35013) 200000))⟩,
    ⟨12, true, ((mkRat (358481) 1000000))⟩,
    ⟨17, true, ((mkRat (704571) 1000000))⟩,
    ⟨24, true, ((mkRat (45011) 125000))⟩,
    ⟨28, true, ((mkRat (357363) 1000000))⟩,
    ⟨36, true, ((mkRat (75971) 200000))⟩,
    ⟨48, true, ((mkRat (112247) 250000))⟩,
    ⟨67, true, ((mkRat (38647) 125000))⟩,
    ⟨347, true, ((mkRat (72213) 200000))⟩,
    ⟨348, true, ((mkRat (12717) 31250))⟩,
    ⟨358, true, ((mkRat (206723) 500000))⟩,
    ⟨368, true, ((mkRat (344729) 1000000))⟩,
    ⟨459, true, ((mkRat (178601) 500000))⟩,
    ⟨468, true, ((mkRat (193847) 1000000))⟩,
    ⟨45, false, ((mkRat (97301) 250000))⟩]
theorem bittt_node_rpmpmmpmpmmmmStage0Records_eq : bittt_node_rpmpmmpmpmmmmStage0Records = bittt_node_rpmpmmpmpmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmStage0Area0_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area1_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area2_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area3_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area4_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area5_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area6_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area7_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area8_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area9_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area10_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area11_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area12_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area13_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area14_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area15_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area16_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area17_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area18_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area19_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area20_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area21_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area22_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area23_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area24_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area25_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area26_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area27_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area28_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area29_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area30_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area31_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area32_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area33_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area34_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area35_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area36_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area37_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area38_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area39_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area40_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area41_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area42_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area43_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area44_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area45_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area46_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Area_checked :
    bittt_node_rpmpmmpmpmmmmStage0.area.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12)] bittt_node_rpmpmmpmpmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage0Area0_checked, bittt_node_rpmpmmpmpmmmmStage0Area1_checked, bittt_node_rpmpmmpmpmmmmStage0Area2_checked, bittt_node_rpmpmmpmpmmmmStage0Area3_checked, bittt_node_rpmpmmpmpmmmmStage0Area4_checked, bittt_node_rpmpmmpmpmmmmStage0Area5_checked, bittt_node_rpmpmmpmpmmmmStage0Area6_checked, bittt_node_rpmpmmpmpmmmmStage0Area7_checked, bittt_node_rpmpmmpmpmmmmStage0Area8_checked, bittt_node_rpmpmmpmpmmmmStage0Area9_checked, bittt_node_rpmpmmpmpmmmmStage0Area10_checked, bittt_node_rpmpmmpmpmmmmStage0Area11_checked, bittt_node_rpmpmmpmpmmmmStage0Area12_checked, bittt_node_rpmpmmpmpmmmmStage0Area13_checked, bittt_node_rpmpmmpmpmmmmStage0Area14_checked, bittt_node_rpmpmmpmpmmmmStage0Area15_checked, bittt_node_rpmpmmpmpmmmmStage0Area16_checked, bittt_node_rpmpmmpmpmmmmStage0Area17_checked, bittt_node_rpmpmmpmpmmmmStage0Area18_checked, bittt_node_rpmpmmpmpmmmmStage0Area19_checked, bittt_node_rpmpmmpmpmmmmStage0Area20_checked, bittt_node_rpmpmmpmpmmmmStage0Area21_checked, bittt_node_rpmpmmpmpmmmmStage0Area22_checked, bittt_node_rpmpmmpmpmmmmStage0Area23_checked, bittt_node_rpmpmmpmpmmmmStage0Area24_checked, bittt_node_rpmpmmpmpmmmmStage0Area25_checked, bittt_node_rpmpmmpmpmmmmStage0Area26_checked, bittt_node_rpmpmmpmpmmmmStage0Area27_checked, bittt_node_rpmpmmpmpmmmmStage0Area28_checked, bittt_node_rpmpmmpmpmmmmStage0Area29_checked, bittt_node_rpmpmmpmpmmmmStage0Area30_checked, bittt_node_rpmpmmpmpmmmmStage0Area31_checked, bittt_node_rpmpmmpmpmmmmStage0Area32_checked, bittt_node_rpmpmmpmpmmmmStage0Area33_checked, bittt_node_rpmpmmpmpmmmmStage0Area34_checked, bittt_node_rpmpmmpmpmmmmStage0Area35_checked, bittt_node_rpmpmmpmpmmmmStage0Area36_checked, bittt_node_rpmpmmpmpmmmmStage0Area37_checked, bittt_node_rpmpmmpmpmmmmStage0Area38_checked, bittt_node_rpmpmmpmpmmmmStage0Area39_checked, bittt_node_rpmpmmpmpmmmmStage0Area40_checked, bittt_node_rpmpmmpmpmmmmStage0Area41_checked, bittt_node_rpmpmmpmpmmmmStage0Area42_checked, bittt_node_rpmpmmpmpmmmmStage0Area43_checked, bittt_node_rpmpmmpmpmmmmStage0Area44_checked, bittt_node_rpmpmmpmpmmmmStage0Area45_checked, bittt_node_rpmpmmpmpmmmmStage0Area46_checked]

theorem bittt_node_rpmpmmpmpmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Factors_checked : bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage0Factors0_checked, bittt_node_rpmpmmpmpmmmmStage0Factors1_checked, bittt_node_rpmpmmpmpmmmmStage0Factors2_checked]

def bittt_node_rpmpmmpmpmmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox1 : Box := [((mkRat (704571) 1000000), 1), ((mkRat (45011) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (128873) 200000)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (24361) 50000), (mkRat (11027) 12500)), ((mkRat (501761) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0CutData1 = some bittt_node_rpmpmmpmpmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox2 : Box := [((mkRat (704571) 1000000), 1), ((mkRat (45011) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (11441) 62500), (mkRat (1297) 2500)), ((mkRat (217793) 1000000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (902521) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (557831) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (364491) 500000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox1 bittt_node_rpmpmmpmpmmmmStage0CutData2 = some bittt_node_rpmpmmpmpmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox3 : Box := [((mkRat (78671) 100000), 1), ((mkRat (45011) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (3697) 20000), (mkRat (600253) 1000000)), ((mkRat (183777) 1000000), (mkRat (1297) 2500)), ((mkRat (29307) 125000), (mkRat (611663) 1000000)), ((mkRat (397787) 1000000), (mkRat (754361) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (557831) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox2 bittt_node_rpmpmmpmpmmmmStage0CutData3 = some bittt_node_rpmpmmpmpmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox4 : Box := [((mkRat (78671) 100000), 1), ((mkRat (45011) 125000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (48879) 250000), (mkRat (532367) 1000000)), ((mkRat (183777) 1000000), (mkRat (1297) 2500)), ((mkRat (29307) 125000), (mkRat (579821) 1000000)), ((mkRat (401659) 1000000), (mkRat (754361) 1000000)), ((mkRat (739311) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (557831) 1000000), (mkRat (441077) 500000)), ((mkRat (740663) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox3 bittt_node_rpmpmmpmpmmmmStage0CutData4 = some bittt_node_rpmpmmpmpmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox5 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (48879) 250000), (mkRat (532367) 1000000)), ((mkRat (183777) 1000000), (mkRat (1297) 2500)), ((mkRat (29307) 125000), (mkRat (579821) 1000000)), ((mkRat (212157) 500000), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (558241) 1000000), (mkRat (441077) 500000)), ((mkRat (372939) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox4 bittt_node_rpmpmmpmpmmmmStage0CutData5 = some bittt_node_rpmpmmpmpmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox6 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (39703) 200000), (mkRat (265843) 500000)), ((mkRat (37803) 200000), (mkRat (1297) 2500)), ((mkRat (237791) 1000000), (mkRat (576877) 1000000)), ((mkRat (212157) 500000), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (558241) 1000000), (mkRat (441077) 500000)), ((mkRat (372939) 500000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox5 bittt_node_rpmpmmpmpmmmmStage0CutData6 = some bittt_node_rpmpmmpmpmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmpmmmmStage0CutBox7 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (39703) 200000), (mkRat (265843) 500000)), ((mkRat (23811) 125000), (mkRat (1297) 2500)), ((mkRat (119817) 500000), (mkRat (576877) 1000000)), ((mkRat (13311) 31250), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (280623) 500000), (mkRat (441077) 500000)), ((mkRat (186479) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox6 bittt_node_rpmpmmpmpmmmmStage0CutData7 = some bittt_node_rpmpmmpmpmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates.drop 35).take 4
def bittt_node_rpmpmmpmpmmmmStage0CutBox8 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19991) 100000), (mkRat (106299) 200000)), ((mkRat (23811) 125000), (mkRat (1297) 2500)), ((mkRat (119817) 500000), (mkRat (72083) 125000)), ((mkRat (426857) 1000000), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (280623) 500000), (mkRat (441077) 500000)), ((mkRat (186479) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0CutBox7 bittt_node_rpmpmmpmpmmmmStage0CutData8 = some bittt_node_rpmpmmpmpmmmmStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates = some bittt_node_rpmpmmpmpmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmmStage0CutData1 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData2 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData3 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData4 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData5 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData6 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData7 ++ (bittt_node_rpmpmmpmpmmmmStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmmStage0CutBox8 = bittt_node_rpmpmmpmpmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0Input updates = some bittt_node_rpmpmmpmpmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage0Cut7_checked (bittt_node_rpmpmmpmpmmmmStage0Cut8_checked)))))))))

theorem bittt_node_rpmpmmpmpmmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpmpmmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input bittt_node_rpmpmmpmpmmmmStage0Facts6 bittt_node_rpmpmmpmpmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmmStage0Factors_checked bittt_node_rpmpmmpmpmmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpmpmmmmStage0_checked : bittt_node_rpmpmmpmpmmmmStage0.check .bittt bittt_node_rpmpmmpmpmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmmStage0Signs_checked bittt_node_rpmpmmpmpmmmmStage0Area_checked (bittt_node_rpmpmmpmpmmmmStage0Records_eq ▸ bittt_node_rpmpmmpmpmmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpmpmmmmStage1Input : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19991) 100000), (mkRat (106299) 200000)), ((mkRat (23811) 125000), (mkRat (1297) 2500)), ((mkRat (119817) 500000), (mkRat (72083) 125000)), ((mkRat (426857) 1000000), (mkRat (754361) 1000000)), ((mkRat (739671) 1000000), 1), ((mkRat (491087) 1000000), (mkRat (11027) 12500)), ((mkRat (280623) 500000), (mkRat (441077) 500000)), ((mkRat (186479) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]

def bittt_node_rpmpmmpmpmmmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))

def bittt_node_rpmpmmpmpmmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpmpmmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts0
theorem bittt_node_rpmpmmpmpmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts0 bittt_node_rpmpmmpmpmmmmStage1SignData1 = some bittt_node_rpmpmmpmpmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpmpmmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts1
theorem bittt_node_rpmpmmpmpmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts1 bittt_node_rpmpmmpmpmmmmStage1SignData2 = some bittt_node_rpmpmmpmpmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpmpmmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts2
theorem bittt_node_rpmpmmpmpmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts2 bittt_node_rpmpmmpmpmmmmStage1SignData3 = some bittt_node_rpmpmmpmpmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpmpmmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts3
theorem bittt_node_rpmpmmpmpmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts3 bittt_node_rpmpmmpmpmmmmStage1SignData4 = some bittt_node_rpmpmmpmpmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpmpmmmmStage1Facts5 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts4
theorem bittt_node_rpmpmmpmpmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts4 bittt_node_rpmpmmpmpmmmmStage1SignData5 = some bittt_node_rpmpmmpmpmmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpmpmmmmStage1.signs.drop 40).take 3
def bittt_node_rpmpmmpmpmmmmStage1Facts6 : List SFact := bittt_node_rpmpmmpmpmmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmpmmmmStage1Facts5
theorem bittt_node_rpmpmmpmpmmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts5 bittt_node_rpmpmmpmpmmmmStage1SignData6 = some bittt_node_rpmpmmpmpmmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts0 bittt_node_rpmpmmpmpmmmmStage1.signs = some bittt_node_rpmpmmpmpmmmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpmpmmmmStage1SignData1 ++ (bittt_node_rpmpmmpmpmmmmStage1SignData2 ++ (bittt_node_rpmpmmpmpmmmmStage1SignData3 ++ (bittt_node_rpmpmmpmpmmmmStage1SignData4 ++ (bittt_node_rpmpmmpmpmmmmStage1SignData5 ++ (bittt_node_rpmpmmpmpmmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmpmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts0 steps = some bittt_node_rpmpmmpmpmmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmpmmmmStage1Signs5_checked (bittt_node_rpmpmmpmpmmmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.area.seeds (72,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Seeds_checked : bittt_node_rpmpmmpmpmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage1Seeds0_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds1_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds2_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds3_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds4_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds5_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds6_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds7_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds8_checked, bittt_node_rpmpmmpmpmmmmStage1Seeds9_checked]

def bittt_node_rpmpmmpmpmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (78671) 100000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (1572711961) 10000000000))⟩,
    ⟨16, true, ((mkRat (9426123207) 50000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (22076892033) 50000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨26, false, ((mkRat (754361) 1000000))⟩,
    ⟨28, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨38, false, ((mkRat (473902061) 500000000))⟩,
    ⟨47, false, ((mkRat (954328909) 1000000000))⟩,
    ⟨48, false, ((mkRat (203195953) 250000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨78, false, ((mkRat (362189692799) 500000000000))⟩,
    ⟨89, false, ((mkRat (353135083637) 500000000000))⟩,
    ⟨135, false, ((mkRat (15646884109) 22675000000))⟩,
    ⟨138, false, ((mkRat (41262452567) 50000000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (1578497561) 2500000000))⟩,
    ⟨458, false, ((mkRat (39926852053) 62500000000))⟩,
    ⟨39, false, ((mkRat (115161) 200000))⟩,
    ⟨36, true, ((mkRat (35531) 125000))⟩,
    ⟨35, true, ((mkRat (124919) 1000000))⟩,
    ⟨45, true, ((mkRat (64061) 500000))⟩,
    ⟨134, true, ((mkRat (112351) 1000000))⟩,
    ⟨138, true, ((mkRat (150029) 500000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (25563) 200000))⟩,
    ⟨178, true, ((mkRat (94819) 1000000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨489, true, ((mkRat (4911) 31250))⟩,
    ⟨346, true, ((mkRat (126149) 1000000))⟩,
    ⟨356, true, ((mkRat (62883) 500000))⟩,
    ⟨346, true, ((mkRat (67287) 500000))⟩,
    ⟨46, true, ((mkRat (3513) 25000))⟩,
    ⟨578, true, ((mkRat (131693) 1000000))⟩,
    ⟨167, true, ((mkRat (28867) 200000))⟩,
    ⟨169, true, ((mkRat (12683) 125000))⟩,
    ⟨479, true, ((mkRat (10223) 62500))⟩,
    ⟨189, true, ((mkRat (170497) 1000000))⟩,
    ⟨468, true, ((mkRat (104979) 1000000))⟩,
    ⟨156, true, ((mkRat (97591) 1000000))⟩,
    ⟨589, true, ((mkRat (63861) 500000))⟩,
    ⟨689, true, ((mkRat (3833) 40000))⟩,
    ⟨36, true, ((mkRat (68737) 200000))⟩,
    ⟨37, true, ((mkRat (192531) 500000))⟩,
    ⟨89, false, ((mkRat (655743) 1000000))⟩,
    ⟨48, true, ((mkRat (338499) 1000000))⟩,
    ⟨78, true, ((mkRat (317693) 1000000))⟩,
    ⟨89, true, ((mkRat (156861) 500000))⟩,
    ⟨157, true, ((mkRat (167463) 500000))⟩,
    ⟨345, true, ((mkRat (17667) 50000))⟩,
    ⟨347, true, ((mkRat (5462) 15625))⟩,
    ⟨348, true, ((mkRat (21447) 62500))⟩,
    ⟨368, true, ((mkRat (11273) 40000))⟩,
    ⟨458, true, ((mkRat (290979) 1000000))⟩,
    ⟨467, true, ((mkRat (197261) 1000000))⟩,
    ⟨468, true, ((mkRat (16299) 100000))⟩,
    ⟨469, true, ((mkRat (148893) 1000000))⟩,
    ⟨35, true, ((mkRat (133723) 1000000))⟩,
    ⟨359, true, ((mkRat (4243) 40000))⟩,
    ⟨578, true, ((mkRat (34617) 200000))⟩,
    ⟨39, false, ((mkRat (541083) 1000000))⟩,
    ⟨149, true, ((mkRat (104523) 1000000))⟩,
    ⟨678, true, ((mkRat (6611) 50000))⟩,
    ⟨345, false, ((mkRat (129573) 200000))⟩,
    ⟨358, false, ((mkRat (43281) 62500))⟩,
    ⟨457, false, ((mkRat (139469) 200000))⟩,
    ⟨15, true, ((mkRat (80523) 500000))⟩,
    ⟨45, true, ((mkRat (2288) 15625))⟩,
    ⟨19, false, ((mkRat (873403) 1000000))⟩,
    ⟨368, false, ((mkRat (76023) 125000))⟩,
    ⟨49, false, ((mkRat (419671) 500000))⟩,
    ⟨489, true, ((mkRat (79503) 500000))⟩,
    ⟨689, true, ((mkRat (127401) 1000000))⟩,
    ⟨459, false, ((mkRat (22379) 40000))⟩,
    ⟨89, false, ((mkRat (321859) 500000))⟩,
    ⟨368, false, ((mkRat (601323) 1000000))⟩,
    ⟨679, true, ((mkRat (103273) 1000000))⟩,
    ⟨16, true, ((mkRat (211011) 1000000))⟩,
    ⟨46, true, ((mkRat (154331) 1000000))⟩,
    ⟨48, true, ((mkRat (410321) 1000000))⟩,
    ⟨46, false, ((mkRat (411449) 1000000))⟩,
    ⟨78, true, ((mkRat (71817) 200000))⟩,
    ⟨348, true, ((mkRat (172503) 500000))⟩,
    ⟨357, true, ((mkRat (11683) 40000))⟩,
    ⟨367, true, ((mkRat (289273) 1000000))⟩,
    ⟨458, true, ((mkRat (34899) 100000))⟩,
    ⟨459, true, ((mkRat (334893) 1000000))⟩,
    ⟨35, true, ((mkRat (140753) 1000000))⟩,
    ⟨45, true, ((mkRat (19943) 125000))⟩,
    ⟨134, true, ((mkRat (135367) 1000000))⟩,
    ⟨46, true, ((mkRat (157821) 1000000))⟩,
    ⟨569, true, ((mkRat (24179) 250000))⟩,
    ⟨489, true, ((mkRat (43301) 250000))⟩,
    ⟨346, true, ((mkRat (3453) 25000))⟩,
    ⟨589, true, ((mkRat (88449) 500000))⟩,
    ⟨356, true, ((mkRat (67821) 500000))⟩,
    ⟨567, true, ((mkRat (6777) 62500))⟩,
    ⟨346, true, ((mkRat (69167) 500000))⟩,
    ⟨168, true, ((mkRat (177033) 1000000))⟩,
    ⟨578, true, ((mkRat (24143) 125000))⟩,
    ⟨479, true, ((mkRat (34009) 200000))⟩,
    ⟨689, true, ((mkRat (64303) 500000))⟩,
    ⟨18, true, ((mkRat (120261) 250000))⟩,
    ⟨36, true, ((mkRat (73879) 200000))⟩,
    ⟨48, true, ((mkRat (413811) 1000000))⟩,
    ⟨67, true, ((mkRat (9201) 31250))⟩,
    ⟨69, true, ((mkRat (70679) 250000))⟩,
    ⟨78, true, ((mkRat (47393) 125000))⟩,
    ⟨89, true, ((mkRat (181449) 500000))⟩,
    ⟨345, true, ((mkRat (5734) 15625))⟩,
    ⟨347, true, ((mkRat (71209) 200000))⟩,
    ⟨348, true, ((mkRat (89801) 250000))⟩,
    ⟨368, true, ((mkRat (157303) 500000))⟩,
    ⟨459, true, ((mkRat (338609) 1000000))⟩,
    ⟨467, true, ((mkRat (102199) 500000))⟩,
    ⟨468, true, ((mkRat (179007) 1000000))⟩,
    ⟨469, true, ((mkRat (153149) 1000000))⟩,
    ⟨39, false, ((mkRat (491907) 1000000))⟩,
    ⟨149, true, ((mkRat (109221) 1000000))⟩,
    ⟨489, true, ((mkRat (22267) 125000))⟩,
    ⟨578, true, ((mkRat (52109) 250000))⟩,
    ⟨46, false, ((mkRat (403477) 1000000))⟩,
    ⟨678, true, ((mkRat (14521) 100000))⟩,
    ⟨15, true, ((mkRat (84881) 500000))⟩,
    ⟨45, true, ((mkRat (160049) 1000000))⟩,
    ⟨345, false, ((mkRat (639573) 1000000))⟩,
    ⟨689, true, ((mkRat (33603) 250000))⟩,
    ⟨459, false, ((mkRat (553567) 1000000))⟩,
    ⟨89, false, ((mkRat (640249) 1000000))⟩,
    ⟨368, false, ((mkRat (120217) 200000))⟩,
    ⟨16, true, ((mkRat (43041) 200000))⟩,
    ⟨46, true, ((mkRat (160871) 1000000))⟩,
    ⟨48, true, ((mkRat (216439) 500000))⟩,
    ⟨78, true, ((mkRat (98609) 250000))⟩,
    ⟨348, true, ((mkRat (45517) 125000))⟩,
    ⟨458, true, ((mkRat (365007) 1000000))⟩,
    ⟨459, true, ((mkRat (68573) 200000))⟩,
    ⟨35, true, ((mkRat (146247) 1000000))⟩,
    ⟨45, true, ((mkRat (32737) 200000))⟩,
    ⟨134, true, ((mkRat (34389) 250000))⟩,
    ⟨46, true, ((mkRat (161877) 1000000))⟩,
    ⟨567, true, ((mkRat (57489) 500000))⟩,
    ⟨569, true, ((mkRat (20093) 200000))⟩,
    ⟨489, true, ((mkRat (199817) 1000000))⟩,
    ⟨346, true, ((mkRat (140853) 1000000))⟩,
    ⟨589, true, ((mkRat (12297) 62500))⟩,
    ⟨689, true, ((mkRat (14239) 100000))⟩,
    ⟨356, true, ((mkRat (27503) 200000))⟩,
    ⟨168, true, ((mkRat (184761) 1000000))⟩,
    ⟨578, true, ((mkRat (53393) 250000))⟩,
    ⟨479, true, ((mkRat (85961) 500000))⟩,
    ⟨18, true, ((mkRat (246483) 500000))⟩,
    ⟨36, true, ((mkRat (188381) 500000))⟩,
    ⟨48, true, ((mkRat (108471) 250000))⟩,
    ⟨67, true, ((mkRat (150489) 500000))⟩,
    ⟨69, true, ((mkRat (57293) 200000))⟩,
    ⟨78, true, ((mkRat (99893) 250000))⟩,
    ⟨89, true, ((mkRat (11961) 31250))⟩,
    ⟨345, true, ((mkRat (46421) 125000))⟩,
    ⟨347, true, ((mkRat (178961) 500000))⟩,
    ⟨348, true, ((mkRat (385817) 1000000))⟩,
    ⟨459, true, ((mkRat (173307) 500000))⟩,
    ⟨467, true, ((mkRat (41181) 200000))⟩,
    ⟨468, true, ((mkRat (187717) 1000000))⟩,
    ⟨469, true, ((mkRat (38751) 250000))⟩,
    ⟨29, false, ((mkRat (660559) 1000000))⟩,
    ⟨39, false, ((mkRat (472053) 1000000))⟩,
    ⟨149, true, ((mkRat (110993) 1000000))⟩,
    ⟨578, true, ((mkRat (219601) 1000000))⟩,
    ⟨26, false, ((mkRat (374931) 500000))⟩,
    ⟨46, false, ((mkRat (397873) 1000000))⟩,
    ⟨15, true, ((mkRat (172413) 1000000))⟩,
    ⟨45, true, ((mkRat (163831) 1000000))⟩,
    ⟨345, false, ((mkRat (633801) 1000000))⟩,
    ⟨459, false, ((mkRat (551609) 1000000))⟩,
    ⟨89, false, ((mkRat (640127) 1000000))⟩,
    ⟨368, false, ((mkRat (300517) 500000))⟩,
    ⟨16, true, ((mkRat (108321) 500000))⟩,
    ⟨46, true, ((mkRat (163043) 1000000))⟩,
    ⟨48, true, ((mkRat (5547) 12500))⟩,
    ⟨78, true, ((mkRat (405601) 1000000))⟩,
    ⟨458, true, ((mkRat (373717) 1000000))⟩,
    ⟨459, true, ((mkRat (348469) 1000000))⟩,
    ⟨35, true, ((mkRat (147773) 1000000))⟩,
    ⟨45, true, ((mkRat (165297) 1000000))⟩,
    ⟨134, true, ((mkRat (140037) 1000000))⟩,
    ⟨46, true, ((mkRat (32691) 200000))⟩,
    ⟨567, true, ((mkRat (1481) 12500))⟩,
    ⟨569, true, ((mkRat (10319) 100000))⟩,
    ⟨489, true, ((mkRat (53033) 250000))⟩,
    ⟨346, true, ((mkRat (57) 400))⟩,
    ⟨589, true, ((mkRat (102597) 500000))⟩,
    ⟨689, true, ((mkRat (75537) 500000))⟩,
    ⟨356, true, ((mkRat (69103) 500000))⟩,
    ⟨168, true, ((mkRat (23881) 125000))⟩,
    ⟨578, true, ((mkRat (13857) 62500))⟩,
    ⟨479, true, ((mkRat (174049) 1000000))⟩,
    ⟨18, true, ((mkRat (50069) 100000))⟩,
    ⟨36, true, ((mkRat (378979) 1000000))⟩,
    ⟨457, false, ((mkRat (21751) 31250))⟩,
    ⟨48, true, ((mkRat (111043) 250000))⟩,
    ⟨67, true, ((mkRat (1903) 6250))⟩,
    ⟨69, true, ((mkRat (28919) 100000))⟩,
    ⟨78, true, ((mkRat (12741) 31250))⟩,
    ⟨89, true, ((mkRat (195597) 500000))⟩,
    ⟨345, true, ((mkRat (186853) 500000))⟩,
    ⟨347, true, ((mkRat (360049) 1000000))⟩,
    ⟨348, true, ((mkRat (99533) 250000))⟩,
    ⟨459, true, ((mkRat (175597) 500000))⟩,
    ⟨467, true, ((mkRat (206747) 1000000))⟩,
    ⟨468, true, ((mkRat (191763) 1000000))⟩,
    ⟨469, true, ((mkRat (155711) 1000000))⟩,
    ⟨359, true, ((mkRat (53077) 500000))⟩,
    ⟨29, false, ((mkRat (163809) 250000))⟩,
    ⟨39, false, ((mkRat (463611) 1000000))⟩,
    ⟨149, true, ((mkRat (112413) 1000000))⟩,
    ⟨578, true, ((mkRat (5617) 25000))⟩,
    ⟨26, false, ((mkRat (149469) 200000))⟩,
    ⟨46, false, ((mkRat (394441) 1000000))⟩,
    ⟨15, true, ((mkRat (2712) 15625))⟩,
    ⟨45, true, ((mkRat (165357) 1000000))⟩,
    ⟨345, false, ((mkRat (78993) 125000))⟩,
    ⟨459, false, ((mkRat (550997) 1000000))⟩,
    ⟨89, false, ((mkRat (640101) 1000000))⟩,
    ⟨368, false, ((mkRat (60079) 100000))⟩,
    ⟨16, true, ((mkRat (27151) 125000))⟩,
    ⟨46, true, ((mkRat (81933) 500000))⟩,
    ⟨48, true, ((mkRat (448629) 1000000))⟩,
    ⟨78, true, ((mkRat (10267) 25000))⟩,
    ⟨458, true, ((mkRat (377763) 1000000))⟩,
    ⟨459, true, ((mkRat (351901) 1000000))⟩,
    ⟨35, true, ((mkRat (148389) 1000000))⟩,
    ⟨45, true, ((mkRat (41503) 250000))⟩,
    ⟨134, true, ((mkRat (70723) 500000))⟩,
    ⟨46, true, ((mkRat (164051) 1000000))⟩,
    ⟨567, true, ((mkRat (24107) 200000))⟩,
    ⟨569, true, ((mkRat (104897) 1000000))⟩,
    ⟨489, true, ((mkRat (217689) 1000000))⟩,
    ⟨346, true, ((mkRat (7171) 50000))⟩,
    ⟨589, true, ((mkRat (104731) 500000))⟩,
    ⟨689, true, ((mkRat (155149) 1000000))⟩,
    ⟨356, true, ((mkRat (69289) 500000))⟩,
    ⟨168, true, ((mkRat (194423) 1000000))⟩,
    ⟨578, true, ((mkRat (112969) 500000))⟩,
    ⟨479, true, ((mkRat (87629) 500000))⟩,
    ⟨18, true, ((mkRat (504631) 1000000))⟩,
    ⟨36, true, ((mkRat (379967) 1000000))⟩,
    ⟨457, false, ((mkRat (695317) 1000000))⟩,
    ⟨48, true, ((mkRat (224407) 500000))⟩,
    ⟨67, true, ((mkRat (61307) 200000))⟩,
    ⟨69, true, ((mkRat (290897) 1000000))⟩,
    ⟨78, true, ((mkRat (205969) 500000))⟩,
    ⟨89, true, ((mkRat (197731) 500000))⟩,
    ⟨345, true, ((mkRat (187499) 500000))⟩,
    ⟨347, true, ((mkRat (180629) 500000))⟩,
    ⟨348, true, ((mkRat (403689) 1000000))⟩,
    ⟨459, true, ((mkRat (44201) 125000))⟩,
    ⟨467, true, ((mkRat (5179) 25000))⟩,
    ⟨468, true, ((mkRat (96787) 500000))⟩,
    ⟨469, true, ((mkRat (156269) 1000000))⟩,
    ⟨359, true, ((mkRat (53099) 500000))⟩,
    ⟨29, false, ((mkRat (130509) 200000))⟩,
    ⟨39, false, ((mkRat (459343) 1000000))⟩,
    ⟨149, true, ((mkRat (113213) 1000000))⟩,
    ⟨578, true, ((mkRat (113683) 500000))⟩,
    ⟨26, false, ((mkRat (745909) 1000000))⟩,
    ⟨46, false, ((mkRat (24511) 62500))⟩,
    ⟨15, true, ((mkRat (43537) 250000))⟩,
    ⟨45, true, ((mkRat (83019) 500000))⟩,
    ⟨345, false, ((mkRat (315561) 500000))⟩,
    ⟨459, false, ((mkRat (275353) 500000))⟩,
    ⟨89, false, ((mkRat (79997) 125000))⟩,
    ⟨368, false, ((mkRat (300329) 500000))⟩,
    ⟨16, true, ((mkRat (2719) 12500))⟩,
    ⟨46, true, ((mkRat (164313) 1000000))⟩,
    ⟨48, true, ((mkRat (450887) 1000000))⟩,
    ⟨78, true, ((mkRat (206683) 500000))⟩,
    ⟨458, true, ((mkRat (189787) 500000))⟩,
    ⟨459, true, ((mkRat (177083) 500000))⟩,
    ⟨35, true, ((mkRat (148663) 1000000))⟩,
    ⟨45, true, ((mkRat (41593) 250000))⟩,
    ⟨134, true, ((mkRat (71041) 500000))⟩,
    ⟨46, true, ((mkRat (20551) 125000))⟩,
    ⟨567, true, ((mkRat (15227) 125000))⟩,
    ⟨569, true, ((mkRat (2651) 25000))⟩,
    ⟨489, true, ((mkRat (8823) 40000))⟩,
    ⟨346, true, ((mkRat (28781) 200000))⟩,
    ⟨589, true, ((mkRat (211891) 1000000))⟩,
    ⟨689, true, ((mkRat (157401) 1000000))⟩,
    ⟨356, true, ((mkRat (69391) 500000))⟩,
    ⟨168, true, ((mkRat (195979) 1000000))⟩,
    ⟨578, true, ((mkRat (57031) 250000))⟩,
    ⟨479, true, ((mkRat (175803) 1000000))⟩,
    ⟨18, true, ((mkRat (506499) 1000000))⟩,
    ⟨36, true, ((mkRat (76089) 200000))⟩,
    ⟨457, false, ((mkRat (694957) 1000000))⟩,
    ⟨48, true, ((mkRat (225491) 500000))⟩,
    ⟨67, true, ((mkRat (38477) 125000))⟩,
    ⟨69, true, ((mkRat (7301) 25000))⟩,
    ⟨78, true, ((mkRat (103531) 250000))⟩,
    ⟨89, true, ((mkRat (397891) 1000000))⟩,
    ⟨345, true, ((mkRat (375687) 1000000))⟩,
    ⟨347, true, ((mkRat (361803) 1000000))⟩,
    ⟨348, true, ((mkRat (16263) 40000))⟩,
    ⟨459, true, ((mkRat (355309) 1000000))⟩,
    ⟨467, true, ((mkRat (207363) 1000000))⟩,
    ⟨468, true, ((mkRat (194501) 1000000))⟩,
    ⟨469, true, ((mkRat (78291) 500000))⟩,
    ⟨359, true, ((mkRat (106223) 1000000))⟩,
    ⟨29, false, ((mkRat (325507) 500000))⟩,
    ⟨39, false, ((mkRat (228457) 500000))⟩,
    ⟨149, true, ((mkRat (28401) 250000))⟩,
    ⟨578, true, ((mkRat (228937) 1000000))⟩,
    ⟨26, false, ((mkRat (745089) 1000000))⟩,
    ⟨46, false, ((mkRat (1221) 3125))⟩,
    ⟨15, true, ((mkRat (87227) 500000))⟩,
    ⟨45, true, ((mkRat (83193) 500000))⟩,
    ⟨345, false, ((mkRat (78829) 125000))⟩,
    ⟨459, false, ((mkRat (550529) 1000000))⟩,
    ⟨89, false, ((mkRat (159977) 250000))⟩,
    ⟨368, false, ((mkRat (600591) 1000000))⟩,
    ⟨16, true, ((mkRat (217693) 1000000))⟩,
    ⟨46, true, ((mkRat (2057) 12500))⟩,
    ⟨48, true, ((mkRat (452061) 1000000))⟩,
    ⟨78, true, ((mkRat (414937) 1000000))⟩,
    ⟨458, true, ((mkRat (380501) 1000000))⟩,
    ⟨459, true, ((mkRat (177811) 500000))⟩,
    ⟨35, true, ((mkRat (37201) 250000))⟩,
    ⟨45, true, ((mkRat (1041) 6250))⟩,
    ⟨134, true, ((mkRat (35603) 250000))⟩,
    ⟨46, true, ((mkRat (164609) 1000000))⟩,
    ⟨567, true, ((mkRat (122623) 1000000))⟩,
    ⟨569, true, ((mkRat (106781) 1000000))⟩,
    ⟨489, true, ((mkRat (111121) 500000))⟩,
    ⟨346, true, ((mkRat (144189) 1000000))⟩,
    ⟨589, true, ((mkRat (2667) 12500))⟩,
    ⟨689, true, ((mkRat (79359) 500000))⟩,
    ⟨356, true, ((mkRat (138893) 1000000))⟩,
    ⟨168, true, ((mkRat (98397) 500000))⟩,
    ⟨578, true, ((mkRat (229329) 1000000))⟩,
    ⟨479, true, ((mkRat (88043) 500000))⟩,
    ⟨18, true, ((mkRat (507487) 1000000))⟩,
    ⟨36, true, ((mkRat (380697) 1000000))⟩,
    ⟨457, false, ((mkRat (694769) 1000000))⟩,
    ⟨48, true, ((mkRat (45211) 100000))⟩,
    ⟨67, true, ((mkRat (308623) 1000000))⟩,
    ⟨69, true, ((mkRat (292781) 1000000))⟩,
    ⟨78, true, ((mkRat (415329) 1000000))⟩,
    ⟨89, true, ((mkRat (1248) 3125))⟩,
    ⟨345, true, ((mkRat (188041) 500000))⟩,
    ⟨347, true, ((mkRat (181043) 500000))⟩,
    ⟨348, true, ((mkRat (204121) 500000))⟩,
    ⟨459, true, ((mkRat (356363) 1000000))⟩,
    ⟨467, true, ((mkRat (207471) 1000000))⟩,
    ⟨468, true, ((mkRat (195023) 1000000))⟩,
    ⟨469, true, ((mkRat (2449) 15625))⟩,
    ⟨359, true, ((mkRat (53119) 500000))⟩,
    ⟨29, false, ((mkRat (650087) 1000000))⟩,
    ⟨39, false, ((mkRat (91089) 200000))⟩,
    ⟨149, true, ((mkRat (113819) 1000000))⟩,
    ⟨578, true, ((mkRat (57463) 250000))⟩,
    ⟨26, false, ((mkRat (2327) 3125))⟩,
    ⟨46, false, ((mkRat (15593) 40000))⟩,
    ⟨15, true, ((mkRat (21827) 125000))⟩,
    ⟨45, true, ((mkRat (20821) 125000))⟩,
    ⟨345, false, ((mkRat (630351) 1000000))⟩,
    ⟨459, false, ((mkRat (22017) 40000))⟩,
    ⟨89, false, ((mkRat (319937) 500000))⟩,
    ⟨368, false, ((mkRat (150139) 250000))⟩,
    ⟨16, true, ((mkRat (43557) 200000))⟩,
    ⟨46, true, ((mkRat (164689) 1000000))⟩,
    ⟨48, true, ((mkRat (56589) 125000))⟩,
    ⟨78, true, ((mkRat (103963) 250000))⟩,
    ⟨458, true, ((mkRat (381023) 1000000))⟩,
    ⟨459, true, ((mkRat (356517) 1000000))⟩,
    ⟨35, true, ((mkRat (148877) 1000000))⟩,
    ⟨45, true, ((mkRat (20833) 125000))⟩,
    ⟨134, true, ((mkRat (142603) 1000000))⟩,
    ⟨46, true, ((mkRat (41179) 250000))⟩,
    ⟨567, true, ((mkRat (123123) 1000000))⟩,
    ⟨569, true, ((mkRat (2681) 25000))⟩,
    ⟨489, true, ((mkRat (223259) 1000000))⟩,
    ⟨346, true, ((mkRat (144363) 1000000))⟩,
    ⟨589, true, ((mkRat (214241) 1000000))⟩,
    ⟨689, true, ((mkRat (159503) 1000000))⟩,
    ⟨356, true, ((mkRat (69479) 500000))⟩,
    ⟨168, true, ((mkRat (197259) 1000000))⟩,
    ⟨578, true, ((mkRat (28753) 125000))⟩,
    ⟨479, true, ((mkRat (141) 800))⟩,
    ⟨18, true, ((mkRat (127011) 250000))⟩,
    ⟨36, true, ((mkRat (76167) 200000))⟩,
    ⟨457, false, ((mkRat (138933) 200000))⟩,
    ⟨48, true, ((mkRat (452739) 1000000))⟩,
    ⟨67, true, ((mkRat (309123) 1000000))⟩,
    ⟨69, true, ((mkRat (7331) 25000))⟩,
    ⟨78, true, ((mkRat (52003) 125000))⟩,
    ⟨89, true, ((mkRat (400241) 1000000))⟩,
    ⟨345, true, ((mkRat (376321) 1000000))⟩,
    ⟨347, true, ((mkRat (1449) 4000))⟩,
    ⟨348, true, ((mkRat (409259) 1000000))⟩,
    ⟨459, true, ((mkRat (22311) 62500))⟩,
    ⟨467, true, ((mkRat (207531) 1000000))⟩,
    ⟨468, true, ((mkRat (48833) 250000))⟩,
    ⟨469, true, ((mkRat (156821) 1000000))⟩,
    ⟨359, true, ((mkRat (53123) 500000))⟩,
    ⟨29, false, ((mkRat (162383) 250000))⟩,
    ⟨39, false, ((mkRat (113641) 250000))⟩,
    ⟨149, true, ((mkRat (56973) 500000))⟩,
    ⟨578, true, ((mkRat (230383) 1000000))⟩,
    ⟨26, false, ((mkRat (148877) 200000))⟩,
    ⟨46, false, ((mkRat (389281) 1000000))⟩,
    ⟨15, true, ((mkRat (87353) 500000))⟩,
    ⟨45, true, ((mkRat (41667) 250000))⟩,
    ⟨345, false, ((mkRat (78773) 125000))⟩,
    ⟨459, false, ((mkRat (550363) 1000000))⟩,
    ⟨89, false, ((mkRat (39991) 62500))⟩,
    ⟨368, false, ((mkRat (600537) 1000000))⟩,
    ⟨16, true, ((mkRat (108919) 500000))⟩,
    ⟨46, true, ((mkRat (82381) 500000))⟩,
    ⟨48, true, ((mkRat (226547) 500000))⟩,
    ⟨78, true, ((mkRat (416383) 1000000))⟩,
    ⟨458, true, ((mkRat (95333) 250000))⟩,
    ⟨459, true, ((mkRat (357061) 1000000))⟩,
    ⟨35, true, ((mkRat (74459) 500000))⟩,
    ⟨45, true, ((mkRat (41681) 250000))⟩,
    ⟨134, true, ((mkRat (142719) 1000000))⟩,
    ⟨46, true, ((mkRat (82389) 500000))⟩,
    ⟨567, true, ((mkRat (123429) 1000000))⟩,
    ⟨569, true, ((mkRat (336) 3125))⟩,
    ⟨489, true, ((mkRat (3498) 15625))⟩,
    ⟨346, true, ((mkRat (14447) 100000))⟩,
    ⟨589, true, ((mkRat (107383) 500000))⟩,
    ⟨689, true, ((mkRat (159973) 1000000))⟩,
    ⟨356, true, ((mkRat (69499) 500000))⟩,
    ⟨168, true, ((mkRat (9877) 50000))⟩,
    ⟨578, true, ((mkRat (230437) 1000000))⟩,
    ⟨479, true, ((mkRat (176349) 1000000))⟩,
    ⟨18, true, ((mkRat (254189) 500000))⟩,
    ⟨36, true, ((mkRat (95229) 250000))⟩,
    ⟨48, true, ((mkRat (45311) 100000))⟩,
    ⟨67, true, ((mkRat (309429) 1000000))⟩,
    ⟨69, true, ((mkRat (3669) 12500))⟩,
    ⟨78, true, ((mkRat (416437) 1000000))⟩,
    ⟨89, true, ((mkRat (200383) 500000))⟩,
    ⟨345, true, ((mkRat (94117) 250000))⟩,
    ⟨347, true, ((mkRat (362349) 1000000))⟩,
    ⟨348, true, ((mkRat (25617) 62500))⟩,
    ⟨459, true, ((mkRat (357341) 1000000))⟩,
    ⟨467, true, ((mkRat (207567) 1000000))⟩,
    ⟨468, true, ((mkRat (48879) 250000))⟩,
    ⟨469, true, ((mkRat (156871) 1000000))⟩,
    ⟨359, true, ((mkRat (17) 160))⟩,
    ⟨39, false, ((mkRat (454039) 1000000))⟩,
    ⟨578, true, ((mkRat (230699) 1000000))⟩,
    ⟨46, false, ((mkRat (388951) 1000000))⟩,
    ⟨15, true, ((mkRat (174759) 1000000))⟩,
    ⟨45, true, ((mkRat (83363) 500000))⟩,
    ⟨345, false, ((mkRat (126017) 200000))⟩,
    ⟨459, false, ((mkRat (22013) 40000))⟩,
    ⟨89, false, ((mkRat (319923) 500000))⟩,
    ⟨16, true, ((mkRat (217869) 1000000))⟩,
    ⟨46, true, ((mkRat (32961) 200000))⟩,
    ⟨48, true, ((mkRat (453321) 1000000))⟩,
    ⟨78, true, ((mkRat (416699) 1000000))⟩,
    ⟨458, true, ((mkRat (95379) 250000))⟩,
    ⟨459, true, ((mkRat (357391) 1000000))⟩,
    ⟨35, true, ((mkRat (148941) 1000000))⟩,
    ⟨45, true, ((mkRat (4169) 25000))⟩,
    ⟨134, true, ((mkRat (14279) 100000))⟩,
    ⟨46, true, ((mkRat (82407) 500000))⟩,
    ⟨567, true, ((mkRat (3863) 31250))⟩,
    ⟨489, true, ((mkRat (112119) 500000))⟩,
    ⟨346, true, ((mkRat (18067) 125000))⟩,
    ⟨589, true, ((mkRat (107541) 500000))⟩,
    ⟨689, true, ((mkRat (32051) 200000))⟩,
    ⟨356, true, ((mkRat (69511) 500000))⟩,
    ⟨479, true, ((mkRat (176409) 1000000))⟩,
    ⟨36, true, ((mkRat (380963) 1000000))⟩,
    ⟨48, true, ((mkRat (45333) 100000))⟩,
    ⟨67, true, ((mkRat (19351) 62500))⟩,
    ⟨347, true, ((mkRat (362409) 1000000))⟩,
    ⟨348, true, ((mkRat (205119) 500000))⟩,
    ⟨358, true, ((mkRat (103583) 250000))⟩,
    ⟨368, true, ((mkRat (69251) 200000))⟩,
    ⟨468, true, ((mkRat (195627) 1000000))⟩]
theorem bittt_node_rpmpmmpmpmmmmStage1Records_eq : bittt_node_rpmpmmpmpmmmmStage1Records = bittt_node_rpmpmmpmpmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmpmmmmStage1Area0_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area1_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area2_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area3_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area4_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area5_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area6_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area7_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area8_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area9_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area10_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area11_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area12_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area13_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area14_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area15_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area16_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area17_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area18_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area19_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area20_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area21_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area22_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area23_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area24_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area25_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area26_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area27_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area28_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area29_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area30_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area31_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area32_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area33_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area34_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area35_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area36_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area37_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area38_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records (456,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Area_checked :
    bittt_node_rpmpmmpmpmmmmStage1.area.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmpmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 11)] bittt_node_rpmpmmpmpmmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpmpmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage1Area0_checked, bittt_node_rpmpmmpmpmmmmStage1Area1_checked, bittt_node_rpmpmmpmpmmmmStage1Area2_checked, bittt_node_rpmpmmpmpmmmmStage1Area3_checked, bittt_node_rpmpmmpmpmmmmStage1Area4_checked, bittt_node_rpmpmmpmpmmmmStage1Area5_checked, bittt_node_rpmpmmpmpmmmmStage1Area6_checked, bittt_node_rpmpmmpmpmmmmStage1Area7_checked, bittt_node_rpmpmmpmpmmmmStage1Area8_checked, bittt_node_rpmpmmpmpmmmmStage1Area9_checked, bittt_node_rpmpmmpmpmmmmStage1Area10_checked, bittt_node_rpmpmmpmpmmmmStage1Area11_checked, bittt_node_rpmpmmpmpmmmmStage1Area12_checked, bittt_node_rpmpmmpmpmmmmStage1Area13_checked, bittt_node_rpmpmmpmpmmmmStage1Area14_checked, bittt_node_rpmpmmpmpmmmmStage1Area15_checked, bittt_node_rpmpmmpmpmmmmStage1Area16_checked, bittt_node_rpmpmmpmpmmmmStage1Area17_checked, bittt_node_rpmpmmpmpmmmmStage1Area18_checked, bittt_node_rpmpmmpmpmmmmStage1Area19_checked, bittt_node_rpmpmmpmpmmmmStage1Area20_checked, bittt_node_rpmpmmpmpmmmmStage1Area21_checked, bittt_node_rpmpmmpmpmmmmStage1Area22_checked, bittt_node_rpmpmmpmpmmmmStage1Area23_checked, bittt_node_rpmpmmpmpmmmmStage1Area24_checked, bittt_node_rpmpmmpmpmmmmStage1Area25_checked, bittt_node_rpmpmmpmpmmmmStage1Area26_checked, bittt_node_rpmpmmpmpmmmmStage1Area27_checked, bittt_node_rpmpmmpmpmmmmStage1Area28_checked, bittt_node_rpmpmmpmpmmmmStage1Area29_checked, bittt_node_rpmpmmpmpmmmmStage1Area30_checked, bittt_node_rpmpmmpmpmmmmStage1Area31_checked, bittt_node_rpmpmmpmpmmmmStage1Area32_checked, bittt_node_rpmpmmpmpmmmmStage1Area33_checked, bittt_node_rpmpmmpmpmmmmStage1Area34_checked, bittt_node_rpmpmmpmpmmmmStage1Area35_checked, bittt_node_rpmpmmpmpmmmmStage1Area36_checked, bittt_node_rpmpmmpmpmmmmStage1Area37_checked, bittt_node_rpmpmmpmpmmmmStage1Area38_checked]

theorem bittt_node_rpmpmmpmpmmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Factors_checked : bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmpmmmmStage1Factors0_checked, bittt_node_rpmpmmpmpmmmmStage1Factors1_checked]

def bittt_node_rpmpmmpmpmmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox1 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (19991) 100000), (mkRat (106299) 200000)), ((mkRat (23811) 125000), (mkRat (516551) 1000000)), ((mkRat (119817) 500000), (mkRat (72083) 125000)), ((mkRat (426857) 1000000), (mkRat (376053) 500000)), ((mkRat (739671) 1000000), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (564291) 1000000), (mkRat (441077) 500000)), ((mkRat (149239) 200000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (28801) 40000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1CutData1 = some bittt_node_rpmpmmpmpmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox2 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (50261) 250000), (mkRat (530391) 1000000)), ((mkRat (191469) 1000000), (mkRat (516551) 1000000)), ((mkRat (120311) 500000), (mkRat (72083) 125000)), ((mkRat (426857) 1000000), (mkRat (376053) 500000)), ((mkRat (739671) 1000000), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (564291) 1000000), (mkRat (441077) 500000)), ((mkRat (149239) 200000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1CutBox1 bittt_node_rpmpmmpmpmmmmStage1CutData2 = some bittt_node_rpmpmmpmpmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox3 : Box := [((mkRat (78671) 100000), 1), ((mkRat (369849) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (50261) 250000), (mkRat (530391) 1000000)), ((mkRat (191469) 1000000), (mkRat (516551) 1000000)), ((mkRat (120311) 500000), (mkRat (35929) 62500)), ((mkRat (214069) 500000), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (564863) 1000000), (mkRat (441077) 500000)), ((mkRat (746479) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1CutBox2 bittt_node_rpmpmmpmpmmmmStage1CutData3 = some bittt_node_rpmpmmpmpmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox4 : Box := [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (50367) 250000), (mkRat (265159) 500000)), ((mkRat (192027) 1000000), (mkRat (516551) 1000000)), ((mkRat (241149) 1000000), (mkRat (35929) 62500)), ((mkRat (214069) 500000), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (564863) 1000000), (mkRat (441077) 500000)), ((mkRat (746479) 1000000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1CutBox3 bittt_node_rpmpmmpmpmmmmStage1CutData4 = some bittt_node_rpmpmmpmpmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox5 : Box := [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (50367) 250000), (mkRat (265159) 500000)), ((mkRat (192027) 1000000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (287349) 500000)), ((mkRat (214199) 500000), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1CutBox4 bittt_node_rpmpmmpmpmmmmStage1CutData5 = some bittt_node_rpmpmmpmpmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmpmmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmpmmmmStage1CutBox6 : Box := [((mkRat (78671) 100000), 1), ((mkRat (185479) 500000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (201649) 1000000), (mkRat (530291) 1000000)), ((mkRat (48059) 250000), (mkRat (516551) 1000000)), ((mkRat (241381) 1000000), (mkRat (71833) 125000)), ((mkRat (13391) 31250), (mkRat (376053) 500000)), ((mkRat (23119) 31250), 1), ((mkRat (61571) 125000), (mkRat (11027) 12500)), ((mkRat (565189) 1000000), (mkRat (441077) 500000)), ((mkRat (186633) 250000), 1), ((mkRat (90393) 125000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (715851) 1000000))]
theorem bittt_node_rpmpmmpmpmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1CutBox5 bittt_node_rpmpmmpmpmmmmStage1CutData6 = some bittt_node_rpmpmmpmpmmmmStage1CutBox6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmpmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates = some bittt_node_rpmpmmpmpmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmpmmmmStage1CutData1 ++ (bittt_node_rpmpmmpmpmmmmStage1CutData2 ++ (bittt_node_rpmpmmpmpmmmmStage1CutData3 ++ (bittt_node_rpmpmmpmpmmmmStage1CutData4 ++ (bittt_node_rpmpmmpmpmmmmStage1CutData5 ++ (bittt_node_rpmpmmpmpmmmmStage1CutData6)))))
  have hUpdates : chunks = bittt_node_rpmpmmpmpmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmpmmmmStage1CutBox6 = bittt_node_rpmpmmpmpmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1Input updates = some bittt_node_rpmpmmpmpmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmpmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmpmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmpmmmmStage1Cut5_checked (bittt_node_rpmpmmpmpmmmmStage1Cut6_checked)))))))

theorem bittt_node_rpmpmmpmpmmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpmpmmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input bittt_node_rpmpmmpmpmmmmStage1Facts6 bittt_node_rpmpmmpmpmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmpmmmmStage1Factors_checked bittt_node_rpmpmmpmpmmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpmpmmmmStage1_checked : bittt_node_rpmpmmpmpmmmmStage1.check .bittt bittt_node_rpmpmmpmpmmmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) true :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmpmmmmStage1Signs_checked bittt_node_rpmpmmpmpmmmmStage1Area_checked (bittt_node_rpmpmmpmpmmmmStage1Records_eq ▸ bittt_node_rpmpmmpmpmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
