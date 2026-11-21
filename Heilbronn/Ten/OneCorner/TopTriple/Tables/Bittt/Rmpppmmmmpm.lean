module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1028421991) 113375000000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), false),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨7, 0, 1, 3, 9⟩ ((1, 7, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 1, 5, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (209360021) 500000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302727) 1000000))),
    (.floor (0, 2, 9) true, ((mkRat (94868889987) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 1, 9) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 3) true .box, ((mkRat (91249) 226750))),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (853009567) 1000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (65667099763) 100000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (589124739957) 1000000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (185730188773) 226750000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (418087277) 500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (177244031773) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [50, 32, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (348077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 42, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (9081) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [57, 45, 20], ⟨areaIndex (0, 4, 6), false, ((mkRat (66701) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [64, 37, 43], ⟨areaIndex (4, 8, 9), false, ((mkRat (529763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 18, 57], ⟨areaIndex (0, 1, 5), true, ((mkRat (53041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 13, 6, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (119049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 14, 6, 10, 52], ⟨areaIndex (0, 2, 8), true, ((mkRat (119049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [6, 18, 7, 12, 57], ⟨areaIndex (0, 2, 5), true, ((mkRat (54679) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [8, 18, 11, 12, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (35531) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [9, 20, 11, 19, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (31059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [25, 69, 31, 0, 65], ⟨areaIndex (1, 3, 5), true, ((mkRat (106883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [38, 0, 75, 74, 53], ⟨areaIndex (1, 3, 6), true, ((mkRat (50151) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [37, 9, 42, 8, 66], ⟨areaIndex (3, 4, 7), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 10, 43, 8, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (1569) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 10, 43, 8, 64], ⟨areaIndex (0, 3, 9), true, ((mkRat (99531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [78, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (129681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 30, 79, 57], ⟨areaIndex (1, 3, 9), true, ((mkRat (48683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [43, 4, 81, 22, 66], ⟨areaIndex (1, 8, 9), true, ((mkRat (8079) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [37, 21, 42, 15, 66], ⟨areaIndex (4, 7, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [37, 22, 43, 15, 66], ⟨areaIndex (4, 8, 9), true, ((mkRat (199293) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 3 4 8 9), [84, 5, 43, 6, 37, 71, 64], ⟨areaIndex (0, 2, 9), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 76, 12, 67], ⟨areaIndex (1, 3, 5), true, ((mkRat (719) 5000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [80, 18, 26, 79, 86, 15, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (175129) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 7), [80, 21, 77, 4, 28, 79, 57], ⟨areaIndex (1, 3, 7), true, ((mkRat (319423) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [86, 20, 38, 4, 31, 79, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (146843) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [87, 20, 44, 79, 38, 15, 58], ⟨areaIndex (3, 4, 6), true, ((mkRat (1891) 12500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [78, 69, 14, 86, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (69577) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [37, 69, 15, 86, 79, 26, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (129293) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [37, 2, 15, 89, 79, 27, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (29529) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [80, 72, 8, 23, 1, 34, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (118067) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [86, 14, 73, 29, 69, 78, 48], ⟨areaIndex (4, 5, 8), true, ((mkRat (99843) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [80, 16, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (12331) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [88, 16, 9, 31, 3, 38, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (133189) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [37, 16, 15, 38, 79, 96, 52], ⟨areaIndex (5, 6, 9), true, ((mkRat (93637) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 69, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (146041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [91, 69, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (84559) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [93, 50, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (641509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [94, 72, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (12817) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 74, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (77559) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [42, 54, 79], ⟨areaIndex (0, 7, 9), false, ((mkRat (133497) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [96, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (35581) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [95, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (285843) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [16, 20, 98], ⟨areaIndex (0, 5, 9), true, ((mkRat (279637) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 81, 82], ⟨areaIndex (1, 3, 8), true, ((mkRat (392341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 83], ⟨areaIndex (3, 4, 7), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 43, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (385293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 86, 103, 69, 106, 29, 110], ⟨areaIndex (4, 5, 8), true, ((mkRat (151737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 89, 74, 99, 15, 30, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (45313) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [101, 31, 16, 69, 8, 80, 90], ⟨areaIndex (3, 4, 5), true, ((mkRat (117973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [101, 31, 16, 69, 15, 30, 112], ⟨areaIndex (4, 5, 9), true, ((mkRat (194721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [50, 93, 20, 99, 0, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (139073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [50, 93, 20, 99, 1, 57], ⟨areaIndex (0, 4, 6), false, ((mkRat (610511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 113, 12, 103, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (132481) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 113, 12, 103, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (121711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [52, 113, 12, 103, 79, 57], ⟨areaIndex (0, 5, 9), false, ((mkRat (275647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [117, 38, 16, 115, 4, 81, 92], ⟨areaIndex (1, 6, 9), true, ((mkRat (37567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [117, 38, 16, 115, 15, 37, 114], ⟨areaIndex (4, 6, 9), true, ((mkRat (39747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 21, 79, 1, 80, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (105389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 21, 79, 100, 108, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (13857) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 21, 79, 106, 110, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (213433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [116, 96, 16, 12, 9, 109, 39], ⟨areaIndex (3, 5, 7), true, ((mkRat (45281) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [116, 96, 16, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (110137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [57, 114, 107, 12, 102, 85], ⟨areaIndex (0, 2, 5), true, ((mkRat (115527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [57, 114, 107, 12, 48, 80, 81], ⟨areaIndex (1, 3, 5), false, ((mkRat (510023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [57, 121, 20, 105, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (39449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [119, 98, 20, 16, 5, 34, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (124377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 123, 81, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (875057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 83, 42, 37, 5, 102, 70], ⟨areaIndex (0, 2, 9), true, ((mkRat (70701) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 83, 42, 37, 38, 96, 97], ⟨areaIndex (5, 6, 9), true, ((mkRat (19791) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [64, 124, 43, 37, 52, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (168213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 124, 43, 37, 117, 12, 118], ⟨areaIndex (0, 5, 9), false, ((mkRat (135361) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 9), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (7, 8, 9) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 4, 9) false [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (962743549) 1000000000))⟩, ⟨.seed (.cost (0, 7, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (4, 7, 9) false .box), ((mkRat (2969966931) 5000000000))⟩⟩) ⟨areaIndex (0, 4, 9), areaIndex (0, 7, 9), areaIndex (0, 4, 7), (mkRat (20164) 15625)⟩, [15, 104], ⟨areaIndex (0, 4, 7), true, ((mkRat (406833) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [131, 120, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (297111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [94, 127, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (163297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 129, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (85949) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [111, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (337737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [134, 121, 20], ⟨areaIndex (0, 4, 6), false, ((mkRat (54933) 100000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [16, 20, 133], ⟨areaIndex (0, 5, 9), true, ((mkRat (56991) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [130, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (310377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (399433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 142, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (108247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 136, 138, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (266799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [8, 20, 79, 105, 134], ⟨areaIndex (0, 3, 6), true, ((mkRat (160037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [144, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (69661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [143, 145, 23, 139, 128], ⟨areaIndex (0, 2, 5), true, ((mkRat (128563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 122, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (101681) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 89, 12, 141], ⟨areaIndex (1, 3, 5), true, ((mkRat (36497) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 133, 1, 120, 12, 141], ⟨areaIndex (1, 5, 9), true, ((mkRat (41511) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [151, 20, 38, 4, 31, 79, 135], ⟨areaIndex (1, 3, 6), true, ((mkRat (184739) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [113, 20, 96, 79, 38, 15, 135], ⟨areaIndex (3, 4, 6), true, ((mkRat (97999) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [144, 145, 140, 151, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (170889) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [148, 149, 8, 23, 1, 143, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (31179) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 126, 21, 38, 20, 125, 117], ⟨areaIndex (6, 7, 9), true, ((mkRat (26373) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [148, 16, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (19909) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [109, 16, 136, 38, 9, 158, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (143997) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 144, 21, 140, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (114667) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 145, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (294247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [155, 145, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (46517) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [156, 149, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (346279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 147, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (346037) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [158, 12, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (57109) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 157], ⟨areaIndex (0, 7, 9), true, ((mkRat (72873) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 150, 123], ⟨areaIndex (1, 3, 8), true, ((mkRat (416393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (207667) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 157], ⟨areaIndex (3, 6, 7), true, ((mkRat (72873) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 5, 8, 7, 9) false)) ⟨areaIndex (0, 5, 9), areaIndex (0, 7, 9), areaIndex (0, 5, 7), (mkRat (1023) 1000)⟩, [142, 104], ⟨areaIndex (0, 5, 7), true, ((mkRat (136213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [48, 151, 164, 145, 136, 28, 168], ⟨areaIndex (4, 5, 7), true, ((mkRat (185161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 151, 164, 145, 140, 29, 144], ⟨areaIndex (4, 5, 8), true, ((mkRat (170831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 153, 147, 161, 15, 122, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (20601) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [137, 31, 16, 145, 8, 148, 154], ⟨areaIndex (3, 4, 5), true, ((mkRat (259003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [137, 31, 16, 145, 15, 122, 173], ⟨areaIndex (4, 5, 9), true, ((mkRat (1349) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 174, 12, 164, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (159837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 174, 12, 164, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (29227) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [52, 174, 12, 164, 79, 134], ⟨areaIndex (0, 5, 9), false, ((mkRat (523751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [176, 38, 16, 147, 4, 150, 152], ⟨areaIndex (1, 6, 9), true, ((mkRat (203951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [176, 38, 16, 147, 15, 37, 175], ⟨areaIndex (4, 6, 9), true, ((mkRat (21117) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 166, 79, 1, 148, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (21869) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 166, 79, 162, 167, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (238543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 166, 79, 140, 144, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (114343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [141, 158, 16, 12, 9, 168, 169], ⟨areaIndex (3, 5, 7), true, ((mkRat (385397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [141, 158, 16, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 175, 142, 12, 163, 132], ⟨areaIndex (0, 2, 5), true, ((mkRat (26591) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 180, 20, 165, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (160249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 180, 20, 165, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (107379) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [178, 133, 20, 16, 5, 143, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (65799) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 182, 150, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (874449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 160, 42, 37, 5, 163, 146], ⟨areaIndex (0, 2, 9), true, ((mkRat (14849) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 160, 42, 37, 38, 158, 159], ⟨areaIndex (5, 6, 9), true, ((mkRat (25119) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 183, 43, 37, 176, 12, 177], ⟨areaIndex (0, 5, 9), false, ((mkRat (260941) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 186, 145], ⟨areaIndex (0, 1, 2), true, ((mkRat (167101) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [190, 179, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (288749) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [156, 186, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (350671) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 187, 16], ⟨areaIndex (0, 3, 5), true, ((mkRat (346249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [171, 12, 170], ⟨areaIndex (0, 4, 7), true, ((mkRat (207187) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [172, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (356831) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [16, 20, 192], ⟨areaIndex (0, 5, 9), true, ((mkRat (71619) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [189, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (158799) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 183], ⟨areaIndex (3, 4, 8), true, ((mkRat (207343) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 200, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (21683) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 198, 196, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (284361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [196, 200, 191, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (135861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [202, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (141039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 181, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (51309) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 153, 12, 188], ⟨areaIndex (1, 3, 5), true, ((mkRat (48319) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 192, 1, 179, 12, 188], ⟨areaIndex (1, 5, 9), true, ((mkRat (34589) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [208, 20, 38, 4, 31, 79, 193], ⟨areaIndex (1, 3, 6), true, ((mkRat (96793) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [174, 20, 158, 79, 38, 15, 193], ⟨areaIndex (3, 4, 6), true, ((mkRat (41559) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [197, 24, 38, 194, 187, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (23863) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [202, 203, 199, 208, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (22503) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [206, 205, 8, 23, 1, 201, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (126637) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 185, 166, 38, 20, 184, 176], ⟨areaIndex (6, 7, 9), true, ((mkRat (3587) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [206, 212, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (2001) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [168, 212, 198, 38, 9, 216, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (148903) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 202, 166, 199, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (12049) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 203, 212], ⟨areaIndex (0, 1, 6), true, ((mkRat (296867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [213, 203, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (381439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [214, 205, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (177749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [168, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (213671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 187, 212], ⟨areaIndex (0, 3, 5), true, ((mkRat (348701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [216, 12, 212], ⟨areaIndex (0, 4, 6), true, ((mkRat (144251) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [212, 20, 192], ⟨areaIndex (0, 5, 9), true, ((mkRat (9029) 31250))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 215], ⟨areaIndex (0, 7, 9), true, ((mkRat (18799) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 207, 182], ⟨areaIndex (1, 3, 8), true, ((mkRat (434161) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 218], ⟨areaIndex (3, 4, 7), true, ((mkRat (21349) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 215], ⟨areaIndex (3, 6, 7), true, ((mkRat (18799) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 208, 223, 203, 199, 29, 202], ⟨areaIndex (4, 5, 8), true, ((mkRat (178867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [48, 210, 187, 219, 15, 181, 37], ⟨areaIndex (4, 6, 9), true, ((mkRat (52991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [195, 31, 212, 203, 8, 206, 211], ⟨areaIndex (3, 4, 5), true, ((mkRat (132909) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [195, 31, 212, 203, 15, 181, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (111381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 232, 12, 223, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (632533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 232, 12, 223, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (461953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [52, 232, 12, 223, 79, 134], ⟨areaIndex (0, 5, 9), false, ((mkRat (517969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [234, 38, 212, 187, 4, 207, 209], ⟨areaIndex (1, 6, 9), true, ((mkRat (25923) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [234, 38, 212, 187, 15, 37, 233], ⟨areaIndex (4, 6, 9), true, ((mkRat (107119) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 226, 79, 1, 206, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (27623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 226, 79, 220, 227, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (124849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 226, 79, 199, 202, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (59959) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [188, 216, 212, 12, 9, 228, 229], ⟨areaIndex (3, 5, 7), true, ((mkRat (79299) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [188, 216, 212, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (28191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 233, 225, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (54343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 233, 225, 12, 221, 191], ⟨areaIndex (0, 2, 5), true, ((mkRat (69271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 238, 20, 224, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (160949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 238, 20, 224, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (533827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [236, 192, 20, 212, 5, 201, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (5333) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 240, 207, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (874317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 218, 42, 37, 5, 221, 204], ⟨areaIndex (0, 2, 9), true, ((mkRat (15197) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 218, 42, 37, 38, 216, 217], ⟨areaIndex (5, 6, 9), true, ((mkRat (101179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 241, 43, 37, 234, 12, 235], ⟨areaIndex (0, 5, 9), false, ((mkRat (5161) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 245, 244], ⟨areaIndex (0, 1, 2), true, ((mkRat (85057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [249, 237, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (573933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [214, 245, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (358179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 246, 212], ⟨areaIndex (0, 3, 5), true, ((mkRat (349401) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [230, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (364867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [212, 20, 251], ⟨areaIndex (0, 5, 9), true, ((mkRat (289631) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [248, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (12773) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (106459) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 258, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (27191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 222, 255, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (145417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [255, 258, 250, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (140147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [260, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (28459) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 239, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (102889) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 210, 12, 247], ⟨areaIndex (1, 3, 5), true, ((mkRat (24491) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 251, 1, 237, 12, 247], ⟨areaIndex (1, 5, 9), true, ((mkRat (8733) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [266, 20, 38, 4, 31, 79, 252], ⟨areaIndex (1, 3, 6), true, ((mkRat (196233) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [232, 20, 216, 79, 38, 15, 252], ⟨areaIndex (3, 4, 6), true, ((mkRat (105773) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [256, 24, 38, 253, 246, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (48287) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [260, 261, 257, 266, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (2874) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [264, 263, 8, 23, 1, 259, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (63789) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 243, 226, 38, 20, 242, 234], ⟨areaIndex (6, 7, 9), true, ((mkRat (59549) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [264, 270, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (10033) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [228, 270, 222, 38, 9, 274, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (1899) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 260, 226, 257, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (124621) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [271, 261, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (3857) 10000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [272, 263, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (14429) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [228, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (109747) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 246, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (350523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [274, 12, 270], ⟨areaIndex (0, 4, 6), true, ((mkRat (18119) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [270, 20, 251], ⟨areaIndex (0, 5, 9), true, ((mkRat (290753) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 273], ⟨areaIndex (0, 7, 9), true, ((mkRat (152549) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 265, 240], ⟨areaIndex (1, 3, 8), true, ((mkRat (445587) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 276], ⟨areaIndex (3, 4, 7), true, ((mkRat (217621) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 273], ⟨areaIndex (3, 6, 7), true, ((mkRat (152549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 266, 280, 261, 257, 29, 260], ⟨areaIndex (4, 5, 8), true, ((mkRat (91233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [254, 31, 270, 261, 8, 264, 269], ⟨areaIndex (3, 4, 5), true, ((mkRat (268159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [254, 31, 270, 261, 15, 239, 238], ⟨areaIndex (4, 5, 9), true, ((mkRat (3511) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 288, 12, 280, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (39387) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 288, 12, 280, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (460003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [52, 288, 12, 280, 79, 134], ⟨areaIndex (0, 5, 9), false, ((mkRat (515983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [290, 38, 270, 246, 4, 265, 267], ⟨areaIndex (1, 6, 9), true, ((mkRat (208451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [290, 38, 270, 246, 15, 37, 289], ⟨areaIndex (4, 6, 9), true, ((mkRat (6729) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 283, 79, 1, 264, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (55603) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 283, 79, 277, 284, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (256179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 283, 79, 257, 260, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (246539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [247, 274, 270, 12, 9, 285, 286], ⟨areaIndex (3, 5, 7), true, ((mkRat (200867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [247, 274, 270, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (112933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 289, 282, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (13611) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 289, 282, 12, 278, 250], ⟨areaIndex (0, 2, 5), true, ((mkRat (28301) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 294, 20, 281, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 294, 20, 281, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (532737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [292, 251, 20, 270, 5, 259, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (4181) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 296, 265, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (874279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 276, 42, 37, 5, 278, 262], ⟨areaIndex (0, 2, 9), true, ((mkRat (15349) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 276, 42, 37, 38, 274, 275], ⟨areaIndex (5, 6, 9), true, ((mkRat (101607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 297, 43, 37, 290, 12, 291], ⟨areaIndex (0, 5, 9), false, ((mkRat (257057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 301, 300], ⟨areaIndex (0, 1, 2), true, ((mkRat (343393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [305, 293, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (143207) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [272, 301, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (362083) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 302, 270], ⟨areaIndex (0, 3, 5), true, ((mkRat (70171) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [287, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (184233) 500000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [270, 20, 307], ⟨areaIndex (0, 5, 9), true, ((mkRat (291181) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [304, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (19987) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 297], ⟨areaIndex (3, 4, 8), true, ((mkRat (432539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 314, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (21787) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 279, 311, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (14733) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [311, 314, 306, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (142327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [316, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (143049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 295, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (51529) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 268, 12, 303], ⟨areaIndex (1, 3, 5), true, ((mkRat (196791) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 307, 1, 293, 12, 303], ⟨areaIndex (1, 5, 9), true, ((mkRat (87639) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [322, 20, 38, 4, 31, 79, 308], ⟨areaIndex (1, 3, 6), true, ((mkRat (197147) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [288, 20, 274, 79, 38, 15, 308], ⟨areaIndex (3, 4, 6), true, ((mkRat (42579) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [312, 24, 38, 309, 302, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (6071) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [316, 317, 313, 322, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (92889) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [320, 319, 8, 23, 1, 315, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (128039) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 299, 283, 38, 20, 298, 290], ⟨areaIndex (6, 7, 9), true, ((mkRat (7561) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [320, 326, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (100483) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [285, 326, 279, 38, 9, 330, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (38543) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 316, 283, 313, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (126811) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [327, 317, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (387713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [328, 319, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (181683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [285, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (1789) 4000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 302, 326], ⟨areaIndex (0, 3, 5), true, ((mkRat (351417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [330, 12, 326], ⟨areaIndex (0, 4, 6), true, ((mkRat (290619) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [326, 20, 307], ⟨areaIndex (0, 5, 9), true, ((mkRat (291743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 329], ⟨areaIndex (0, 7, 9), true, ((mkRat (9593) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 321, 296], ⟨areaIndex (1, 3, 8), true, ((mkRat (452237) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 332], ⟨areaIndex (3, 4, 7), true, ((mkRat (219811) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 329], ⟨areaIndex (3, 6, 7), true, ((mkRat (9593) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 322, 336, 317, 313, 29, 316], ⟨areaIndex (4, 5, 8), true, ((mkRat (46049) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [310, 31, 326, 317, 8, 320, 325], ⟨areaIndex (3, 4, 5), true, ((mkRat (269167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [310, 31, 326, 317, 15, 295, 294], ⟨areaIndex (4, 5, 9), true, ((mkRat (28203) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 344, 12, 336, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (9831) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 344, 12, 336, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (459163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [346, 38, 326, 302, 4, 321, 323], ⟨areaIndex (1, 6, 9), true, ((mkRat (208917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [346, 38, 326, 302, 15, 37, 345], ⟨areaIndex (4, 6, 9), true, ((mkRat (21583) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 339, 79, 1, 320, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (111599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 339, 79, 333, 340, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (259679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 339, 79, 313, 316, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (15637) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [303, 330, 326, 12, 9, 341, 342], ⟨areaIndex (3, 5, 7), true, ((mkRat (1263) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [303, 330, 326, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (22601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 345, 338, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (108997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 345, 338, 12, 334, 306], ⟨areaIndex (0, 2, 5), true, ((mkRat (143013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 349, 20, 337, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (3229) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 349, 20, 337, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (106447) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [308, 307, 20, 326, 5, 315, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (5361) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 351, 321, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (174851) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 332, 42, 37, 5, 334, 318], ⟨areaIndex (0, 2, 9), true, ((mkRat (15433) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 332, 42, 37, 38, 330, 331], ⟨areaIndex (5, 6, 9), true, ((mkRat (637) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 352, 43, 37, 346, 12, 347], ⟨areaIndex (0, 5, 9), false, ((mkRat (513259) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 356, 355], ⟨areaIndex (0, 1, 2), true, ((mkRat (34501) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [360, 348, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (286169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [328, 356, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (91013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 357, 326], ⟨areaIndex (0, 3, 5), true, ((mkRat (175793) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [343, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (92549) 250000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [326, 20, 362], ⟨areaIndex (0, 5, 9), true, ((mkRat (36507) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [359, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (12801) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 352], ⟨areaIndex (3, 4, 8), true, ((mkRat (13631) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 369, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (13629) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 335, 366, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (296813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [366, 369, 361, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (3587) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [371, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (143461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 350, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (103151) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 324, 12, 358], ⟨areaIndex (1, 3, 5), true, ((mkRat (12321) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 362, 1, 348, 12, 358], ⟨areaIndex (1, 5, 9), true, ((mkRat (8779) 50000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [377, 20, 38, 4, 31, 79, 363], ⟨areaIndex (1, 3, 6), true, ((mkRat (98769) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [344, 20, 330, 79, 38, 15, 363], ⟨areaIndex (3, 4, 6), true, ((mkRat (53373) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [367, 24, 38, 364, 357, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (48711) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [371, 372, 368, 377, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (93347) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [375, 374, 8, 23, 1, 370, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (25657) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 354, 339, 38, 20, 353, 346], ⟨areaIndex (6, 7, 9), true, ((mkRat (15227) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [375, 381, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (25141) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [341, 381, 335, 38, 9, 385, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (155559) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 371, 339, 368, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (127899) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [382, 372, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (194363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [383, 374, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (72953) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [341, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (45163) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 357, 381], ⟨areaIndex (0, 3, 5), true, ((mkRat (5498) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [385, 12, 381], ⟨areaIndex (0, 4, 6), true, ((mkRat (145493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [381, 20, 362], ⟨areaIndex (0, 5, 9), true, ((mkRat (146171) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 384], ⟨areaIndex (0, 7, 9), true, ((mkRat (38477) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 376, 351], ⟨areaIndex (1, 3, 8), true, ((mkRat (45583) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 387], ⟨areaIndex (3, 4, 7), true, ((mkRat (220899) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 384], ⟨areaIndex (3, 6, 7), true, ((mkRat (38477) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 377, 391, 372, 368, 29, 371], ⟨areaIndex (4, 5, 8), true, ((mkRat (23133) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [365, 31, 381, 372, 8, 375, 380], ⟨areaIndex (3, 4, 5), true, ((mkRat (67417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [365, 31, 381, 372, 15, 350, 349], ⟨areaIndex (4, 5, 9), true, ((mkRat (22609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 399, 12, 391, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (628683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 399, 12, 391, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (91749) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [401, 38, 381, 357, 4, 376, 378], ⟨areaIndex (1, 6, 9), true, ((mkRat (104577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [401, 38, 381, 357, 15, 37, 400], ⟨areaIndex (4, 6, 9), true, ((mkRat (216083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 394, 79, 1, 375, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (111803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 394, 79, 388, 395, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (261497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 394, 79, 368, 371, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (252093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [358, 385, 381, 12, 9, 396, 397], ⟨areaIndex (3, 5, 7), true, ((mkRat (101327) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [358, 385, 381, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (1413) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 400, 393, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 400, 393, 12, 389, 361], ⟨areaIndex (0, 2, 5), true, ((mkRat (143851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 404, 20, 392, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 404, 20, 392, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (265991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [363, 362, 20, 381, 5, 370, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (26827) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 406, 376, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (437121) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 387, 42, 37, 5, 389, 373], ⟨areaIndex (0, 2, 9), true, ((mkRat (19349) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 387, 42, 37, 38, 385, 386], ⟨areaIndex (5, 6, 9), true, ((mkRat (102111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 407, 43, 37, 401, 12, 402], ⟨areaIndex (0, 5, 9), false, ((mkRat (256417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 411, 410], ⟨areaIndex (0, 1, 2), true, ((mkRat (172957) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [415, 403, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (71511) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [383, 411, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (22821) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 412, 381], ⟨areaIndex (0, 3, 5), true, ((mkRat (351959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [398, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (46383) 125000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [381, 20, 417], ⟨areaIndex (0, 5, 9), true, ((mkRat (292533) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [414, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (64027) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 407], ⟨areaIndex (3, 4, 8), true, ((mkRat (438093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 424, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (27271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 390, 421, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (297983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [421, 424, 416, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (72057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [426, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (5747) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 405, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (103199) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 379, 12, 413], ⟨areaIndex (1, 3, 5), true, ((mkRat (98649) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 417, 1, 403, 12, 413], ⟨areaIndex (1, 5, 9), true, ((mkRat (87869) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [432, 20, 38, 4, 31, 79, 418], ⟨areaIndex (1, 3, 6), true, ((mkRat (197731) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [399, 20, 385, 79, 38, 15, 418], ⟨areaIndex (3, 4, 6), true, ((mkRat (213791) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [422, 24, 38, 419, 412, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (97577) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [426, 427, 423, 432, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (187159) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [430, 429, 8, 23, 1, 425, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (128417) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 409, 394, 38, 20, 408, 401], ⟨areaIndex (6, 7, 9), true, ((mkRat (122213) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [430, 436, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (100607) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [396, 436, 390, 38, 9, 440, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (156283) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 426, 394, 423, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (25687) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [437, 427, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (389243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [438, 429, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (365531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [396, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (226903) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 412, 436], ⟨areaIndex (0, 3, 5), true, ((mkRat (176057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [440, 12, 436], ⟨areaIndex (0, 4, 6), true, ((mkRat (18199) 62500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [436, 20, 417], ⟨areaIndex (0, 5, 9), true, ((mkRat (18293) 62500))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 439], ⟨areaIndex (0, 7, 9), true, ((mkRat (308213) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 431, 406], ⟨areaIndex (1, 3, 8), true, ((mkRat (14303) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 442], ⟨areaIndex (3, 4, 7), true, ((mkRat (44287) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 439], ⟨areaIndex (3, 6, 7), true, ((mkRat (308213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 432, 446, 427, 423, 29, 426], ⟨areaIndex (4, 5, 8), true, ((mkRat (37101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [420, 31, 436, 427, 8, 430, 435], ⟨areaIndex (3, 4, 5), true, ((mkRat (67481) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [420, 31, 436, 427, 15, 405, 404], ⟨areaIndex (4, 5, 9), true, ((mkRat (22633) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 454, 12, 446, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (628427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 454, 12, 446, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (114633) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [456, 38, 436, 412, 4, 431, 433], ⟨areaIndex (1, 6, 9), true, ((mkRat (52319) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [456, 38, 436, 412, 15, 37, 455], ⟨areaIndex (4, 6, 9), true, ((mkRat (216213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 449, 79, 1, 430, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (111907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 449, 79, 443, 450, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (131213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 449, 79, 423, 426, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (50613) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [413, 440, 436, 12, 9, 451, 452], ⟨areaIndex (3, 5, 7), true, ((mkRat (405871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [413, 440, 436, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (56529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 455, 448, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (54551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 455, 448, 12, 444, 416], ⟨areaIndex (0, 2, 5), true, ((mkRat (144319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 459, 20, 447, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (10099) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 459, 20, 447, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (132963) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [418, 417, 20, 436, 5, 425, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (134189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 461, 431, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (174847) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 442, 42, 37, 5, 444, 428], ⟨areaIndex (0, 2, 9), true, ((mkRat (155043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 442, 42, 37, 38, 440, 441], ⟨areaIndex (5, 6, 9), true, ((mkRat (10221) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 462, 43, 37, 456, 12, 457], ⟨areaIndex (0, 5, 9), false, ((mkRat (512617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 466, 465], ⟨areaIndex (0, 1, 2), true, ((mkRat (346421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [470, 458, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (571959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [438, 466, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (45717) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 467, 436], ⟨areaIndex (0, 3, 5), true, ((mkRat (352161) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [453, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (74301) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [436, 20, 472], ⟨areaIndex (0, 5, 9), true, ((mkRat (292787) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [469, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (320189) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 462], ⟨areaIndex (3, 4, 8), true, ((mkRat (87813) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 479, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (109113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 445, 476, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (298607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [476, 479, 471, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (144461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [481, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (17973) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 460, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (12903) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 434, 12, 468], ⟨areaIndex (1, 3, 5), true, ((mkRat (9869) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 472, 1, 458, 12, 468], ⟨areaIndex (1, 5, 9), true, ((mkRat (175819) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [487, 20, 38, 4, 31, 79, 473], ⟨areaIndex (1, 3, 6), true, ((mkRat (19783) 100000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [454, 20, 440, 79, 38, 15, 473], ⟨areaIndex (3, 4, 6), true, ((mkRat (42789) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [477, 24, 38, 474, 467, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (48831) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [481, 482, 478, 487, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (93699) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [485, 484, 8, 23, 1, 480, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (16061) 125000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 464, 449, 38, 20, 463, 456], ⟨areaIndex (6, 7, 9), true, ((mkRat (122407) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [485, 491, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (10063) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [451, 491, 445, 38, 9, 495, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (156647) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 481, 449, 478, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (64351) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [492, 482, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (389511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [493, 484, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (365949) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [451, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (227439) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 467, 491], ⟨areaIndex (0, 3, 5), true, ((mkRat (176123) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [495, 12, 491], ⟨areaIndex (0, 4, 6), true, ((mkRat (72823) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [491, 20, 472], ⟨areaIndex (0, 5, 9), true, ((mkRat (36609) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 494], ⟨areaIndex (0, 7, 9), true, ((mkRat (308407) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 486, 461], ⟨areaIndex (1, 3, 8), true, ((mkRat (9173) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 497], ⟨areaIndex (3, 4, 7), true, ((mkRat (110851) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 494], ⟨areaIndex (3, 6, 7), true, ((mkRat (308407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 487, 501, 482, 478, 29, 481], ⟨areaIndex (4, 5, 8), true, ((mkRat (185731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [475, 31, 491, 482, 8, 485, 490], ⟨areaIndex (3, 4, 5), true, ((mkRat (33757) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [475, 31, 491, 482, 15, 460, 459], ⟨areaIndex (4, 5, 9), true, ((mkRat (226453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 509, 12, 501, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (125659) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 509, 12, 501, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (229211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [511, 38, 491, 467, 4, 486, 488], ⟨areaIndex (1, 6, 9), true, ((mkRat (10467) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [511, 38, 491, 467, 15, 37, 510], ⟨areaIndex (4, 6, 9), true, ((mkRat (216281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 504, 79, 1, 485, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (2799) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 504, 79, 498, 505, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (131449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 504, 79, 478, 481, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (253559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [468, 495, 491, 12, 9, 506, 507], ⟨areaIndex (3, 5, 7), true, ((mkRat (50769) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [468, 495, 491, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (113067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 510, 503, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (54561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 510, 503, 12, 499, 471], ⟨areaIndex (0, 2, 5), true, ((mkRat (36143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 514, 20, 502, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 514, 20, 502, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (66473) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [473, 472, 20, 491, 5, 480, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (134217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 516, 486, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (109279) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 497, 42, 37, 5, 499, 483], ⟨areaIndex (0, 2, 9), true, ((mkRat (77589) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 497, 42, 37, 38, 495, 496], ⟨areaIndex (5, 6, 9), true, ((mkRat (102261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 517, 43, 37, 511, 12, 512], ⟨areaIndex (0, 5, 9), false, ((mkRat (102501) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 521, 520], ⟨areaIndex (0, 1, 2), true, ((mkRat (173347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [525, 513, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (142973) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [493, 521, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (18303) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 522, 491], ⟨areaIndex (0, 3, 5), true, ((mkRat (352271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [508, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (371731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [491, 20, 527], ⟨areaIndex (0, 5, 9), true, ((mkRat (292923) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [524, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (320217) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 517], ⟨areaIndex (3, 4, 8), true, ((mkRat (439559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 534, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (13641) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 500, 531, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (149467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [531, 534, 526, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (18081) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [536, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (899) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [37, 4, 515, 79, 134], ⟨areaIndex (1, 3, 9), true, ((mkRat (25809) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 489, 12, 523], ⟨areaIndex (1, 3, 5), true, ((mkRat (197423) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [31, 15, 527, 1, 513, 12, 523], ⟨areaIndex (1, 5, 9), true, ((mkRat (87931) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [542, 20, 38, 4, 31, 79, 528], ⟨areaIndex (1, 3, 6), true, ((mkRat (197881) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [509, 20, 495, 79, 38, 15, 528], ⟨areaIndex (3, 4, 6), true, ((mkRat (26753) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [532, 24, 38, 529, 522, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (97709) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [536, 537, 533, 542, 10, 26, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (586) 3125))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [540, 539, 8, 23, 1, 535, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (5141) 40000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 519, 504, 38, 20, 518, 511], ⟨areaIndex (6, 7, 9), true, ((mkRat (15313) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [540, 546, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (50321) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [506, 546, 500, 38, 9, 550, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (15683) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 536, 504, 533, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (257673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [547, 537, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (24353) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [548, 539, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (366173) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [506, 8, 54], ⟨areaIndex (0, 4, 7), true, ((mkRat (113853) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 522, 546], ⟨areaIndex (0, 3, 5), true, ((mkRat (176159) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [550, 12, 546], ⟨areaIndex (0, 4, 6), true, ((mkRat (291351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [546, 20, 527], ⟨areaIndex (0, 5, 9), true, ((mkRat (29297) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 549], ⟨areaIndex (0, 7, 9), true, ((mkRat (38563) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [43, 541, 516], ⟨areaIndex (1, 3, 8), true, ((mkRat (229567) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 552], ⟨areaIndex (3, 4, 7), true, ((mkRat (443673) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 549], ⟨areaIndex (3, 6, 7), true, ((mkRat (38563) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 542, 556, 537, 533, 29, 536], ⟨areaIndex (4, 5, 8), true, ((mkRat (185847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [530, 31, 546, 537, 8, 540, 545], ⟨areaIndex (3, 4, 5), true, ((mkRat (67531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [530, 31, 546, 537, 15, 515, 514], ⟨areaIndex (4, 5, 9), true, ((mkRat (56629) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 564, 12, 556, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (628227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [52, 564, 12, 556, 10, 56], ⟨areaIndex (0, 5, 8), false, ((mkRat (91673) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [566, 38, 546, 522, 4, 541, 543], ⟨areaIndex (1, 6, 9), true, ((mkRat (52343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [566, 38, 546, 522, 15, 37, 565], ⟨areaIndex (4, 6, 9), true, ((mkRat (43263) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [54, 42, 559, 79, 1, 540, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (111987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 42, 559, 79, 553, 560, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (263137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 559, 79, 533, 536, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (253809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [523, 550, 546, 12, 9, 561, 562], ⟨areaIndex (3, 5, 7), true, ((mkRat (50787) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [523, 550, 546, 12, 79, 37, 40], ⟨areaIndex (3, 5, 9), true, ((mkRat (7067) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [134, 565, 558, 12, 1, 4], ⟨areaIndex (0, 1, 5), true, ((mkRat (109133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 2, false⟩, [134, 565, 558, 12, 554, 526], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 569, 20, 557, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [134, 569, 20, 557, 134], ⟨areaIndex (0, 4, 6), false, ((mkRat (2127) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [528, 527, 20, 546, 5, 535, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (134231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [61, 43, 571, 541, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (87423) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 2, false⟩, [63, 552, 42, 37, 5, 554, 538], ⟨areaIndex (0, 2, 9), true, ((mkRat (621) 4000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 552, 42, 37, 38, 550, 551], ⟨areaIndex (5, 6, 9), true, ((mkRat (51143) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [64, 572, 43, 37, 566, 12, 567], ⟨areaIndex (0, 5, 9), false, ((mkRat (512447) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 576, 575], ⟨areaIndex (0, 1, 2), true, ((mkRat (346841) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [580, 568, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (285929) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [548, 576, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (366233) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [38, 577, 546], ⟨areaIndex (0, 3, 5), true, ((mkRat (88083) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [563, 12, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (371847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [546, 20, 582], ⟨areaIndex (0, 5, 9), true, ((mkRat (58599) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [579, 36, 38], ⟨areaIndex (2, 3, 5), true, ((mkRat (320231) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 43, 572], ⟨areaIndex (3, 4, 8), true, ((mkRat (439809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [12, 4, 1, 589, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (6821) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 555, 586, 9, 52], ⟨areaIndex (0, 2, 7), true, ((mkRat (59821) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 9⟩), [586, 589, 581, 12, 134], ⟨areaIndex (0, 2, 5), true, ((mkRat (36187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [591, 1, 29, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (35967) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [38, 1, 31, 8, 544, 12, 578], ⟨areaIndex (1, 3, 5), true, ((mkRat (49361) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [596, 20, 38, 4, 31, 79, 583], ⟨areaIndex (1, 3, 6), true, ((mkRat (197907) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [564, 20, 550, 79, 38, 15, 583], ⟨areaIndex (3, 4, 6), true, ((mkRat (107033) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [587, 24, 38, 584, 577, 23, 60], ⟨areaIndex (0, 5, 6), true, ((mkRat (48867) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [595, 594, 8, 23, 1, 590, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (25709) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 574, 559, 38, 20, 573, 566], ⟨areaIndex (6, 7, 9), true, ((mkRat (61277) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [595, 599, 8, 31, 1, 38, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (100649) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [561, 599, 555, 38, 9, 602, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (78461) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 47, 591, 559, 588, 42, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (16113) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 585, 599], ⟨areaIndex (0, 1, 5), false, ((mkRat (95281) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [31, 592, 599], ⟨areaIndex (0, 1, 6), true, ((mkRat (29987) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [600, 594, 12], ⟨areaIndex (0, 2, 4), true, ((mkRat (366293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [38, 577, 599], ⟨areaIndex (0, 3, 5), true, ((mkRat (352357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [602, 12, 599], ⟨areaIndex (0, 4, 6), true, ((mkRat (291383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 601], ⟨areaIndex (0, 7, 9), true, ((mkRat (154277) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [579, 24, 597], ⟨areaIndex (1, 2, 3), true, ((mkRat (212569) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [37, 42, 604], ⟨areaIndex (3, 4, 7), true, ((mkRat (13869) 31250))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [42, 40, 601], ⟨areaIndex (3, 6, 7), true, ((mkRat (154277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [48, 596, 608, 592, 588, 29, 591], ⟨areaIndex (4, 5, 8), true, ((mkRat (92953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [585, 31, 599, 592, 8, 595, 598], ⟨areaIndex (3, 4, 5), true, ((mkRat (270159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [585, 31, 599, 592, 15, 570, 569], ⟨areaIndex (4, 5, 9), true, ((mkRat (56637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [52, 615, 12, 608, 52], ⟨areaIndex (0, 3, 5), false, ((mkRat (19631) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 3, true⟩, [52, 615, 12, 608, 51, 62], ⟨areaIndex (2, 3, 5), false, ((mkRat (604991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 8, true⟩, [617, 38, 599, 577, 588, 591, 614], ⟨areaIndex (4, 6, 8), true, ((mkRat (50587) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [617, 38, 599, 577, 15, 37, 616], ⟨areaIndex (4, 6, 9), true, ((mkRat (216333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 42, 610, 79, 588, 591, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (253937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [134, 620, 20, 609, 8, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (161631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [583, 582, 20, 599, 5, 590, 35], ⟨areaIndex (2, 3, 6), true, ((mkRat (67119) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [618, 38, 36, 623, 5, 617], ⟨areaIndex (0, 3, 6), false, ((mkRat (420763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [63, 604, 42, 37, 38, 602, 603], ⟨areaIndex (5, 6, 9), true, ((mkRat (102299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 8, false⟩, [64, 621, 43, 37, 55, 588], ⟨areaIndex (0, 8, 9), false, ((mkRat (83031) 125000))⟩⟩]⟩,
   ⟨[⟨.endpoint 593 (0, 2, 7) true, [((mkRat (-59821) 200000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 607 (0, 2, 4) true, [((mkRat (-366293) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 10 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 588 (0, 4, 8) false, [((mkRat (-371847) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 611 (1, 2, 3) true, [((mkRat (-212569) 500000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 612 (3, 4, 7) false, [((mkRat (-45119) 31250), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 591 (3, 4, 8) false, [((mkRat (-1439809) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 46 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 29 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 605 (0, 1, 5) false, [((mkRat (95281) 250000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 590 (2, 3, 5) true, [((mkRat (-320231) 1000000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 613 (3, 6, 7) false, [((mkRat (-154277) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 619 (4, 6, 8) true, [((mkRat (-50587) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 606 (0, 1, 6) false, [((mkRat (-29987) 100000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 621 (4, 8, 9) false, [((mkRat (-253937) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 4 (0, 1, 9) false, [((mkRat (-347) 500), []), (1, [0, 12])]⟩,
    ⟨.endpoint 604 (4, 7, 9) false, [((mkRat (-16113) 62500), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 622 (0, 3, 6) true, [((mkRat (-161631) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 624 (0, 3, 6) true, [((mkRat (420763) 1000000), []), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 20 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 596 (1, 3, 5) false, [((mkRat (-49361) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 597 (1, 3, 6) false, [((mkRat (-197907) 1000000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.pentagon ⟨⟨(0, 9, 7, 8, 4), true, ((mkRat (2777) 5000), (mkRat (3049) 10000), (mkRat (3049) 10000)), ⟨.record 610, (mkRat (154277) 500000)⟩, ⟨.record 47, (mkRat (93) 1000)⟩, ⟨.record 46, (mkRat (93) 1000)⟩, ⟨.record 15, (mkRat (347) 500)⟩, ⟨.record 626, (mkRat (83031) 125000)⟩, ⟨.record 588, (mkRat (371847) 1000000)⟩, ⟨.record 68, (mkRat (529763) 1000000)⟩⟩, true, ⟨.record 134, (mkRat (168213) 200000)⟩⟩, [((mkRat (-168213) 200000), [3, 11]), ((mkRat (8671519) 6250000), [3, 13]), ((mkRat (168213) 200000), [10]), ((mkRat (-8671519) 6250000), [10, 13]), ((mkRat (8671519) 6250000), [11, 12]), ((mkRat (-8671519) 6250000), [12])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 41 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 47 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 38 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 610 (0, 7, 9) false, [((mkRat (-154277) 500000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 625 (5, 6, 9) true, [((mkRat (-102299) 1000000), []), (1, [4, 7]), (-1, [4, 13]), (-1, [5, 6]), (1, [5, 12]), (1, [6, 13]), (-1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (339059) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (366293) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (311863) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (75011) 100000))⟩,
    ⟨3, 11, true, ((mkRat (91407) 125000))⟩,
    ⟨4, 10, true, ((mkRat (439853) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (835389) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (350077) 500000))⟩,
    ⟨7, 3, false, ((mkRat (397249) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (115581) 200000))⟩,
    ⟨8, 11, true, ((mkRat (103547) 125000))⟩,
    ⟨9, 0, false, ((mkRat (94881) 100000))⟩,
    ⟨10, 4, false, ((mkRat (549171) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (4819) 10000))⟩,
    ⟨11, 5, false, ((mkRat (701213) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (384113) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (60901) 100000))⟩,
    ⟨14, 7, false, ((mkRat (339743) 500000))⟩,
    ⟨15, 6, true, ((mkRat (19753) 62500))⟩,
    ⟨16, 13, false, ((mkRat (678217) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (258659) 500000))⟩,
    ⟨18, 0, true, ((mkRat (78671) 100000))⟩,
    ⟨18, 12, true, ((mkRat (365721) 500000))⟩,
    ⟨19, 13, false, ((mkRat (63281) 100000))⟩,
    ⟨20, 12, false, ((mkRat (868831) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (191023) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (610691) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (64361) 500000))⟩,
    ⟨24, 7, true, ((mkRat (55259) 250000))⟩,
    ⟨25, 5, false, ((mkRat (669377) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (274799) 500000))⟩,
    ⟨27, 13, false, ((mkRat (303099) 500000))⟩,
    ⟨28, 2, true, ((mkRat (4453) 40000))⟩,
    ⟨2, 2, false, ((mkRat (268741) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (96493) 125000))⟩,
    ⟨29, 3, true, ((mkRat (98017) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (192507) 250000))⟩,
    ⟨30, 10, false, ((mkRat (109919) 125000))⟩,
    ⟨6, 8, true, ((mkRat (28681) 40000))⟩,
    ⟨7, 3, false, ((mkRat (6007) 15625))⟩,
    ⟨7, 10, true, ((mkRat (592921) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (880973) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (862379) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (918991) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (49379) 125000))⟩,
    ⟨11, 4, false, ((mkRat (17349) 50000))⟩,
    ⟨11, 5, false, ((mkRat (644593) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (205517) 500000))⟩,
    ⟨13, 6, false, ((mkRat (299549) 500000))⟩,
    ⟨15, 6, true, ((mkRat (326303) 1000000))⟩,
    ⟨31, 8, true, ((mkRat (37619) 50000))⟩,
    ⟨17, 13, true, ((mkRat (21479) 62500))⟩,
    ⟨18, 0, true, ((mkRat (399387) 500000))⟩,
    ⟨18, 12, true, ((mkRat (94397) 125000))⟩,
    ⟨20, 12, false, ((mkRat (13497) 15625))⟩,
    ⟨32, 7, false, ((mkRat (519063) 1000000))⟩,
    ⟨23, 4, true, ((mkRat (16661) 125000))⟩,
    ⟨24, 7, true, ((mkRat (237481) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (634877) 1000000))⟩,
    ⟨26, 7, false, ((mkRat (254453) 500000))⟩,
    ⟨33, 13, false, ((mkRat (300671) 500000))⟩,
    ⟨34, 7, false, ((mkRat (485981) 1000000))⟩,
    ⟨28, 2, true, ((mkRat (60387) 500000))⟩,
    ⟨2, 2, false, ((mkRat (248509) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (784867) 1000000))⟩,
    ⟨29, 3, true, ((mkRat (101197) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (147313) 200000))⟩,
    ⟨30, 10, false, ((mkRat (27427) 31250))⟩,
    ⟨7, 3, false, ((mkRat (188721) 500000))⟩,
    ⟨7, 10, true, ((mkRat (601419) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (880227) 1000000))⟩,
    ⟨8, 11, true, ((mkRat (886293) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (899881) 1000000))⟩,
    ⟨11, 1, true, ((mkRat (435603) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (148391) 500000))⟩,
    ⟨11, 5, false, ((mkRat (305389) 500000))⟩,
    ⟨12, 1, false, ((mkRat (177647) 250000))⟩,
    ⟨12, 5, true, ((mkRat (217137) 500000))⟩,
    ⟨13, 6, false, ((mkRat (148429) 250000))⟩,
    ⟨15, 6, true, ((mkRat (20827) 62500))⟩,
    ⟨31, 8, true, ((mkRat (771173) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (35747) 100000))⟩,
    ⟨18, 0, true, ((mkRat (803419) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (771213) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (215323) 250000))⟩,
    ⟨32, 7, false, ((mkRat (57469) 125000))⟩,
    ⟨23, 4, true, ((mkRat (136947) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (246281) 1000000))⟩,
    ⟨33, 13, false, ((mkRat (582981) 1000000))⟩],
    [((mkRat (803419) 1000000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (177647) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (136947) 1000000), (mkRat (148391) 500000)), ((mkRat (217137) 500000), (mkRat (305389) 500000)), ((mkRat (20827) 62500), (mkRat (148429) 250000)), ((mkRat (246281) 1000000), (mkRat (57469) 125000)), ((mkRat (771173) 1000000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (771213) 1000000), (mkRat (215323) 250000)), ((mkRat (35747) 100000), (mkRat (582981) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-35857796593) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-9981392851) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-275585742699) 500000000000)),
    .box (0, 7, 9) false ((mkRat (-22318633671) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (-6874369881) 40000000000)),
    .box (1, 2, 9) true ((mkRat (-60544233847) 200000000000)),
    .box (1, 3, 5) false ((mkRat (995574839) 100000000000)),
    .box (1, 3, 6) false ((mkRat (3081512941) 50000000000)),
    .box (1, 3, 9) true ((mkRat (10016111441) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-143053638229) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-127207303257) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-3243521483) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-254012092159) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-234304132241) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-273401587) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (-36331021403) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-44721611351) 250000000000)),
    .box (2, 4, 5) true ((mkRat (16356706967) 250000000000)),
    .box (2, 4, 9) false ((mkRat (-8985735031) 50000000000)),
    .box (2, 5, 7) false ((mkRat (-254685347987) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-195045658137) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-17425109207) 100000000000)),
    .box (2, 6, 7) false ((mkRat (56530816481) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (9522508443) 1000000000000)),
    .box (2, 8, 9) false ((mkRat (43670620431) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-22233810507) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-304107648623) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (1251820241) 200000000000)),
    .box (3, 6, 8) false ((mkRat (-174923988473) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (4060541317) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (11420600769) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-81454828731) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-67557868751) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-83092355423) 500000000000)),
    .box (4, 6, 9) true ((mkRat (-22758285449) 500000000000)),
    .box (5, 6, 7) true ((mkRat (2568736677) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-838190477) 500000000000)),
    .box (5, 6, 9) true ((mkRat (26768274093) 500000000000)),
    .box (5, 7, 9) false ((mkRat (-61758748457) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-25614121323) 200000000000)),
    .box (6, 7, 9) false ((mkRat (20599211779) 500000000000)),
    .box (6, 8, 9) false ((mkRat (-4498729591) 250000000000)),
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(0, 2, 7), [6], 9, ((2, 7, 9), false)⟩ true ((mkRat (156369685869) 250000000000)),
    .capacity ⟨(2, 3, 8), [9], 6, ((2, 6, 8), false)⟩ true ((mkRat (34023171151) 62500000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (803419) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (110025821793) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (619575040487) 1000000000000))),
    (.floor (0, 1, 8) false, ((mkRat (483191451561) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (435603) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (94585528611) 500000000000))),
    (.floor (0, 2, 8) true, ((mkRat (386071889679) 1000000000000))),
    (.floor (0, 2, 9) true, ((mkRat (15571500441) 100000000000))),
    (.floor (0, 3, 4) true, ((mkRat (453101133011) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (180260500981) 500000000000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 9) true, ((mkRat (35857796593) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (606392211911) 1000000000000))),
    (.floor (1, 3, 4) true, ((mkRat (41508973071) 250000000000))),
    (.floor (1, 3, 7) true, ((mkRat (96826624839) 250000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 9) false, ((mkRat (109282403647) 1000000000000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (899881) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (24681036187) 31250000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (193765076563) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (44146878323) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (177647) 250000))),
    (.cap (0, 2, 8) true .box, ((mkRat (177647) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (493889016761) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (393544676049) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (463682110847) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (787973807279) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (82511710841) 100000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (238551880543) 500000000000))),
    (.cap (0, 7, 9) false .box, ((mkRat (241230630487) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (154035350671) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (759453) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (4973212133) 6250000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (231457721831) 500000000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (263626789849) 500000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (140571575413) 250000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (41893997477) 100000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (456269346939) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (682598634759) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (341344987271) 500000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (655448190009) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [23, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (98049) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 18], ⟨areaIndex (0, 1, 6), true, ((mkRat (11841) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [56, 45, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (41509) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [70, 41, 45], ⟨areaIndex (4, 7, 9), false, ((mkRat (496599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [71, 41, 46], ⟨areaIndex (4, 8, 9), false, ((mkRat (49669) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [13, 20, 15, 19, 61], ⟨areaIndex (0, 3, 6), true, ((mkRat (10089) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [25, 28, 23, 29, 65], ⟨areaIndex (1, 2, 4), true, ((mkRat (35127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [36, 0, 27, 6, 56], ⟨areaIndex (1, 2, 3), true, ((mkRat (330551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [41, 13, 45, 11, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (109009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 14, 46, 11, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (358521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [44, 3, 33, 13, 63], ⟨areaIndex (0, 7, 8), true, ((mkRat (32171) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 8, 9⟩), [40, 33, 25, 48, 66], ⟨areaIndex (2, 7, 8), true, ((mkRat (61681) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [82, 4, 30, 14, 64], ⟨areaIndex (0, 4, 8), true, ((mkRat (298821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [41, 5, 31, 81, 59], ⟨areaIndex (1, 3, 9), true, ((mkRat (13387) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 22, 46, 17, 75], ⟨areaIndex (4, 8, 9), true, ((mkRat (108999) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [79, 12, 28, 6, 23, 11, 49], ⟨areaIndex (2, 4, 5), true, ((mkRat (39889) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 7 8 9), [84, 81, 48, 6, 40, 14, 56], ⟨areaIndex (2, 8, 9), true, ((mkRat (127159) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [80, 16, 34, 1, 23, 11, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (99189) 500000))⟩⟩,
    ⟨.relation (.six 0 4 2 3 5 6), [42, 7, 38, 11, 35, 16, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (31851) 100000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [47, 20, 48, 91, 87, 19, 76], ⟨areaIndex (0, 6, 8), true, ((mkRat (11789) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 8), [26, 22, 82, 5, 30, 81, 59], ⟨areaIndex (1, 3, 8), true, ((mkRat (47783) 125000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [90, 20, 42, 5, 32, 81, 60], ⟨areaIndex (1, 3, 6), true, ((mkRat (43289) 200000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 5 6), [34, 20, 42, 10, 38, 81, 60], ⟨areaIndex (2, 3, 6), true, ((mkRat (63617) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [12, 24, 42, 73, 78, 23, 62], ⟨areaIndex (0, 5, 6), true, ((mkRat (137979) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [19, 86, 21, 94, 20, 27, 49], ⟨areaIndex (6, 7, 9), true, ((mkRat (118201) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [92, 86, 22, 94, 20, 93, 49], ⟨areaIndex (6, 8, 9), true, ((mkRat (60321) 500000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 6), [42, 79, 38, 26, 95, 28, 68], ⟨areaIndex (1, 4, 6), true, ((mkRat (96293) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [41, 74, 17, 94, 81, 99, 55], ⟨areaIndex (1, 6, 9), true, ((mkRat (40239) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [83, 41, 48, 11, 21, 82, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (291919) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [26, 96, 11, 32, 1, 42, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (64361) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [27, 96, 13, 32, 3, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (195139) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [93, 96, 14, 32, 4, 42, 49], ⟨areaIndex (5, 6, 8), true, ((mkRat (180271) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [86, 96, 81, 32, 5, 42, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (4427) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [11, 48, 82, 21, 85, 45, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (114353) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 87, 26, 101, 1, 46, 55], ⟨areaIndex (1, 8, 9), true, ((mkRat (47027) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 96], ⟨areaIndex (0, 1, 6), true, ((mkRat (85251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [100, 51, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (240433) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [88, 8, 16], ⟨areaIndex (0, 2, 4), true, ((mkRat (441727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [82, 11, 57], ⟨areaIndex (0, 4, 8), true, ((mkRat (337359) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [42, 78, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (392403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [102, 16, 96], ⟨areaIndex (0, 4, 6), true, ((mkRat (359701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [96, 20, 105], ⟨areaIndex (0, 5, 9), true, ((mkRat (170827) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 97], ⟨areaIndex (0, 7, 9), true, ((mkRat (304201) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [95, 24, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (436679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 86, 107], ⟨areaIndex (1, 3, 8), true, ((mkRat (435231) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [95, 38, 42], ⟨areaIndex (2, 3, 5), true, ((mkRat (156617) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [37, 89, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (313159) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 8)), [38, 39, 104], ⟨areaIndex (2, 5, 8), true, ((mkRat (366271) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 45, 106], ⟨areaIndex (3, 4, 7), true, ((mkRat (207353) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 46, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (201999) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [45, 43, 97], ⟨areaIndex (3, 6, 7), true, ((mkRat (304201) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [46, 43, 98], ⟨areaIndex (3, 6, 8), true, ((mkRat (153321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [49, 94, 78, 108, 5, 86], ⟨areaIndex (1, 6, 9), true, ((mkRat (51877) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [49, 94, 78, 108, 11, 26], ⟨areaIndex (3, 4, 6), true, ((mkRat (247749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [49, 94, 78, 108, 17, 31, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (240477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [109, 32, 96, 2, 5, 125], ⟨areaIndex (1, 5, 9), true, ((mkRat (181699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [109, 32, 96, 2, 11, 26, 126], ⟨areaIndex (3, 4, 5), true, ((mkRat (327881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [109, 32, 96, 2, 17, 31, 127], ⟨areaIndex (4, 5, 9), true, ((mkRat (50477) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 2, false⟩, [51, 125, 20, 108, 73, 10], ⟨areaIndex (0, 2, 6), true, ((mkRat (115569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [51, 125, 20, 108, 0, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (48081) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [51, 125, 20, 108, 1, 59], ⟨areaIndex (0, 4, 6), false, ((mkRat (247021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 7, 9, true⟩, [54, 39, 92, 131, 115, 40, 48], ⟨areaIndex (6, 7, 9), true, ((mkRat (120641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [55, 129, 16, 112, 55], ⟨areaIndex (0, 3, 5), false, ((mkRat (283449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [55, 129, 16, 112, 14, 58], ⟨areaIndex (0, 5, 8), false, ((mkRat (386887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [55, 129, 16, 112, 81, 59], ⟨areaIndex (0, 5, 9), false, ((mkRat (226509) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [55, 129, 16, 112, 83, 44, 47], ⟨areaIndex (5, 7, 8), true, ((mkRat (115523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [135, 42, 96, 132, 5, 86, 128], ⟨areaIndex (1, 6, 9), true, ((mkRat (228687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [135, 42, 96, 132, 17, 41, 130], ⟨areaIndex (4, 6, 9), true, ((mkRat (122833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 0, 8, true⟩, [56, 123, 19, 132, 14, 83], ⟨areaIndex (0, 6, 8), true, ((mkRat (24261) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 4, true⟩, [56, 45, 115, 81, 1, 26, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (121227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [56, 45, 115, 81, 4, 117, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (67843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [56, 45, 115, 81, 111, 122, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (242069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [133, 102, 96, 16, 13, 121, 123], ⟨areaIndex (3, 5, 7), true, ((mkRat (3493) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [133, 102, 96, 16, 14, 122, 124], ⟨areaIndex (3, 5, 8), true, ((mkRat (434757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [133, 102, 96, 16, 81, 41, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (125573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [133, 102, 96, 16, 115, 106, 134], ⟨areaIndex (5, 7, 9), true, ((mkRat (24831) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 1, true⟩, [59, 130, 114, 16, 1, 5], ⟨areaIndex (0, 1, 5), true, ((mkRat (116729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [59, 130, 114, 16, 49, 26, 86], ⟨areaIndex (1, 3, 5), false, ((mkRat (345023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [59, 130, 114, 16, 55, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (114239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [59, 140, 20, 113, 11, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (197181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [59, 140, 20, 113, 59], ⟨areaIndex (0, 4, 6), false, ((mkRat (121613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 3, false⟩, [59, 140, 20, 113, 49, 26, 86], ⟨areaIndex (1, 3, 6), false, ((mkRat (8519) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [137, 105, 20, 96, 6, 118, 37], ⟨areaIndex (2, 3, 6), true, ((mkRat (138211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 3, 8, false⟩, [137, 105, 20, 96, 14, 146, 46], ⟨areaIndex (3, 6, 8), true, ((mkRat (309987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 7, 8, false⟩, [137, 105, 20, 96, 83, 138, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (114201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 2, 3, false⟩, [64, 46, 143, 86, 116, 119], ⟨areaIndex (2, 3, 9), true, ((mkRat (18637) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [68, 42, 38, 155, 6, 135], ⟨areaIndex (0, 3, 6), false, ((mkRat (294563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [68, 42, 38, 155, 79, 26, 28], ⟨areaIndex (1, 4, 6), true, ((mkRat (119759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 9, 5, 8, true⟩, [69, 45, 40, 158, 120, 146, 138], ⟨areaIndex (5, 8, 9), true, ((mkRat (2317) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 7), 9, 6, 8, true⟩, [69, 45, 40, 158, 39, 156, 157], ⟨areaIndex (6, 8, 9), true, ((mkRat (141557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [70, 106, 45, 41, 42, 102, 103], ⟨areaIndex (5, 6, 9), true, ((mkRat (55891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 2, false⟩, [71, 144, 46, 41, 6, 110, 9], ⟨areaIndex (0, 2, 9), true, ((mkRat (180429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [71, 144, 46, 41, 135, 16, 136], ⟨areaIndex (0, 5, 9), false, ((mkRat (452481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 7, false⟩, [71, 144, 46, 41, 63, 29, 33], ⟨areaIndex (1, 7, 9), false, ((mkRat (527201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, false⟩, [71, 144, 46, 41, 70, 47], ⟨areaIndex (4, 7, 9), false, ((mkRat (96791) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 2, 3, false⟩, [72, 148, 45, 147, 118, 36], ⟨areaIndex (2, 3, 9), true, ((mkRat (19579) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 149, 96], ⟨areaIndex (0, 1, 6), true, ((mkRat (86927) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [51, 139, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (226687) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [42, 152, 96], ⟨areaIndex (0, 3, 5), true, ((mkRat (1338) 3125))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [96, 20, 163], ⟨areaIndex (0, 5, 9), true, ((mkRat (342761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [19, 20, 134], ⟨areaIndex (0, 7, 9), true, ((mkRat (306641) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [141, 20, 162], ⟨areaIndex (0, 8, 9), true, ((mkRat (177931) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [155, 24, 94], ⟨areaIndex (1, 2, 3), true, ((mkRat (55957) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [46, 86, 143], ⟨areaIndex (1, 3, 8), true, ((mkRat (117867) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [155, 38, 42], ⟨areaIndex (2, 3, 5), true, ((mkRat (324211) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 7) 9), [168, 40, 45], ⟨areaIndex (2, 3, 7), true, ((mkRat (56779) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (428069) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [46, 147, 161], ⟨areaIndex (3, 5, 8), true, ((mkRat (450273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [16, 5, 1, 172, 59], ⟨areaIndex (0, 1, 5), true, ((mkRat (58427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [94, 181, 32, 0, 170], ⟨areaIndex (1, 3, 5), true, ((mkRat (220591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 4, 5⟩), [175, 28, 23, 26, 150], ⟨areaIndex (1, 2, 4), true, ((mkRat (82709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [121, 0, 26, 13, 55], ⟨areaIndex (1, 3, 7), true, ((mkRat (453959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 26, 81, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (112289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 9⟩), [178, 147, 177, 45, 72], ⟨areaIndex (2, 3, 9), true, ((mkRat (100391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [182, 16, 28, 171, 151], ⟨areaIndex (0, 1, 5), true, ((mkRat (66017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 8, 9⟩), [40, 33, 25, 48, 166], ⟨areaIndex (2, 7, 8), true, ((mkRat (987) 8000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [42, 1, 32, 11, 94, 16, 153], ⟨areaIndex (1, 3, 5), true, ((mkRat (232407) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [44, 169, 33, 152, 176, 19, 63], ⟨areaIndex (0, 6, 8), true, ((mkRat (124459) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [176, 20, 46, 169, 185, 190, 159], ⟨areaIndex (1, 8, 9), true, ((mkRat (76519) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [47, 152, 44, 113, 179, 19, 70], ⟨areaIndex (0, 6, 8), true, ((mkRat (134193) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [121, 20, 45, 113, 41, 19, 159], ⟨areaIndex (4, 7, 9), true, ((mkRat (273859) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [179, 20, 46, 113, 41, 192, 159], ⟨areaIndex (4, 8, 9), true, ((mkRat (291083) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [47, 20, 48, 113, 194, 19, 167], ⟨areaIndex (0, 6, 8), true, ((mkRat (14293) 100000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [189, 20, 42, 5, 32, 81, 165], ⟨areaIndex (1, 3, 6), true, ((mkRat (235217) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 5 6), [177, 20, 42, 164, 38, 81, 165], ⟨areaIndex (2, 3, 6), true, ((mkRat (14853) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 4 5), [11, 23, 16, 175, 171, 183, 151], ⟨areaIndex (0, 1, 2), true, ((mkRat (107633) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [171, 24, 42, 198, 152, 23, 62], ⟨areaIndex (0, 5, 6), true, ((mkRat (39843) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [11, 32, 16, 196, 171, 160, 170], ⟨areaIndex (3, 4, 5), true, ((mkRat (86809) 250000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 6 9), [169, 147, 20, 189, 5, 42, 135], ⟨areaIndex (1, 6, 9), true, ((mkRat (114499) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 9), [19, 147, 173, 42, 20, 145, 135], ⟨areaIndex (6, 7, 9), true, ((mkRat (142533) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [195, 147, 174, 42, 20, 180, 135], ⟨areaIndex (6, 8, 9), true, ((mkRat (163907) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 2 7 8 9), [188, 147, 48, 177, 40, 180, 72], ⟨areaIndex (2, 8, 9), true, ((mkRat (66763) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 2 5), [198, 42, 23, 152, 187, 197, 154], ⟨areaIndex (0, 2, 5), true, ((mkRat (45773) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [26, 199, 11, 32, 1, 42, 49], ⟨areaIndex (4, 5, 6), true, ((mkRat (13267) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 7), [184, 199, 13, 32, 3, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (216151) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 9), [185, 199, 81, 32, 5, 42, 49], ⟨areaIndex (5, 6, 9), true, ((mkRat (114141) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 3), [198, 43, 175, 20, 6, 201, 49], ⟨areaIndex (2, 6, 9), true, ((mkRat (14303) 125000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [11, 208, 200, 20, 16, 43, 135], ⟨areaIndex (4, 6, 9), true, ((mkRat (127339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 205, 187], ⟨areaIndex (0, 1, 2), true, ((mkRat (453899) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 187, 199], ⟨areaIndex (0, 1, 6), true, ((mkRat (192203) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [201, 51, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (453063) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [201, 212, 20], ⟨areaIndex (0, 1, 9), true, ((mkRat (176601) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [51, 212, 20], ⟨areaIndex (1, 6, 9), false, ((mkRat (59531) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [42, 152, 199], ⟨areaIndex (0, 3, 5), true, ((mkRat (449553) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [206, 16, 199], ⟨areaIndex (0, 4, 6), true, ((mkRat (192521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [210, 217, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (9159) 12500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [199, 20, 208], ⟨areaIndex (0, 5, 9), true, ((mkRat (366513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [19, 20, 202], ⟨areaIndex (0, 7, 9), true, ((mkRat (328533) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [195, 20, 203], ⟨areaIndex (0, 8, 9), true, ((mkRat (399837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [197, 24, 196], ⟨areaIndex (1, 2, 3), true, ((mkRat (476747) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 185, 191], ⟨areaIndex (1, 3, 8), true, ((mkRat (102273) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [197, 38, 42], ⟨areaIndex (2, 3, 5), true, ((mkRat (33453) 100000))⟩⟩,
    ⟨.relation (.affine (2, 3, 7, 9)), [186, 40, 45], ⟨areaIndex (2, 3, 7), true, ((mkRat (286391) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [38, 209, 208], ⟨areaIndex (2, 5, 9), true, ((mkRat (64313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 9, true⟩, [49, 189, 216, 187, 51, 81], ⟨areaIndex (0, 5, 9), false, ((mkRat (214591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 3, true⟩, [49, 196, 152, 212, 49], ⟨areaIndex (0, 3, 6), false, ((mkRat (140129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 1, 9, true⟩, [49, 196, 152, 212, 214, 185], ⟨areaIndex (1, 6, 9), true, ((mkRat (232611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [49, 196, 152, 212, 218, 142, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (266399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 3, true⟩, [213, 32, 199, 187, 49, 228], ⟨areaIndex (0, 3, 5), false, ((mkRat (53459) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 0, 8, true⟩, [213, 32, 199, 187, 50, 195], ⟨areaIndex (0, 5, 8), false, ((mkRat (177927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 1, 9, true⟩, [213, 32, 199, 187, 214, 229], ⟨areaIndex (1, 5, 9), true, ((mkRat (212791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [213, 32, 199, 187, 218, 142, 230], ⟨areaIndex (4, 5, 9), true, ((mkRat (144527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 6, 9, true⟩, [213, 32, 199, 187, 20, 215], ⟨areaIndex (5, 6, 9), false, ((mkRat (65361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 2, false⟩, [51, 233, 219, 187, 211, 164], ⟨areaIndex (0, 2, 5), true, ((mkRat (245377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 1, 3, false⟩, [51, 233, 219, 187, 49, 185], ⟨areaIndex (1, 3, 5), false, ((mkRat (75479) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 1, 9, false⟩, [51, 233, 219, 187, 51], ⟨areaIndex (1, 5, 9), false, ((mkRat (138257) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 3, false⟩, [51, 229, 20, 212, 0, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (51133) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [51, 229, 20, 212, 1, 59], ⟨areaIndex (0, 4, 6), false, ((mkRat (233659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 1, 3, false⟩, [51, 229, 20, 212, 49, 185], ⟨areaIndex (1, 3, 6), false, ((mkRat (289899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [231, 42, 199, 239, 214, 185, 233], ⟨areaIndex (1, 6, 9), true, ((mkRat (50819) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [231, 42, 199, 239, 218, 41, 234], ⟨areaIndex (4, 6, 9), true, ((mkRat (139649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [56, 45, 220, 81, 4, 223, 33], ⟨areaIndex (1, 8, 9), true, ((mkRat (31373) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [57, 46, 221, 81, 1, 26, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (124489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [240, 206, 199, 16, 81, 41, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (32123) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 7, 9, true⟩, [240, 206, 199, 16, 220, 193, 202], ⟨areaIndex (5, 7, 9), true, ((mkRat (60031) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 8, false⟩, [59, 234, 219, 16, 50, 30, 67], ⟨areaIndex (1, 5, 8), false, ((mkRat (372019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [59, 234, 219, 16, 55, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (106799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 8, false⟩, [59, 234, 219, 16, 58, 77], ⟨areaIndex (4, 5, 8), false, ((mkRat (405129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 9, false⟩, [59, 234, 219, 16, 59], ⟨areaIndex (4, 5, 9), false, ((mkRat (73121) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 9, false⟩, [227, 208, 20, 199, 164, 226], ⟨areaIndex (2, 6, 9), true, ((mkRat (23533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 4, 5, true⟩, [227, 208, 20, 199, 16, 251], ⟨areaIndex (4, 5, 6), false, ((mkRat (2569) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 4, 5, true⟩, [64, 46, 244, 185, 28, 249, 250], ⟨areaIndex (4, 5, 9), false, ((mkRat (90821) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [70, 193, 45, 41, 42, 206, 207], ⟨areaIndex (5, 6, 9), true, ((mkRat (115183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 5, false⟩, [71, 194, 46, 41, 231, 16, 232], ⟨areaIndex (0, 5, 9), false, ((mkRat (106187) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 2, 3, false⟩, [72, 247, 45, 246, 224, 225], ⟨areaIndex (2, 3, 9), true, ((mkRat (12951) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [23, 236, 187], ⟨areaIndex (0, 1, 2), true, ((mkRat (470411) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [196, 239, 212], ⟨areaIndex (0, 1, 3), true, ((mkRat (164831) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [242, 212, 20], ⟨areaIndex (0, 1, 9), true, ((mkRat (731501) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [51, 242, 20], ⟨areaIndex (0, 1, 6), false, ((mkRat (213983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [42, 239, 199], ⟨areaIndex (0, 3, 5), true, ((mkRat (57113) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [46, 81, 221], ⟨areaIndex (0, 3, 8), true, ((mkRat (142171) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [243, 217, 20], ⟨areaIndex (0, 4, 9), true, ((mkRat (37867) 50000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [199, 20, 255], ⟨areaIndex (0, 5, 9), true, ((mkRat (73511) 200000))⟩⟩,
    ⟨.relation (.fan (0, 5, 9) 6), [256, 20, 255], ⟨areaIndex (0, 5, 6), false, ((mkRat (43313) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [252, 24, 242], ⟨areaIndex (1, 2, 9), true, ((mkRat (11619) 25000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [46, 185, 244], ⟨areaIndex (1, 3, 8), true, ((mkRat (519019) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [257, 204, 46], ⟨areaIndex (2, 3, 8), true, ((mkRat (165067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 9⟩), [6, 260, 81, 258, 49], ⟨areaIndex (0, 2, 9), true, ((mkRat (94783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 6, 9⟩), [270, 212, 258, 20, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (150463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [81, 212, 259, 20, 51], ⟨areaIndex (0, 3, 6), true, ((mkRat (207021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [196, 187, 32, 259, 261], ⟨areaIndex (1, 3, 5), true, ((mkRat (125831) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 9⟩), [267, 28, 23, 245, 238], ⟨areaIndex (1, 2, 4), true, ((mkRat (99091) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 5, 8⟩), [268, 28, 273, 30, 248], ⟨areaIndex (1, 3, 4), true, ((mkRat (9633) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 259, 275, 81, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (120117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 263, 46, 11, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (55071) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 8, 9⟩), [269, 276, 46, 222, 64], ⟨areaIndex (2, 3, 9), true, ((mkRat (21111) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [273, 16, 28, 262, 249], ⟨areaIndex (0, 1, 5), true, ((mkRat (154253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [42, 279, 32, 262, 237], ⟨areaIndex (0, 5, 6), true, ((mkRat (5883) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 6⟩), [28, 280, 32, 16, 253], ⟨areaIndex (0, 1, 5), true, ((mkRat (159089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 6, 9⟩), [32, 265, 281, 255, 266], ⟨areaIndex (1, 5, 9), true, ((mkRat (242453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 6, 9⟩), [246, 32, 42, 282, 235], ⟨areaIndex (1, 3, 5), true, ((mkRat (131951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 5⟩), [38, 272, 42, 271, 266], ⟨areaIndex (2, 3, 6), true, ((mkRat (30703) 200000))⟩⟩,
    ⟨.relation (.six 0 1 2 3 5 6), [42, 258, 38, 259, 284, 281, 261], ⟨areaIndex (2, 3, 5), true, ((mkRat (21149) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [283, 20, 42, 260, 32, 277, 241], ⟨areaIndex (0, 5, 9), true, ((mkRat (194997) 500000))⟩⟩,
    ⟨.relation (.six 0 9 2 3 5 6), [285, 20, 42, 270, 38, 277, 256], ⟨areaIndex (2, 3, 6), true, ((mkRat (40957) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 9), [16, 267, 286, 274, 264, 23, 254], ⟨areaIndex (0, 1, 2), true, ((mkRat (65701) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 9), [255, 288, 20, 23, 286, 24, 266], ⟨areaIndex (1, 2, 9), true, ((mkRat (121741) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 9), [43, 281, 20, 283, 277, 32, 238], ⟨areaIndex (0, 3, 6), true, ((mkRat (6761) 31250))⟩⟩,
    ⟨.relation (.six 3 6 0 1 2 5), [288, 42, 23, 290, 281, 287, 241], ⟨areaIndex (0, 2, 5), true, ((mkRat (163963) 500000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 9), [278, 32, 276, 38, 289, 42, 235], ⟨areaIndex (1, 2, 3), true, ((mkRat (506993) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 3)), [292, 52, 49], ⟨areaIndex (0, 1, 2), false, ((mkRat (142369) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [23, 291, 281], ⟨areaIndex (0, 1, 2), true, ((mkRat (116003) 200000))⟩⟩]⟩, .interval 294 293⟩

def bittt_node_rmpppmmmmpmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmpmStage0Facts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmmmpmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts0
theorem bittt_node_rmpppmmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts0 bittt_node_rmpppmmmmpmStage0SignData1 = some bittt_node_rmpppmmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts1
theorem bittt_node_rmpppmmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts1 bittt_node_rmpppmmmmpmStage0SignData2 = some bittt_node_rmpppmmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts2
theorem bittt_node_rmpppmmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts2 bittt_node_rmpppmmmmpmStage0SignData3 = some bittt_node_rmpppmmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts3
theorem bittt_node_rmpppmmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts3 bittt_node_rmpppmmmmpmStage0SignData4 = some bittt_node_rmpppmmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmpmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts4
theorem bittt_node_rmpppmmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts4 bittt_node_rmpppmmmmpmStage0SignData5 = some bittt_node_rmpppmmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmpmStage0.signs.drop 40).take 3
def bittt_node_rmpppmmmmpmStage0Facts6 : List SFact := bittt_node_rmpppmmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmStage0Facts5
theorem bittt_node_rmpppmmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts5 bittt_node_rmpppmmmmpmStage0SignData6 = some bittt_node_rmpppmmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts0 bittt_node_rmpppmmmmpmStage0.signs = some bittt_node_rmpppmmmmpmStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmpmStage0SignData1 ++ (bittt_node_rmpppmmmmpmStage0SignData2 ++ (bittt_node_rmpppmmmmpmStage0SignData3 ++ (bittt_node_rmpppmmmmpmStage0SignData4 ++ (bittt_node_rmpppmmmmpmStage0SignData5 ++ (bittt_node_rmpppmmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts0 steps = some bittt_node_rmpppmmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmpmStage0Signs5_checked (bittt_node_rmpppmmmmpmStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Seeds_checked : bittt_node_rmpppmmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpmStage0Seeds0_checked, bittt_node_rmpppmmmmpmStage0Seeds1_checked, bittt_node_rmpppmmmmpmStage0Seeds2_checked, bittt_node_rmpppmmmmpmStage0Seeds3_checked, bittt_node_rmpppmmmmpmStage0Seeds4_checked, bittt_node_rmpppmmmmpmStage0Seeds5_checked, bittt_node_rmpppmmmmpmStage0Seeds6_checked, bittt_node_rmpppmmmmpmStage0Seeds7_checked, bittt_node_rmpppmmmmpmStage0Seeds8_checked]

def bittt_node_rmpppmmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (209360021) 500000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨29, true, ((mkRat (94868889987) 1000000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (279) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨19, false, ((mkRat (441077) 500000))⟩,
    ⟨23, false, ((mkRat (91249) 226750))⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨49, false, ((mkRat (853009567) 1000000000))⟩,
    ⟨59, false, ((mkRat (65667099763) 100000000000))⟩,
    ⟨79, false, ((mkRat (589124739957) 1000000000000))⟩,
    ⟨123, false, ((mkRat (185730188773) 226750000000))⟩,
    ⟨138, false, ((mkRat (418087277) 500000000))⟩,
    ⟨234, false, ((mkRat (177244031773) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨16, false, ((mkRat (348077) 500000))⟩,
    ⟨39, false, ((mkRat (9081) 20000))⟩,
    ⟨46, false, ((mkRat (66701) 100000))⟩,
    ⟨489, false, ((mkRat (529763) 1000000))⟩,
    ⟨15, true, ((mkRat (53041) 500000))⟩,
    ⟨27, true, ((mkRat (119049) 500000))⟩,
    ⟨28, true, ((mkRat (119049) 500000))⟩,
    ⟨25, true, ((mkRat (54679) 500000))⟩,
    ⟨35, true, ((mkRat (35531) 125000))⟩,
    ⟨36, true, ((mkRat (31059) 250000))⟩,
    ⟨135, true, ((mkRat (106883) 1000000))⟩,
    ⟨136, true, ((mkRat (50151) 500000))⟩,
    ⟨347, true, ((mkRat (1569) 5000))⟩,
    ⟨348, true, ((mkRat (1569) 5000))⟩,
    ⟨39, true, ((mkRat (99531) 500000))⟩,
    ⟨134, true, ((mkRat (129681) 1000000))⟩,
    ⟨139, true, ((mkRat (48683) 500000))⟩,
    ⟨189, true, ((mkRat (8079) 40000))⟩,
    ⟨479, true, ((mkRat (199293) 1000000))⟩,
    ⟨489, true, ((mkRat (199293) 1000000))⟩,
    ⟨29, true, ((mkRat (24041) 250000))⟩,
    ⟨135, true, ((mkRat (719) 5000))⟩,
    ⟨345, true, ((mkRat (175129) 1000000))⟩,
    ⟨137, true, ((mkRat (319423) 1000000))⟩,
    ⟨136, true, ((mkRat (146843) 1000000))⟩,
    ⟨346, true, ((mkRat (1891) 12500))⟩,
    ⟨158, true, ((mkRat (69577) 500000))⟩,
    ⟨159, true, ((mkRat (129293) 1000000))⟩,
    ⟨169, true, ((mkRat (29529) 200000))⟩,
    ⟨245, true, ((mkRat (118067) 1000000))⟩,
    ⟨458, true, ((mkRat (99843) 1000000))⟩,
    ⟨456, true, ((mkRat (12331) 125000))⟩,
    ⟨567, true, ((mkRat (133189) 1000000))⟩,
    ⟨569, true, ((mkRat (93637) 1000000))⟩,
    ⟨16, true, ((mkRat (146041) 500000))⟩,
    ⟨18, true, ((mkRat (84559) 250000))⟩,
    ⟨16, false, ((mkRat (641509) 1000000))⟩,
    ⟨24, true, ((mkRat (12817) 40000))⟩,
    ⟨35, true, ((mkRat (77559) 250000))⟩,
    ⟨79, false, ((mkRat (133497) 250000))⟩,
    ⟨46, true, ((mkRat (35581) 125000))⟩,
    ⟨48, true, ((mkRat (285843) 1000000))⟩,
    ⟨59, true, ((mkRat (279637) 1000000))⟩,
    ⟨138, true, ((mkRat (392341) 1000000))⟩,
    ⟨347, true, ((mkRat (385293) 1000000))⟩,
    ⟨348, true, ((mkRat (385293) 1000000))⟩,
    ⟨458, true, ((mkRat (151737) 1000000))⟩,
    ⟨469, true, ((mkRat (45313) 250000))⟩,
    ⟨345, true, ((mkRat (117973) 500000))⟩,
    ⟨459, true, ((mkRat (194721) 1000000))⟩,
    ⟨36, true, ((mkRat (139073) 1000000))⟩,
    ⟨46, false, ((mkRat (610511) 1000000))⟩,
    ⟨35, false, ((mkRat (132481) 200000))⟩,
    ⟨58, false, ((mkRat (121711) 250000))⟩,
    ⟨59, false, ((mkRat (275647) 500000))⟩,
    ⟨169, true, ((mkRat (37567) 200000))⟩,
    ⟨469, true, ((mkRat (39747) 200000))⟩,
    ⟨149, true, ((mkRat (105389) 1000000))⟩,
    ⟨189, true, ((mkRat (13857) 62500))⟩,
    ⟨489, true, ((mkRat (213433) 1000000))⟩,
    ⟨357, true, ((mkRat (45281) 125000))⟩,
    ⟨359, true, ((mkRat (110137) 1000000))⟩,
    ⟨25, true, ((mkRat (115527) 1000000))⟩,
    ⟨135, false, ((mkRat (510023) 1000000))⟩,
    ⟨36, true, ((mkRat (39449) 250000))⟩,
    ⟨236, true, ((mkRat (124377) 1000000))⟩,
    ⟨19, false, ((mkRat (875057) 1000000))⟩,
    ⟨29, true, ((mkRat (70701) 500000))⟩,
    ⟨569, true, ((mkRat (19791) 200000))⟩,
    ⟨49, false, ((mkRat (168213) 200000))⟩,
    ⟨59, false, ((mkRat (135361) 250000))⟩,
    ⟨47, true, ((mkRat (406833) 1000000))⟩,
    ⟨16, false, ((mkRat (297111) 500000))⟩,
    ⟨24, true, ((mkRat (163297) 500000))⟩,
    ⟨35, true, ((mkRat (85949) 250000))⟩,
    ⟨48, true, ((mkRat (337737) 1000000))⟩,
    ⟨46, false, ((mkRat (54933) 100000))⟩,
    ⟨59, true, ((mkRat (56991) 200000))⟩,
    ⟨235, true, ((mkRat (310377) 1000000))⟩,
    ⟨348, true, ((mkRat (399433) 1000000))⟩,
    ⟨15, true, ((mkRat (108247) 1000000))⟩,
    ⟨27, true, ((mkRat (266799) 1000000))⟩,
    ⟨36, true, ((mkRat (160037) 1000000))⟩,
    ⟨134, true, ((mkRat (69661) 500000))⟩,
    ⟨25, true, ((mkRat (128563) 1000000))⟩,
    ⟨139, true, ((mkRat (101681) 1000000))⟩,
    ⟨135, true, ((mkRat (36497) 200000))⟩,
    ⟨159, true, ((mkRat (41511) 250000))⟩,
    ⟨136, true, ((mkRat (184739) 1000000))⟩,
    ⟨346, true, ((mkRat (97999) 500000))⟩,
    ⟨158, true, ((mkRat (170889) 1000000))⟩,
    ⟨245, true, ((mkRat (31179) 250000))⟩,
    ⟨679, true, ((mkRat (26373) 250000))⟩,
    ⟨456, true, ((mkRat (19909) 200000))⟩,
    ⟨567, true, ((mkRat (143997) 1000000))⟩,
    ⟨479, true, ((mkRat (114667) 500000))⟩,
    ⟨16, true, ((mkRat (294247) 1000000))⟩,
    ⟨18, true, ((mkRat (46517) 125000))⟩,
    ⟨24, true, ((mkRat (346279) 1000000))⟩,
    ⟨35, true, ((mkRat (346037) 1000000))⟩,
    ⟨46, true, ((mkRat (57109) 200000))⟩,
    ⟨79, true, ((mkRat (72873) 250000))⟩,
    ⟨138, true, ((mkRat (416393) 1000000))⟩,
    ⟨347, true, ((mkRat (207667) 500000))⟩,
    ⟨367, true, ((mkRat (72873) 250000))⟩,
    ⟨57, true, ((mkRat (136213) 1000000))⟩,
    ⟨457, true, ((mkRat (185161) 1000000))⟩,
    ⟨458, true, ((mkRat (170831) 1000000))⟩,
    ⟨469, true, ((mkRat (20601) 100000))⟩,
    ⟨345, true, ((mkRat (259003) 1000000))⟩,
    ⟨459, true, ((mkRat (1349) 6250))⟩,
    ⟨35, false, ((mkRat (159837) 250000))⟩,
    ⟨58, false, ((mkRat (29227) 62500))⟩,
    ⟨59, false, ((mkRat (523751) 1000000))⟩,
    ⟨169, true, ((mkRat (203951) 1000000))⟩,
    ⟨469, true, ((mkRat (21117) 100000))⟩,
    ⟨149, true, ((mkRat (21869) 200000))⟩,
    ⟨189, true, ((mkRat (238543) 1000000))⟩,
    ⟨489, true, ((mkRat (114343) 500000))⟩,
    ⟨357, true, ((mkRat (385397) 1000000))⟩,
    ⟨359, true, ((mkRat (112219) 1000000))⟩,
    ⟨25, true, ((mkRat (26591) 200000))⟩,
    ⟨36, true, ((mkRat (160249) 1000000))⟩,
    ⟨46, false, ((mkRat (107379) 200000))⟩,
    ⟨236, true, ((mkRat (65799) 500000))⟩,
    ⟨19, false, ((mkRat (874449) 1000000))⟩,
    ⟨29, true, ((mkRat (14849) 100000))⟩,
    ⟨569, true, ((mkRat (25119) 250000))⟩,
    ⟨59, false, ((mkRat (260941) 500000))⟩,
    ⟨12, true, ((mkRat (167101) 500000))⟩,
    ⟨16, false, ((mkRat (288749) 500000))⟩,
    ⟨24, true, ((mkRat (350671) 1000000))⟩,
    ⟨35, true, ((mkRat (346249) 1000000))⟩,
    ⟨47, true, ((mkRat (207187) 500000))⟩,
    ⟨48, true, ((mkRat (356831) 1000000))⟩,
    ⟨59, true, ((mkRat (71619) 250000))⟩,
    ⟨235, true, ((mkRat (158799) 500000))⟩,
    ⟨348, true, ((mkRat (207343) 500000))⟩,
    ⟨15, true, ((mkRat (21683) 200000))⟩,
    ⟨27, true, ((mkRat (284361) 1000000))⟩,
    ⟨25, true, ((mkRat (135861) 1000000))⟩,
    ⟨134, true, ((mkRat (141039) 1000000))⟩,
    ⟨139, true, ((mkRat (51309) 500000))⟩,
    ⟨135, true, ((mkRat (48319) 250000))⟩,
    ⟨159, true, ((mkRat (34589) 200000))⟩,
    ⟨136, true, ((mkRat (96793) 500000))⟩,
    ⟨346, true, ((mkRat (41559) 200000))⟩,
    ⟨56, true, ((mkRat (23863) 250000))⟩,
    ⟨158, true, ((mkRat (22503) 125000))⟩,
    ⟨245, true, ((mkRat (126637) 1000000))⟩,
    ⟨679, true, ((mkRat (3587) 31250))⟩,
    ⟨456, true, ((mkRat (2001) 20000))⟩,
    ⟨567, true, ((mkRat (148903) 1000000))⟩,
    ⟨479, true, ((mkRat (12049) 50000))⟩,
    ⟨16, true, ((mkRat (296867) 1000000))⟩,
    ⟨18, true, ((mkRat (381439) 1000000))⟩,
    ⟨24, true, ((mkRat (177749) 500000))⟩,
    ⟨47, true, ((mkRat (213671) 500000))⟩,
    ⟨35, true, ((mkRat (348701) 1000000))⟩,
    ⟨46, true, ((mkRat (144251) 500000))⟩,
    ⟨59, true, ((mkRat (9029) 31250))⟩,
    ⟨79, true, ((mkRat (18799) 62500))⟩,
    ⟨138, true, ((mkRat (434161) 1000000))⟩,
    ⟨347, true, ((mkRat (21349) 50000))⟩,
    ⟨367, true, ((mkRat (18799) 62500))⟩,
    ⟨458, true, ((mkRat (178867) 1000000))⟩,
    ⟨469, true, ((mkRat (52991) 250000))⟩,
    ⟨345, true, ((mkRat (132909) 500000))⟩,
    ⟨459, true, ((mkRat (111381) 500000))⟩,
    ⟨35, false, ((mkRat (632533) 1000000))⟩,
    ⟨58, false, ((mkRat (461953) 1000000))⟩,
    ⟨59, false, ((mkRat (517969) 1000000))⟩,
    ⟨169, true, ((mkRat (25923) 125000))⟩,
    ⟨469, true, ((mkRat (107119) 500000))⟩,
    ⟨149, true, ((mkRat (27623) 250000))⟩,
    ⟨189, true, ((mkRat (124849) 500000))⟩,
    ⟨489, true, ((mkRat (59959) 250000))⟩,
    ⟨357, true, ((mkRat (79299) 200000))⟩,
    ⟨359, true, ((mkRat (28191) 250000))⟩,
    ⟨15, true, ((mkRat (54343) 500000))⟩,
    ⟨25, true, ((mkRat (69271) 500000))⟩,
    ⟨36, true, ((mkRat (160949) 1000000))⟩,
    ⟨46, false, ((mkRat (533827) 1000000))⟩,
    ⟨236, true, ((mkRat (5333) 40000))⟩,
    ⟨19, false, ((mkRat (874317) 1000000))⟩,
    ⟨29, true, ((mkRat (15197) 100000))⟩,
    ⟨569, true, ((mkRat (101179) 1000000))⟩,
    ⟨59, false, ((mkRat (5161) 10000))⟩,
    ⟨12, true, ((mkRat (85057) 250000))⟩,
    ⟨16, false, ((mkRat (573933) 1000000))⟩,
    ⟨24, true, ((mkRat (358179) 1000000))⟩,
    ⟨35, true, ((mkRat (349401) 1000000))⟩,
    ⟨48, true, ((mkRat (364867) 1000000))⟩,
    ⟨59, true, ((mkRat (289631) 1000000))⟩,
    ⟨235, true, ((mkRat (12773) 40000))⟩,
    ⟨348, true, ((mkRat (106459) 250000))⟩,
    ⟨15, true, ((mkRat (27191) 250000))⟩,
    ⟨27, true, ((mkRat (145417) 500000))⟩,
    ⟨25, true, ((mkRat (140147) 1000000))⟩,
    ⟨134, true, ((mkRat (28459) 200000))⟩,
    ⟨139, true, ((mkRat (102889) 1000000))⟩,
    ⟨135, true, ((mkRat (24491) 125000))⟩,
    ⟨159, true, ((mkRat (8733) 50000))⟩,
    ⟨136, true, ((mkRat (196233) 1000000))⟩,
    ⟨346, true, ((mkRat (105773) 500000))⟩,
    ⟨56, true, ((mkRat (48287) 500000))⟩,
    ⟨158, true, ((mkRat (2874) 15625))⟩,
    ⟨245, true, ((mkRat (63789) 500000))⟩,
    ⟨679, true, ((mkRat (59549) 500000))⟩,
    ⟨456, true, ((mkRat (10033) 100000))⟩,
    ⟨567, true, ((mkRat (1899) 12500))⟩,
    ⟨479, true, ((mkRat (124621) 500000))⟩,
    ⟨18, true, ((mkRat (3857) 10000))⟩,
    ⟨24, true, ((mkRat (14429) 40000))⟩,
    ⟨47, true, ((mkRat (109747) 250000))⟩,
    ⟨35, true, ((mkRat (350523) 1000000))⟩,
    ⟨46, true, ((mkRat (18119) 62500))⟩,
    ⟨59, true, ((mkRat (290753) 1000000))⟩,
    ⟨79, true, ((mkRat (152549) 500000))⟩,
    ⟨138, true, ((mkRat (445587) 1000000))⟩,
    ⟨347, true, ((mkRat (217621) 500000))⟩,
    ⟨367, true, ((mkRat (152549) 500000))⟩,
    ⟨458, true, ((mkRat (91233) 500000))⟩,
    ⟨345, true, ((mkRat (268159) 1000000))⟩,
    ⟨459, true, ((mkRat (3511) 15625))⟩,
    ⟨35, false, ((mkRat (39387) 62500))⟩,
    ⟨58, false, ((mkRat (460003) 1000000))⟩,
    ⟨59, false, ((mkRat (515983) 1000000))⟩,
    ⟨169, true, ((mkRat (208451) 1000000))⟩,
    ⟨469, true, ((mkRat (6729) 31250))⟩,
    ⟨149, true, ((mkRat (55603) 500000))⟩,
    ⟨189, true, ((mkRat (256179) 1000000))⟩,
    ⟨489, true, ((mkRat (246539) 1000000))⟩,
    ⟨357, true, ((mkRat (200867) 500000))⟩,
    ⟨359, true, ((mkRat (112933) 1000000))⟩,
    ⟨15, true, ((mkRat (13611) 125000))⟩,
    ⟨25, true, ((mkRat (28301) 200000))⟩,
    ⟨36, true, ((mkRat (161281) 1000000))⟩,
    ⟨46, false, ((mkRat (532737) 1000000))⟩,
    ⟨236, true, ((mkRat (4181) 31250))⟩,
    ⟨19, false, ((mkRat (874279) 1000000))⟩,
    ⟨29, true, ((mkRat (15349) 100000))⟩,
    ⟨569, true, ((mkRat (101607) 1000000))⟩,
    ⟨59, false, ((mkRat (257057) 500000))⟩,
    ⟨12, true, ((mkRat (343393) 1000000))⟩,
    ⟨16, false, ((mkRat (143207) 250000))⟩,
    ⟨24, true, ((mkRat (362083) 1000000))⟩,
    ⟨35, true, ((mkRat (70171) 200000))⟩,
    ⟨48, true, ((mkRat (184233) 500000))⟩,
    ⟨59, true, ((mkRat (291181) 1000000))⟩,
    ⟨235, true, ((mkRat (19987) 62500))⟩,
    ⟨348, true, ((mkRat (432539) 1000000))⟩,
    ⟨15, true, ((mkRat (21787) 200000))⟩,
    ⟨27, true, ((mkRat (14733) 50000))⟩,
    ⟨25, true, ((mkRat (142327) 1000000))⟩,
    ⟨134, true, ((mkRat (143049) 1000000))⟩,
    ⟨139, true, ((mkRat (51529) 500000))⟩,
    ⟨135, true, ((mkRat (196791) 1000000))⟩,
    ⟨159, true, ((mkRat (87639) 500000))⟩,
    ⟨136, true, ((mkRat (197147) 1000000))⟩,
    ⟨346, true, ((mkRat (42579) 200000))⟩,
    ⟨56, true, ((mkRat (6071) 62500))⟩,
    ⟨158, true, ((mkRat (92889) 500000))⟩,
    ⟨245, true, ((mkRat (128039) 1000000))⟩,
    ⟨679, true, ((mkRat (7561) 62500))⟩,
    ⟨456, true, ((mkRat (100483) 1000000))⟩,
    ⟨567, true, ((mkRat (38543) 250000))⟩,
    ⟨479, true, ((mkRat (126811) 500000))⟩,
    ⟨18, true, ((mkRat (387713) 1000000))⟩,
    ⟨24, true, ((mkRat (181683) 500000))⟩,
    ⟨47, true, ((mkRat (1789) 4000))⟩,
    ⟨35, true, ((mkRat (351417) 1000000))⟩,
    ⟨46, true, ((mkRat (290619) 1000000))⟩,
    ⟨59, true, ((mkRat (291743) 1000000))⟩,
    ⟨79, true, ((mkRat (9593) 31250))⟩,
    ⟨138, true, ((mkRat (452237) 1000000))⟩,
    ⟨347, true, ((mkRat (219811) 500000))⟩,
    ⟨367, true, ((mkRat (9593) 31250))⟩,
    ⟨458, true, ((mkRat (46049) 250000))⟩,
    ⟨345, true, ((mkRat (269167) 1000000))⟩,
    ⟨459, true, ((mkRat (28203) 125000))⟩,
    ⟨35, false, ((mkRat (9831) 15625))⟩,
    ⟨58, false, ((mkRat (459163) 1000000))⟩,
    ⟨169, true, ((mkRat (208917) 1000000))⟩,
    ⟨469, true, ((mkRat (21583) 100000))⟩,
    ⟨149, true, ((mkRat (111599) 1000000))⟩,
    ⟨189, true, ((mkRat (259679) 1000000))⟩,
    ⟨489, true, ((mkRat (15637) 62500))⟩,
    ⟨357, true, ((mkRat (1263) 3125))⟩,
    ⟨359, true, ((mkRat (22601) 200000))⟩,
    ⟨15, true, ((mkRat (108997) 1000000))⟩,
    ⟨25, true, ((mkRat (143013) 1000000))⟩,
    ⟨36, true, ((mkRat (3229) 20000))⟩,
    ⟨46, false, ((mkRat (106447) 200000))⟩,
    ⟨236, true, ((mkRat (5361) 40000))⟩,
    ⟨19, false, ((mkRat (174851) 200000))⟩,
    ⟨29, true, ((mkRat (15433) 100000))⟩,
    ⟨569, true, ((mkRat (637) 6250))⟩,
    ⟨59, false, ((mkRat (513259) 1000000))⟩,
    ⟨12, true, ((mkRat (34501) 100000))⟩,
    ⟨16, false, ((mkRat (286169) 500000))⟩,
    ⟨24, true, ((mkRat (91013) 250000))⟩,
    ⟨35, true, ((mkRat (175793) 500000))⟩,
    ⟨48, true, ((mkRat (92549) 250000))⟩,
    ⟨59, true, ((mkRat (36507) 125000))⟩,
    ⟨235, true, ((mkRat (12801) 40000))⟩,
    ⟨348, true, ((mkRat (13631) 31250))⟩,
    ⟨15, true, ((mkRat (13629) 125000))⟩,
    ⟨27, true, ((mkRat (296813) 1000000))⟩,
    ⟨25, true, ((mkRat (3587) 25000))⟩,
    ⟨134, true, ((mkRat (143461) 1000000))⟩,
    ⟨139, true, ((mkRat (103151) 1000000))⟩,
    ⟨135, true, ((mkRat (12321) 62500))⟩,
    ⟨159, true, ((mkRat (8779) 50000))⟩,
    ⟨136, true, ((mkRat (98769) 500000))⟩,
    ⟨346, true, ((mkRat (53373) 250000))⟩,
    ⟨56, true, ((mkRat (48711) 500000))⟩,
    ⟨158, true, ((mkRat (93347) 500000))⟩,
    ⟨245, true, ((mkRat (25657) 200000))⟩,
    ⟨679, true, ((mkRat (15227) 125000))⟩,
    ⟨456, true, ((mkRat (25141) 250000))⟩,
    ⟨567, true, ((mkRat (155559) 1000000))⟩,
    ⟨479, true, ((mkRat (127899) 500000))⟩,
    ⟨18, true, ((mkRat (194363) 500000))⟩,
    ⟨24, true, ((mkRat (72953) 200000))⟩,
    ⟨47, true, ((mkRat (45163) 100000))⟩,
    ⟨35, true, ((mkRat (5498) 15625))⟩,
    ⟨46, true, ((mkRat (145493) 500000))⟩,
    ⟨59, true, ((mkRat (146171) 500000))⟩,
    ⟨79, true, ((mkRat (38477) 125000))⟩,
    ⟨138, true, ((mkRat (45583) 100000))⟩,
    ⟨347, true, ((mkRat (220899) 500000))⟩,
    ⟨367, true, ((mkRat (38477) 125000))⟩,
    ⟨458, true, ((mkRat (23133) 125000))⟩,
    ⟨345, true, ((mkRat (67417) 250000))⟩,
    ⟨459, true, ((mkRat (22609) 100000))⟩,
    ⟨35, false, ((mkRat (628683) 1000000))⟩,
    ⟨58, false, ((mkRat (91749) 200000))⟩,
    ⟨169, true, ((mkRat (104577) 500000))⟩,
    ⟨469, true, ((mkRat (216083) 1000000))⟩,
    ⟨149, true, ((mkRat (111803) 1000000))⟩,
    ⟨189, true, ((mkRat (261497) 1000000))⟩,
    ⟨489, true, ((mkRat (252093) 1000000))⟩,
    ⟨357, true, ((mkRat (101327) 250000))⟩,
    ⟨359, true, ((mkRat (1413) 12500))⟩,
    ⟨15, true, ((mkRat (109063) 1000000))⟩,
    ⟨25, true, ((mkRat (143851) 1000000))⟩,
    ⟨36, true, ((mkRat (161537) 1000000))⟩,
    ⟨46, false, ((mkRat (265991) 500000))⟩,
    ⟨236, true, ((mkRat (26827) 200000))⟩,
    ⟨19, false, ((mkRat (437121) 500000))⟩,
    ⟨29, true, ((mkRat (19349) 125000))⟩,
    ⟨569, true, ((mkRat (102111) 1000000))⟩,
    ⟨59, false, ((mkRat (256417) 500000))⟩,
    ⟨12, true, ((mkRat (172957) 500000))⟩,
    ⟨16, false, ((mkRat (71511) 125000))⟩,
    ⟨24, true, ((mkRat (22821) 62500))⟩,
    ⟨35, true, ((mkRat (351959) 1000000))⟩,
    ⟨48, true, ((mkRat (46383) 125000))⟩,
    ⟨59, true, ((mkRat (292533) 1000000))⟩,
    ⟨235, true, ((mkRat (64027) 200000))⟩,
    ⟨348, true, ((mkRat (438093) 1000000))⟩,
    ⟨15, true, ((mkRat (27271) 250000))⟩,
    ⟨27, true, ((mkRat (297983) 1000000))⟩,
    ⟨25, true, ((mkRat (72057) 500000))⟩,
    ⟨134, true, ((mkRat (5747) 40000))⟩,
    ⟨139, true, ((mkRat (103199) 1000000))⟩,
    ⟨135, true, ((mkRat (98649) 500000))⟩,
    ⟨159, true, ((mkRat (87869) 500000))⟩,
    ⟨136, true, ((mkRat (197731) 1000000))⟩,
    ⟨346, true, ((mkRat (213791) 1000000))⟩,
    ⟨56, true, ((mkRat (97577) 1000000))⟩,
    ⟨158, true, ((mkRat (187159) 1000000))⟩,
    ⟨245, true, ((mkRat (128417) 1000000))⟩,
    ⟨679, true, ((mkRat (122213) 1000000))⟩,
    ⟨456, true, ((mkRat (100607) 1000000))⟩,
    ⟨567, true, ((mkRat (156283) 1000000))⟩,
    ⟨479, true, ((mkRat (25687) 100000))⟩,
    ⟨18, true, ((mkRat (389243) 1000000))⟩,
    ⟨24, true, ((mkRat (365531) 1000000))⟩,
    ⟨47, true, ((mkRat (226903) 500000))⟩,
    ⟨35, true, ((mkRat (176057) 500000))⟩,
    ⟨46, true, ((mkRat (18199) 62500))⟩,
    ⟨59, true, ((mkRat (18293) 62500))⟩,
    ⟨79, true, ((mkRat (308213) 1000000))⟩,
    ⟨138, true, ((mkRat (14303) 31250))⟩,
    ⟨347, true, ((mkRat (44287) 100000))⟩,
    ⟨367, true, ((mkRat (308213) 1000000))⟩,
    ⟨458, true, ((mkRat (37101) 200000))⟩,
    ⟨345, true, ((mkRat (67481) 250000))⟩,
    ⟨459, true, ((mkRat (22633) 100000))⟩,
    ⟨35, false, ((mkRat (628427) 1000000))⟩,
    ⟨58, false, ((mkRat (114633) 250000))⟩,
    ⟨169, true, ((mkRat (52319) 250000))⟩,
    ⟨469, true, ((mkRat (216213) 1000000))⟩,
    ⟨149, true, ((mkRat (111907) 1000000))⟩,
    ⟨189, true, ((mkRat (131213) 500000))⟩,
    ⟨489, true, ((mkRat (50613) 200000))⟩,
    ⟨357, true, ((mkRat (405871) 1000000))⟩,
    ⟨359, true, ((mkRat (56529) 500000))⟩,
    ⟨15, true, ((mkRat (54551) 500000))⟩,
    ⟨25, true, ((mkRat (144319) 1000000))⟩,
    ⟨36, true, ((mkRat (10099) 62500))⟩,
    ⟨46, false, ((mkRat (132963) 250000))⟩,
    ⟨236, true, ((mkRat (134189) 1000000))⟩,
    ⟨19, false, ((mkRat (174847) 200000))⟩,
    ⟨29, true, ((mkRat (155043) 1000000))⟩,
    ⟨569, true, ((mkRat (10221) 100000))⟩,
    ⟨59, false, ((mkRat (512617) 1000000))⟩,
    ⟨12, true, ((mkRat (346421) 1000000))⟩,
    ⟨16, false, ((mkRat (571959) 1000000))⟩,
    ⟨24, true, ((mkRat (45717) 125000))⟩,
    ⟨35, true, ((mkRat (352161) 1000000))⟩,
    ⟨48, true, ((mkRat (74301) 200000))⟩,
    ⟨59, true, ((mkRat (292787) 1000000))⟩,
    ⟨235, true, ((mkRat (320189) 1000000))⟩,
    ⟨348, true, ((mkRat (87813) 200000))⟩,
    ⟨15, true, ((mkRat (109113) 1000000))⟩,
    ⟨27, true, ((mkRat (298607) 1000000))⟩,
    ⟨25, true, ((mkRat (144461) 1000000))⟩,
    ⟨134, true, ((mkRat (17973) 125000))⟩,
    ⟨139, true, ((mkRat (12903) 125000))⟩,
    ⟨135, true, ((mkRat (9869) 50000))⟩,
    ⟨159, true, ((mkRat (175819) 1000000))⟩,
    ⟨136, true, ((mkRat (19783) 100000))⟩,
    ⟨346, true, ((mkRat (42789) 200000))⟩,
    ⟨56, true, ((mkRat (48831) 500000))⟩,
    ⟨158, true, ((mkRat (93699) 500000))⟩,
    ⟨245, true, ((mkRat (16061) 125000))⟩,
    ⟨679, true, ((mkRat (122407) 1000000))⟩,
    ⟨456, true, ((mkRat (10063) 100000))⟩,
    ⟨567, true, ((mkRat (156647) 1000000))⟩,
    ⟨479, true, ((mkRat (64351) 250000))⟩,
    ⟨18, true, ((mkRat (389511) 1000000))⟩,
    ⟨24, true, ((mkRat (365949) 1000000))⟩,
    ⟨47, true, ((mkRat (227439) 500000))⟩,
    ⟨35, true, ((mkRat (176123) 500000))⟩,
    ⟨46, true, ((mkRat (72823) 250000))⟩,
    ⟨59, true, ((mkRat (36609) 125000))⟩,
    ⟨79, true, ((mkRat (308407) 1000000))⟩,
    ⟨138, true, ((mkRat (9173) 20000))⟩,
    ⟨347, true, ((mkRat (110851) 250000))⟩,
    ⟨367, true, ((mkRat (308407) 1000000))⟩,
    ⟨458, true, ((mkRat (185731) 1000000))⟩,
    ⟨345, true, ((mkRat (33757) 125000))⟩,
    ⟨459, true, ((mkRat (226453) 1000000))⟩,
    ⟨35, false, ((mkRat (125659) 200000))⟩,
    ⟨58, false, ((mkRat (229211) 500000))⟩,
    ⟨169, true, ((mkRat (10467) 50000))⟩,
    ⟨469, true, ((mkRat (216281) 1000000))⟩,
    ⟨149, true, ((mkRat (2799) 25000))⟩,
    ⟨189, true, ((mkRat (131449) 500000))⟩,
    ⟨489, true, ((mkRat (253559) 1000000))⟩,
    ⟨357, true, ((mkRat (50769) 125000))⟩,
    ⟨359, true, ((mkRat (113067) 1000000))⟩,
    ⟨15, true, ((mkRat (54561) 500000))⟩,
    ⟨25, true, ((mkRat (36143) 250000))⟩,
    ⟨36, true, ((mkRat (161609) 1000000))⟩,
    ⟨46, false, ((mkRat (66473) 125000))⟩,
    ⟨236, true, ((mkRat (134217) 1000000))⟩,
    ⟨19, false, ((mkRat (109279) 125000))⟩,
    ⟨29, true, ((mkRat (77589) 500000))⟩,
    ⟨569, true, ((mkRat (102261) 1000000))⟩,
    ⟨59, false, ((mkRat (102501) 200000))⟩,
    ⟨12, true, ((mkRat (173347) 500000))⟩,
    ⟨16, false, ((mkRat (142973) 250000))⟩,
    ⟨24, true, ((mkRat (18303) 50000))⟩,
    ⟨35, true, ((mkRat (352271) 1000000))⟩,
    ⟨48, true, ((mkRat (371731) 1000000))⟩,
    ⟨59, true, ((mkRat (292923) 1000000))⟩,
    ⟨235, true, ((mkRat (320217) 1000000))⟩,
    ⟨348, true, ((mkRat (439559) 1000000))⟩,
    ⟨15, true, ((mkRat (13641) 125000))⟩,
    ⟨27, true, ((mkRat (149467) 500000))⟩,
    ⟨25, true, ((mkRat (18081) 125000))⟩,
    ⟨134, true, ((mkRat (899) 6250))⟩,
    ⟨139, true, ((mkRat (25809) 250000))⟩,
    ⟨135, true, ((mkRat (197423) 1000000))⟩,
    ⟨159, true, ((mkRat (87931) 500000))⟩,
    ⟨136, true, ((mkRat (197881) 1000000))⟩,
    ⟨346, true, ((mkRat (26753) 125000))⟩,
    ⟨56, true, ((mkRat (97709) 1000000))⟩,
    ⟨158, true, ((mkRat (586) 3125))⟩,
    ⟨245, true, ((mkRat (5141) 40000))⟩,
    ⟨679, true, ((mkRat (15313) 125000))⟩,
    ⟨456, true, ((mkRat (50321) 500000))⟩,
    ⟨567, true, ((mkRat (15683) 100000))⟩,
    ⟨479, true, ((mkRat (257673) 1000000))⟩,
    ⟨18, true, ((mkRat (24353) 62500))⟩,
    ⟨24, true, ((mkRat (366173) 1000000))⟩,
    ⟨47, true, ((mkRat (113853) 250000))⟩,
    ⟨35, true, ((mkRat (176159) 500000))⟩,
    ⟨46, true, ((mkRat (291351) 1000000))⟩,
    ⟨59, true, ((mkRat (29297) 100000))⟩,
    ⟨79, true, ((mkRat (38563) 125000))⟩,
    ⟨138, true, ((mkRat (229567) 500000))⟩,
    ⟨347, true, ((mkRat (443673) 1000000))⟩,
    ⟨367, true, ((mkRat (38563) 125000))⟩,
    ⟨458, true, ((mkRat (185847) 1000000))⟩,
    ⟨345, true, ((mkRat (67531) 250000))⟩,
    ⟨459, true, ((mkRat (56629) 250000))⟩,
    ⟨35, false, ((mkRat (628227) 1000000))⟩,
    ⟨58, false, ((mkRat (91673) 200000))⟩,
    ⟨169, true, ((mkRat (52343) 250000))⟩,
    ⟨469, true, ((mkRat (43263) 200000))⟩,
    ⟨149, true, ((mkRat (111987) 1000000))⟩,
    ⟨189, true, ((mkRat (263137) 1000000))⟩,
    ⟨489, true, ((mkRat (253809) 1000000))⟩,
    ⟨357, true, ((mkRat (50787) 125000))⟩,
    ⟨359, true, ((mkRat (7067) 62500))⟩,
    ⟨15, true, ((mkRat (109133) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨36, true, ((mkRat (161623) 1000000))⟩,
    ⟨46, false, ((mkRat (2127) 4000))⟩,
    ⟨236, true, ((mkRat (134231) 1000000))⟩,
    ⟨19, false, ((mkRat (87423) 100000))⟩,
    ⟨29, true, ((mkRat (621) 4000))⟩,
    ⟨569, true, ((mkRat (51143) 500000))⟩,
    ⟨59, false, ((mkRat (512447) 1000000))⟩,
    ⟨12, true, ((mkRat (346841) 1000000))⟩,
    ⟨16, false, ((mkRat (285929) 500000))⟩,
    ⟨24, true, ((mkRat (366233) 1000000))⟩,
    ⟨35, true, ((mkRat (88083) 250000))⟩,
    ⟨48, true, ((mkRat (371847) 1000000))⟩,
    ⟨59, true, ((mkRat (58599) 200000))⟩,
    ⟨235, true, ((mkRat (320231) 1000000))⟩,
    ⟨348, true, ((mkRat (439809) 1000000))⟩,
    ⟨15, true, ((mkRat (6821) 62500))⟩,
    ⟨27, true, ((mkRat (59821) 200000))⟩,
    ⟨25, true, ((mkRat (36187) 250000))⟩,
    ⟨134, true, ((mkRat (35967) 250000))⟩,
    ⟨135, true, ((mkRat (49361) 250000))⟩,
    ⟨136, true, ((mkRat (197907) 1000000))⟩,
    ⟨346, true, ((mkRat (107033) 500000))⟩,
    ⟨56, true, ((mkRat (48867) 500000))⟩,
    ⟨245, true, ((mkRat (25709) 200000))⟩,
    ⟨679, true, ((mkRat (61277) 500000))⟩,
    ⟨456, true, ((mkRat (100649) 1000000))⟩,
    ⟨567, true, ((mkRat (78461) 500000))⟩,
    ⟨479, true, ((mkRat (16113) 62500))⟩,
    ⟨15, false, ((mkRat (95281) 250000))⟩,
    ⟨16, true, ((mkRat (29987) 100000))⟩,
    ⟨24, true, ((mkRat (366293) 1000000))⟩,
    ⟨35, true, ((mkRat (352357) 1000000))⟩,
    ⟨46, true, ((mkRat (291383) 1000000))⟩,
    ⟨79, true, ((mkRat (154277) 500000))⟩,
    ⟨123, true, ((mkRat (212569) 500000))⟩,
    ⟨347, true, ((mkRat (13869) 31250))⟩,
    ⟨367, true, ((mkRat (154277) 500000))⟩,
    ⟨458, true, ((mkRat (92953) 500000))⟩,
    ⟨345, true, ((mkRat (270159) 1000000))⟩,
    ⟨459, true, ((mkRat (56637) 250000))⟩,
    ⟨35, false, ((mkRat (19631) 31250))⟩,
    ⟨235, false, ((mkRat (604991) 1000000))⟩,
    ⟨468, true, ((mkRat (50587) 200000))⟩,
    ⟨469, true, ((mkRat (216333) 1000000))⟩,
    ⟨489, true, ((mkRat (253937) 1000000))⟩,
    ⟨36, true, ((mkRat (161631) 1000000))⟩,
    ⟨236, true, ((mkRat (67119) 500000))⟩,
    ⟨36, false, ((mkRat (420763) 1000000))⟩,
    ⟨569, true, ((mkRat (102299) 1000000))⟩,
    ⟨89, false, ((mkRat (83031) 125000))⟩]
theorem bittt_node_rmpppmmmmpmStage0Records_eq : bittt_node_rmpppmmmmpmStage0Records = bittt_node_rmpppmmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpmStage0Area0_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area1_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area2_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area3_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area4_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area5_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area6_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area7_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area8_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area9_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area10_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area11_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area12_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area13_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area14_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area15_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area16_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area17_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area18_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area19_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area20_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area21_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area22_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area23_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area24_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area25_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area26_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area27_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area28_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area29_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area30_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area31_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area32_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area33_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area34_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area35_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area36_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area37_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area38_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area39_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area40_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area41_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area42_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area43_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area44_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area45_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area46_checked :
    bittt_node_rmpppmmmmpmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records (552,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Area_checked :
    bittt_node_rmpppmmmmpmStage0.area.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 10)] bittt_node_rmpppmmmmpmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpmStage0Area0_checked, bittt_node_rmpppmmmmpmStage0Area1_checked, bittt_node_rmpppmmmmpmStage0Area2_checked, bittt_node_rmpppmmmmpmStage0Area3_checked, bittt_node_rmpppmmmmpmStage0Area4_checked, bittt_node_rmpppmmmmpmStage0Area5_checked, bittt_node_rmpppmmmmpmStage0Area6_checked, bittt_node_rmpppmmmmpmStage0Area7_checked, bittt_node_rmpppmmmmpmStage0Area8_checked, bittt_node_rmpppmmmmpmStage0Area9_checked, bittt_node_rmpppmmmmpmStage0Area10_checked, bittt_node_rmpppmmmmpmStage0Area11_checked, bittt_node_rmpppmmmmpmStage0Area12_checked, bittt_node_rmpppmmmmpmStage0Area13_checked, bittt_node_rmpppmmmmpmStage0Area14_checked, bittt_node_rmpppmmmmpmStage0Area15_checked, bittt_node_rmpppmmmmpmStage0Area16_checked, bittt_node_rmpppmmmmpmStage0Area17_checked, bittt_node_rmpppmmmmpmStage0Area18_checked, bittt_node_rmpppmmmmpmStage0Area19_checked, bittt_node_rmpppmmmmpmStage0Area20_checked, bittt_node_rmpppmmmmpmStage0Area21_checked, bittt_node_rmpppmmmmpmStage0Area22_checked, bittt_node_rmpppmmmmpmStage0Area23_checked, bittt_node_rmpppmmmmpmStage0Area24_checked, bittt_node_rmpppmmmmpmStage0Area25_checked, bittt_node_rmpppmmmmpmStage0Area26_checked, bittt_node_rmpppmmmmpmStage0Area27_checked, bittt_node_rmpppmmmmpmStage0Area28_checked, bittt_node_rmpppmmmmpmStage0Area29_checked, bittt_node_rmpppmmmmpmStage0Area30_checked, bittt_node_rmpppmmmmpmStage0Area31_checked, bittt_node_rmpppmmmmpmStage0Area32_checked, bittt_node_rmpppmmmmpmStage0Area33_checked, bittt_node_rmpppmmmmpmStage0Area34_checked, bittt_node_rmpppmmmmpmStage0Area35_checked, bittt_node_rmpppmmmmpmStage0Area36_checked, bittt_node_rmpppmmmmpmStage0Area37_checked, bittt_node_rmpppmmmmpmStage0Area38_checked, bittt_node_rmpppmmmmpmStage0Area39_checked, bittt_node_rmpppmmmmpmStage0Area40_checked, bittt_node_rmpppmmmmpmStage0Area41_checked, bittt_node_rmpppmmmmpmStage0Area42_checked, bittt_node_rmpppmmmmpmStage0Area43_checked, bittt_node_rmpppmmmmpmStage0Area44_checked, bittt_node_rmpppmmmmpmStage0Area45_checked, bittt_node_rmpppmmmmpmStage0Area46_checked]

theorem bittt_node_rmpppmmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmpmStage0.coordinate.factors (32,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Factors_checked : bittt_node_rmpppmmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpmStage0Factors0_checked, bittt_node_rmpppmmmmpmStage0Factors1_checked, bittt_node_rmpppmmmmpmStage0Factors2_checked, bittt_node_rmpppmmmmpmStage0Factors3_checked, bittt_node_rmpppmmmmpmStage0Factors4_checked]

def bittt_node_rmpppmmmmpmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (366293) 1000000), 1), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0CutData1 = some bittt_node_rmpppmmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmpmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (350077) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox1 bittt_node_rmpppmmmmpmStage0CutData2 = some bittt_node_rmpppmmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmpmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (59991) 500000), (mkRat (4819) 10000)), ((mkRat (145079) 500000), (mkRat (701213) 1000000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (350077) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (103547) 125000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox2 bittt_node_rmpppmmmmpmStage0CutData3 = some bittt_node_rmpppmmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmpmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (59991) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (701213) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (753) 6250), (mkRat (339743) 500000)), ((mkRat (350077) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (103547) 125000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (678217) 1000000))]
theorem bittt_node_rmpppmmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox3 bittt_node_rmpppmmmmpmStage0CutData4 = some bittt_node_rmpppmmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmpmStage0CutBox5 : Box := [((mkRat (78671) 100000), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (59991) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (701213) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (753) 6250), (mkRat (339743) 500000)), ((mkRat (350077) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (103547) 125000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (63281) 100000))]
theorem bittt_node_rmpppmmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox4 bittt_node_rmpppmmmmpmStage0CutData5 = some bittt_node_rmpppmmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmpmStage0CutBox6 : Box := [((mkRat (78671) 100000), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (93) 1000), (mkRat (311863) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (64361) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (669377) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (55259) 250000), (mkRat (610691) 1000000)), ((mkRat (350077) 500000), 1), ((mkRat (75011) 100000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (103547) 125000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (63281) 100000))]
theorem bittt_node_rmpppmmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox5 bittt_node_rmpppmmmmpmStage0CutData6 = some bittt_node_rmpppmmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmpmStage0CutBox7 : Box := [((mkRat (78671) 100000), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (835389) 1000000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (93) 1000), (mkRat (397249) 1000000)), ((mkRat (64361) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (669377) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (55259) 250000), (mkRat (274799) 500000)), ((mkRat (350077) 500000), 1), ((mkRat (96493) 125000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (441077) 500000)), ((mkRat (103547) 125000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox6 bittt_node_rmpppmmmmpmStage0CutData7 = some bittt_node_rmpppmmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmpmStage0CutBox8 : Box := [((mkRat (78671) 100000), (mkRat (94881) 100000)), ((mkRat (366293) 1000000), (mkRat (192507) 250000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (64361) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (669377) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (55259) 250000), (mkRat (274799) 500000)), ((mkRat (28681) 40000), 1), ((mkRat (96493) 125000), (mkRat (11027) 12500)), ((mkRat (115581) 200000), (mkRat (109919) 125000)), ((mkRat (103547) 125000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox7 bittt_node_rmpppmmmmpmStage0CutData8 = some bittt_node_rmpppmmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmpmStage0CutBox9 : Box := [((mkRat (78671) 100000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (192507) 250000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (64361) 500000), (mkRat (4819) 10000)), ((mkRat (384113) 1000000), (mkRat (669377) 1000000)), ((mkRat (19753) 62500), (mkRat (60901) 100000)), ((mkRat (55259) 250000), (mkRat (274799) 500000)), ((mkRat (28681) 40000), 1), ((mkRat (96493) 125000), (mkRat (880973) 1000000)), ((mkRat (592921) 1000000), (mkRat (109919) 125000)), ((mkRat (862379) 1000000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox8 bittt_node_rmpppmmmmpmStage0CutData9 = some bittt_node_rmpppmmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmpmStage0CutBox10 : Box := [((mkRat (78671) 100000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (192507) 250000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (64361) 500000), (mkRat (17349) 50000)), ((mkRat (205517) 500000), (mkRat (644593) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (55259) 250000), (mkRat (274799) 500000)), ((mkRat (28681) 40000), 1), ((mkRat (96493) 125000), (mkRat (880973) 1000000)), ((mkRat (592921) 1000000), (mkRat (109919) 125000)), ((mkRat (862379) 1000000), 1), ((mkRat (365721) 500000), (mkRat (868831) 1000000)), ((mkRat (313381) 1000000), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox9 bittt_node_rmpppmmmmpmStage0CutData10 = some bittt_node_rmpppmmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmpmStage0CutBox11 : Box := [((mkRat (399387) 500000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (192507) 250000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (64361) 500000), (mkRat (17349) 50000)), ((mkRat (205517) 500000), (mkRat (644593) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (55259) 250000), (mkRat (274799) 500000)), ((mkRat (37619) 50000), 1), ((mkRat (96493) 125000), (mkRat (880973) 1000000)), ((mkRat (592921) 1000000), (mkRat (109919) 125000)), ((mkRat (862379) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox10 bittt_node_rmpppmmmmpmStage0CutData11 = some bittt_node_rmpppmmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmpmStage0CutBox12 : Box := [((mkRat (399387) 500000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (192507) 250000)), ((mkRat (4453) 40000), (mkRat (268741) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (16661) 125000), (mkRat (17349) 50000)), ((mkRat (205517) 500000), (mkRat (634877) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (237481) 1000000), (mkRat (254453) 500000)), ((mkRat (37619) 50000), 1), ((mkRat (96493) 125000), (mkRat (880973) 1000000)), ((mkRat (592921) 1000000), (mkRat (109919) 125000)), ((mkRat (862379) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (303099) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox11 bittt_node_rmpppmmmmpmStage0CutData12 = some bittt_node_rmpppmmmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmpmStage0CutBox13 : Box := [((mkRat (399387) 500000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (192507) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (98017) 1000000), (mkRat (6007) 15625)), ((mkRat (16661) 125000), (mkRat (17349) 50000)), ((mkRat (205517) 500000), (mkRat (634877) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (237481) 1000000), (mkRat (485981) 1000000)), ((mkRat (37619) 50000), 1), ((mkRat (784867) 1000000), (mkRat (880973) 1000000)), ((mkRat (592921) 1000000), (mkRat (109919) 125000)), ((mkRat (862379) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (300671) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox12 bittt_node_rmpppmmmmpmStage0CutData13 = some bittt_node_rmpppmmmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmpmStage0CutBox14 : Box := [((mkRat (399387) 500000), (mkRat (918991) 1000000)), ((mkRat (49379) 125000), (mkRat (147313) 200000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (16661) 125000), (mkRat (17349) 50000)), ((mkRat (205517) 500000), (mkRat (634877) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (237481) 1000000), (mkRat (485981) 1000000)), ((mkRat (37619) 50000), 1), ((mkRat (784867) 1000000), (mkRat (880973) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (862379) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (300671) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox13 bittt_node_rmpppmmmmpmStage0CutData14 = some bittt_node_rmpppmmmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData15 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmpmStage0CutBox15 : Box := [((mkRat (399387) 500000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (147313) 200000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (16661) 125000), (mkRat (148391) 500000)), ((mkRat (205517) 500000), (mkRat (634877) 1000000)), ((mkRat (326303) 1000000), (mkRat (299549) 500000)), ((mkRat (237481) 1000000), (mkRat (485981) 1000000)), ((mkRat (37619) 50000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (300671) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox14 bittt_node_rmpppmmmmpmStage0CutData15 = some bittt_node_rmpppmmmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData16 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmpmStage0CutBox16 : Box := [((mkRat (399387) 500000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (177647) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (16661) 125000), (mkRat (148391) 500000)), ((mkRat (217137) 500000), (mkRat (305389) 500000)), ((mkRat (20827) 62500), (mkRat (148429) 250000)), ((mkRat (237481) 1000000), (mkRat (485981) 1000000)), ((mkRat (37619) 50000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (94397) 125000), (mkRat (13497) 15625)), ((mkRat (21479) 62500), (mkRat (300671) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox15 bittt_node_rmpppmmmmpmStage0CutData16 = some bittt_node_rmpppmmmmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData17 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmpppmmmmpmStage0CutBox17 : Box := [((mkRat (803419) 1000000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (177647) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (16661) 125000), (mkRat (148391) 500000)), ((mkRat (217137) 500000), (mkRat (305389) 500000)), ((mkRat (20827) 62500), (mkRat (148429) 250000)), ((mkRat (237481) 1000000), (mkRat (485981) 1000000)), ((mkRat (771173) 1000000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (771213) 1000000), (mkRat (215323) 250000)), ((mkRat (35747) 100000), (mkRat (300671) 500000))]
theorem bittt_node_rmpppmmmmpmStage0Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox16 bittt_node_rmpppmmmmpmStage0CutData17 = some bittt_node_rmpppmmmmpmStage0CutBox17 := by
  decide +kernel

def bittt_node_rmpppmmmmpmStage0CutData18 : List Cut := (bittt_node_rmpppmmmmpmStage0.coordinate.updates.drop 85).take 4
def bittt_node_rmpppmmmmpmStage0CutBox18 : Box := [((mkRat (803419) 1000000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (177647) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (136947) 1000000), (mkRat (148391) 500000)), ((mkRat (217137) 500000), (mkRat (305389) 500000)), ((mkRat (20827) 62500), (mkRat (148429) 250000)), ((mkRat (246281) 1000000), (mkRat (57469) 125000)), ((mkRat (771173) 1000000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (771213) 1000000), (mkRat (215323) 250000)), ((mkRat (35747) 100000), (mkRat (582981) 1000000))]
theorem bittt_node_rmpppmmmmpmStage0Cut18_checked : fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0CutBox17 bittt_node_rmpppmmmmpmStage0CutData18 = some bittt_node_rmpppmmmmpmStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0.coordinate.updates = some bittt_node_rmpppmmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpmStage0CutData1 ++ (bittt_node_rmpppmmmmpmStage0CutData2 ++ (bittt_node_rmpppmmmmpmStage0CutData3 ++ (bittt_node_rmpppmmmmpmStage0CutData4 ++ (bittt_node_rmpppmmmmpmStage0CutData5 ++ (bittt_node_rmpppmmmmpmStage0CutData6 ++ (bittt_node_rmpppmmmmpmStage0CutData7 ++ (bittt_node_rmpppmmmmpmStage0CutData8 ++ (bittt_node_rmpppmmmmpmStage0CutData9 ++ (bittt_node_rmpppmmmmpmStage0CutData10 ++ (bittt_node_rmpppmmmmpmStage0CutData11 ++ (bittt_node_rmpppmmmmpmStage0CutData12 ++ (bittt_node_rmpppmmmmpmStage0CutData13 ++ (bittt_node_rmpppmmmmpmStage0CutData14 ++ (bittt_node_rmpppmmmmpmStage0CutData15 ++ (bittt_node_rmpppmmmmpmStage0CutData16 ++ (bittt_node_rmpppmmmmpmStage0CutData17 ++ (bittt_node_rmpppmmmmpmStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpmStage0CutBox18 = bittt_node_rmpppmmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0Input updates = some bittt_node_rmpppmmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut16_checked (fastRefineBox_compose bittt_node_rmpppmmmmpmStage0Cut17_checked (bittt_node_rmpppmmmmpmStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmpppmmmmpmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpmStage0Input bittt_node_rmpppmmmmpmStage0Facts6 bittt_node_rmpppmmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpmStage0Factors_checked bittt_node_rmpppmmmmpmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpmStage0_checked : bittt_node_rmpppmmmmpmStage0.check .bittt bittt_node_rmpppmmmmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpmStage0Signs_checked bittt_node_rmpppmmmmpmStage0Area_checked (bittt_node_rmpppmmmmpmStage0Records_eq ▸ bittt_node_rmpppmmmmpmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpmEndInput : Box := [((mkRat (803419) 1000000), (mkRat (899881) 1000000)), ((mkRat (435603) 1000000), (mkRat (177647) 250000)), ((mkRat (60387) 500000), (mkRat (248509) 1000000)), ((mkRat (101197) 1000000), (mkRat (188721) 500000)), ((mkRat (136947) 1000000), (mkRat (148391) 500000)), ((mkRat (217137) 500000), (mkRat (305389) 500000)), ((mkRat (20827) 62500), (mkRat (148429) 250000)), ((mkRat (246281) 1000000), (mkRat (57469) 125000)), ((mkRat (771173) 1000000), 1), ((mkRat (784867) 1000000), (mkRat (880227) 1000000)), ((mkRat (601419) 1000000), (mkRat (27427) 31250)), ((mkRat (886293) 1000000), 1), ((mkRat (771213) 1000000), (mkRat (215323) 250000)), ((mkRat (35747) 100000), (mkRat (582981) 1000000))]

def bittt_node_rmpppmmmmpmEndFacts0 : List SFact := (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))

def bittt_node_rmpppmmmmpmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmpmEndFacts1 : List SFact := bittt_node_rmpppmmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts0
theorem bittt_node_rmpppmmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts0 bittt_node_rmpppmmmmpmEndSignData1 = some bittt_node_rmpppmmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmpmEndFacts2 : List SFact := bittt_node_rmpppmmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts1
theorem bittt_node_rmpppmmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts1 bittt_node_rmpppmmmmpmEndSignData2 = some bittt_node_rmpppmmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmpmEndFacts3 : List SFact := bittt_node_rmpppmmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts2
theorem bittt_node_rmpppmmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts2 bittt_node_rmpppmmmmpmEndSignData3 = some bittt_node_rmpppmmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmpmEndFacts4 : List SFact := bittt_node_rmpppmmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts3
theorem bittt_node_rmpppmmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts3 bittt_node_rmpppmmmmpmEndSignData4 = some bittt_node_rmpppmmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmpmEndFacts5 : List SFact := bittt_node_rmpppmmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts4
theorem bittt_node_rmpppmmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts4 bittt_node_rmpppmmmmpmEndSignData5 = some bittt_node_rmpppmmmmpmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmpmEndSignData6 : List SignStep := (bittt_node_rmpppmmmmpmEnd.signs.drop 40).take 7
def bittt_node_rmpppmmmmpmEndFacts6 : List SFact := bittt_node_rmpppmmmmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpmEndFacts5
theorem bittt_node_rmpppmmmmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts5 bittt_node_rmpppmmmmpmEndSignData6 = some bittt_node_rmpppmmmmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts0 bittt_node_rmpppmmmmpmEnd.signs = some bittt_node_rmpppmmmmpmEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmpmEndSignData1 ++ (bittt_node_rmpppmmmmpmEndSignData2 ++ (bittt_node_rmpppmmmmpmEndSignData3 ++ (bittt_node_rmpppmmmmpmEndSignData4 ++ (bittt_node_rmpppmmmmpmEndSignData5 ++ (bittt_node_rmpppmmmmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts0 steps = some bittt_node_rmpppmmmmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmpmEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmpmEndSigns5_checked (bittt_node_rmpppmmmmpmEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds9_checked :
    (listSlice bittt_node_rmpppmmmmpmEnd.area.seeds (72,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndSeeds_checked : bittt_node_rmpppmmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpmEndSeeds0_checked, bittt_node_rmpppmmmmpmEndSeeds1_checked, bittt_node_rmpppmmmmpmEndSeeds2_checked, bittt_node_rmpppmmmmpmEndSeeds3_checked, bittt_node_rmpppmmmmpmEndSeeds4_checked, bittt_node_rmpppmmmmpmEndSeeds5_checked, bittt_node_rmpppmmmmpmEndSeeds6_checked, bittt_node_rmpppmmmmpmEndSeeds7_checked, bittt_node_rmpppmmmmpmEndSeeds8_checked, bittt_node_rmpppmmmmpmEndSeeds9_checked]

def bittt_node_rmpppmmmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (803419) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (110025821793) 1000000000000))⟩,
    ⟨17, true, ((mkRat (619575040487) 1000000000000))⟩,
    ⟨18, true, ((mkRat (483191451561) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (435603) 1000000))⟩,
    ⟨25, true, ((mkRat (94585528611) 500000000000))⟩,
    ⟨28, true, ((mkRat (386071889679) 1000000000000))⟩,
    ⟨29, true, ((mkRat (15571500441) 100000000000))⟩,
    ⟨34, true, ((mkRat (453101133011) 500000000000))⟩,
    ⟨35, true, ((mkRat (180260500981) 500000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (35857796593) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (606392211911) 1000000000000))⟩,
    ⟨134, true, ((mkRat (41508973071) 250000000000))⟩,
    ⟨137, true, ((mkRat (96826624839) 250000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (109282403647) 1000000000000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (899881) 1000000))⟩,
    ⟨18, false, ((mkRat (24681036187) 31250000000))⟩,
    ⟨19, false, ((mkRat (193765076563) 250000000000))⟩,
    ⟨23, false, ((mkRat (44146878323) 250000000000))⟩,
    ⟨24, false, ((mkRat (177647) 250000))⟩,
    ⟨28, false, ((mkRat (177647) 250000))⟩,
    ⟨34, false, ((mkRat (493889016761) 500000000000))⟩,
    ⟨37, false, ((mkRat (393544676049) 500000000000))⟩,
    ⟨38, false, ((mkRat (463682110847) 500000000000))⟩,
    ⟨48, false, ((mkRat (787973807279) 1000000000000))⟩,
    ⟨49, false, ((mkRat (82511710841) 100000000000))⟩,
    ⟨59, false, ((mkRat (238551880543) 500000000000))⟩,
    ⟨79, false, ((mkRat (241230630487) 500000000000))⟩,
    ⟨123, false, ((mkRat (154035350671) 250000000000))⟩,
    ⟨137, false, ((mkRat (759453) 1000000))⟩,
    ⟨138, false, ((mkRat (4973212133) 6250000000))⟩,
    ⟨157, false, ((mkRat (231457721831) 500000000000))⟩,
    ⟨179, false, ((mkRat (263626789849) 500000000000))⟩,
    ⟨189, false, ((mkRat (140571575413) 250000000000))⟩,
    ⟨235, false, ((mkRat (41893997477) 100000000000))⟩,
    ⟨237, false, ((mkRat (456269346939) 1000000000000))⟩,
    ⟨347, false, ((mkRat (682598634759) 1000000000000))⟩,
    ⟨348, false, ((mkRat (341344987271) 500000000000))⟩,
    ⟨357, false, ((mkRat (655448190009) 1000000000000))⟩,
    ⟨12, true, ((mkRat (98049) 250000))⟩,
    ⟨16, true, ((mkRat (11841) 40000))⟩,
    ⟨39, false, ((mkRat (41509) 100000))⟩,
    ⟨479, false, ((mkRat (496599) 1000000))⟩,
    ⟨489, false, ((mkRat (49669) 100000))⟩,
    ⟨36, true, ((mkRat (10089) 62500))⟩,
    ⟨124, true, ((mkRat (35127) 250000))⟩,
    ⟨123, true, ((mkRat (330551) 1000000))⟩,
    ⟨39, true, ((mkRat (109009) 500000))⟩,
    ⟨348, true, ((mkRat (358521) 1000000))⟩,
    ⟨78, true, ((mkRat (32171) 200000))⟩,
    ⟨278, true, ((mkRat (61681) 500000))⟩,
    ⟨48, true, ((mkRat (298821) 1000000))⟩,
    ⟨139, true, ((mkRat (13387) 125000))⟩,
    ⟨489, true, ((mkRat (108999) 500000))⟩,
    ⟨245, true, ((mkRat (39889) 250000))⟩,
    ⟨289, true, ((mkRat (127159) 1000000))⟩,
    ⟨135, true, ((mkRat (99189) 500000))⟩,
    ⟨46, true, ((mkRat (31851) 100000))⟩,
    ⟨68, true, ((mkRat (11789) 100000))⟩,
    ⟨138, true, ((mkRat (47783) 125000))⟩,
    ⟨136, true, ((mkRat (43289) 200000))⟩,
    ⟨236, true, ((mkRat (63617) 500000))⟩,
    ⟨56, true, ((mkRat (137979) 1000000))⟩,
    ⟨679, true, ((mkRat (118201) 1000000))⟩,
    ⟨689, true, ((mkRat (60321) 500000))⟩,
    ⟨146, true, ((mkRat (96293) 1000000))⟩,
    ⟨169, true, ((mkRat (40239) 200000))⟩,
    ⟨89, true, ((mkRat (291919) 1000000))⟩,
    ⟨456, true, ((mkRat (64361) 500000))⟩,
    ⟨567, true, ((mkRat (195139) 1000000))⟩,
    ⟨568, true, ((mkRat (180271) 1000000))⟩,
    ⟨569, true, ((mkRat (4427) 40000))⟩,
    ⟨479, true, ((mkRat (114353) 500000))⟩,
    ⟨189, true, ((mkRat (47027) 200000))⟩,
    ⟨16, true, ((mkRat (85251) 250000))⟩,
    ⟨16, false, ((mkRat (240433) 500000))⟩,
    ⟨24, true, ((mkRat (441727) 1000000))⟩,
    ⟨48, true, ((mkRat (337359) 1000000))⟩,
    ⟨35, true, ((mkRat (392403) 1000000))⟩,
    ⟨46, true, ((mkRat (359701) 1000000))⟩,
    ⟨59, true, ((mkRat (170827) 500000))⟩,
    ⟨79, true, ((mkRat (304201) 1000000))⟩,
    ⟨123, true, ((mkRat (436679) 1000000))⟩,
    ⟨138, true, ((mkRat (435231) 1000000))⟩,
    ⟨235, true, ((mkRat (156617) 500000))⟩,
    ⟨238, true, ((mkRat (313159) 1000000))⟩,
    ⟨258, true, ((mkRat (366271) 1000000))⟩,
    ⟨347, true, ((mkRat (207353) 500000))⟩,
    ⟨348, true, ((mkRat (201999) 500000))⟩,
    ⟨367, true, ((mkRat (304201) 1000000))⟩,
    ⟨368, true, ((mkRat (153321) 500000))⟩,
    ⟨169, true, ((mkRat (51877) 250000))⟩,
    ⟨346, true, ((mkRat (247749) 1000000))⟩,
    ⟨469, true, ((mkRat (240477) 1000000))⟩,
    ⟨159, true, ((mkRat (181699) 1000000))⟩,
    ⟨345, true, ((mkRat (327881) 1000000))⟩,
    ⟨459, true, ((mkRat (50477) 200000))⟩,
    ⟨26, true, ((mkRat (115569) 1000000))⟩,
    ⟨36, true, ((mkRat (48081) 250000))⟩,
    ⟨46, false, ((mkRat (247021) 500000))⟩,
    ⟨679, true, ((mkRat (120641) 1000000))⟩,
    ⟨35, false, ((mkRat (283449) 500000))⟩,
    ⟨58, false, ((mkRat (386887) 1000000))⟩,
    ⟨59, false, ((mkRat (226509) 500000))⟩,
    ⟨578, true, ((mkRat (115523) 1000000))⟩,
    ⟨169, true, ((mkRat (228687) 1000000))⟩,
    ⟨469, true, ((mkRat (122833) 500000))⟩,
    ⟨68, true, ((mkRat (24261) 200000))⟩,
    ⟨149, true, ((mkRat (121227) 1000000))⟩,
    ⟨189, true, ((mkRat (67843) 250000))⟩,
    ⟨489, true, ((mkRat (242069) 1000000))⟩,
    ⟨357, true, ((mkRat (3493) 8000))⟩,
    ⟨358, true, ((mkRat (434757) 1000000))⟩,
    ⟨359, true, ((mkRat (125573) 1000000))⟩,
    ⟨579, true, ((mkRat (24831) 125000))⟩,
    ⟨15, true, ((mkRat (116729) 1000000))⟩,
    ⟨135, false, ((mkRat (345023) 1000000))⟩,
    ⟨345, false, ((mkRat (114239) 250000))⟩,
    ⟨36, true, ((mkRat (197181) 1000000))⟩,
    ⟨46, false, ((mkRat (121613) 250000))⟩,
    ⟨136, false, ((mkRat (8519) 25000))⟩,
    ⟨236, true, ((mkRat (138211) 1000000))⟩,
    ⟨368, true, ((mkRat (309987) 1000000))⟩,
    ⟨678, true, ((mkRat (114201) 1000000))⟩,
    ⟨239, true, ((mkRat (18637) 200000))⟩,
    ⟨36, false, ((mkRat (294563) 1000000))⟩,
    ⟨146, true, ((mkRat (119759) 1000000))⟩,
    ⟨589, true, ((mkRat (2317) 10000))⟩,
    ⟨689, true, ((mkRat (141557) 1000000))⟩,
    ⟨569, true, ((mkRat (55891) 500000))⟩,
    ⟨29, true, ((mkRat (180429) 1000000))⟩,
    ⟨59, false, ((mkRat (452481) 1000000))⟩,
    ⟨179, false, ((mkRat (527201) 1000000))⟩,
    ⟨479, false, ((mkRat (96791) 200000))⟩,
    ⟨239, true, ((mkRat (19579) 200000))⟩,
    ⟨16, true, ((mkRat (86927) 250000))⟩,
    ⟨16, false, ((mkRat (226687) 500000))⟩,
    ⟨35, true, ((mkRat (1338) 3125))⟩,
    ⟨59, true, ((mkRat (342761) 1000000))⟩,
    ⟨79, true, ((mkRat (306641) 1000000))⟩,
    ⟨89, true, ((mkRat (177931) 500000))⟩,
    ⟨123, true, ((mkRat (55957) 125000))⟩,
    ⟨138, true, ((mkRat (117867) 250000))⟩,
    ⟨235, true, ((mkRat (324211) 1000000))⟩,
    ⟨237, true, ((mkRat (56779) 200000))⟩,
    ⟨348, true, ((mkRat (428069) 1000000))⟩,
    ⟨358, true, ((mkRat (450273) 1000000))⟩,
    ⟨15, true, ((mkRat (58427) 500000))⟩,
    ⟨135, true, ((mkRat (220591) 1000000))⟩,
    ⟨124, true, ((mkRat (82709) 500000))⟩,
    ⟨137, true, ((mkRat (453959) 1000000))⟩,
    ⟨139, true, ((mkRat (112289) 1000000))⟩,
    ⟨239, true, ((mkRat (100391) 1000000))⟩,
    ⟨15, true, ((mkRat (66017) 500000))⟩,
    ⟨278, true, ((mkRat (987) 8000))⟩,
    ⟨135, true, ((mkRat (232407) 1000000))⟩,
    ⟨68, true, ((mkRat (124459) 1000000))⟩,
    ⟨189, true, ((mkRat (76519) 250000))⟩,
    ⟨68, true, ((mkRat (134193) 1000000))⟩,
    ⟨479, true, ((mkRat (273859) 1000000))⟩,
    ⟨489, true, ((mkRat (291083) 1000000))⟩,
    ⟨68, true, ((mkRat (14293) 100000))⟩,
    ⟨136, true, ((mkRat (235217) 1000000))⟩,
    ⟨236, true, ((mkRat (14853) 100000))⟩,
    ⟨12, true, ((mkRat (107633) 250000))⟩,
    ⟨56, true, ((mkRat (39843) 250000))⟩,
    ⟨345, true, ((mkRat (86809) 250000))⟩,
    ⟨169, true, ((mkRat (114499) 500000))⟩,
    ⟨679, true, ((mkRat (142533) 1000000))⟩,
    ⟨689, true, ((mkRat (163907) 1000000))⟩,
    ⟨289, true, ((mkRat (66763) 500000))⟩,
    ⟨25, true, ((mkRat (45773) 200000))⟩,
    ⟨456, true, ((mkRat (13267) 100000))⟩,
    ⟨567, true, ((mkRat (216151) 1000000))⟩,
    ⟨569, true, ((mkRat (114141) 1000000))⟩,
    ⟨269, true, ((mkRat (14303) 125000))⟩,
    ⟨469, true, ((mkRat (127339) 500000))⟩,
    ⟨12, true, ((mkRat (453899) 1000000))⟩,
    ⟨16, true, ((mkRat (192203) 500000))⟩,
    ⟨16, false, ((mkRat (453063) 1000000))⟩,
    ⟨19, true, ((mkRat (176601) 250000))⟩,
    ⟨169, false, ((mkRat (59531) 200000))⟩,
    ⟨35, true, ((mkRat (449553) 1000000))⟩,
    ⟨46, true, ((mkRat (192521) 500000))⟩,
    ⟨49, true, ((mkRat (9159) 12500))⟩,
    ⟨59, true, ((mkRat (366513) 1000000))⟩,
    ⟨79, true, ((mkRat (328533) 1000000))⟩,
    ⟨89, true, ((mkRat (399837) 1000000))⟩,
    ⟨123, true, ((mkRat (476747) 1000000))⟩,
    ⟨138, true, ((mkRat (102273) 200000))⟩,
    ⟨235, true, ((mkRat (33453) 100000))⟩,
    ⟨237, true, ((mkRat (286391) 1000000))⟩,
    ⟨259, true, ((mkRat (64313) 200000))⟩,
    ⟨59, false, ((mkRat (214591) 500000))⟩,
    ⟨36, false, ((mkRat (140129) 500000))⟩,
    ⟨169, true, ((mkRat (232611) 1000000))⟩,
    ⟨469, true, ((mkRat (266399) 1000000))⟩,
    ⟨35, false, ((mkRat (53459) 100000))⟩,
    ⟨58, false, ((mkRat (177927) 500000))⟩,
    ⟨159, true, ((mkRat (212791) 1000000))⟩,
    ⟨459, true, ((mkRat (144527) 500000))⟩,
    ⟨569, false, ((mkRat (65361) 500000))⟩,
    ⟨25, true, ((mkRat (245377) 1000000))⟩,
    ⟨135, false, ((mkRat (75479) 250000))⟩,
    ⟨159, false, ((mkRat (138257) 500000))⟩,
    ⟨36, true, ((mkRat (51133) 250000))⟩,
    ⟨46, false, ((mkRat (233659) 500000))⟩,
    ⟨136, false, ((mkRat (289899) 1000000))⟩,
    ⟨169, true, ((mkRat (50819) 200000))⟩,
    ⟨469, true, ((mkRat (139649) 500000))⟩,
    ⟨189, true, ((mkRat (31373) 100000))⟩,
    ⟨149, true, ((mkRat (124489) 1000000))⟩,
    ⟨359, true, ((mkRat (32123) 250000))⟩,
    ⟨579, true, ((mkRat (60031) 250000))⟩,
    ⟨158, false, ((mkRat (372019) 1000000))⟩,
    ⟨345, false, ((mkRat (106799) 250000))⟩,
    ⟨458, false, ((mkRat (405129) 1000000))⟩,
    ⟨459, false, ((mkRat (73121) 200000))⟩,
    ⟨269, true, ((mkRat (23533) 200000))⟩,
    ⟨456, false, ((mkRat (2569) 15625))⟩,
    ⟨459, false, ((mkRat (90821) 250000))⟩,
    ⟨569, true, ((mkRat (115183) 1000000))⟩,
    ⟨59, false, ((mkRat (106187) 250000))⟩,
    ⟨239, true, ((mkRat (12951) 125000))⟩,
    ⟨12, true, ((mkRat (470411) 1000000))⟩,
    ⟨13, true, ((mkRat (164831) 200000))⟩,
    ⟨19, true, ((mkRat (731501) 1000000))⟩,
    ⟨16, false, ((mkRat (213983) 500000))⟩,
    ⟨35, true, ((mkRat (57113) 125000))⟩,
    ⟨38, true, ((mkRat (142171) 200000))⟩,
    ⟨49, true, ((mkRat (37867) 50000))⟩,
    ⟨59, true, ((mkRat (73511) 200000))⟩,
    ⟨56, false, ((mkRat (43313) 200000))⟩,
    ⟨129, true, ((mkRat (11619) 25000))⟩,
    ⟨138, true, ((mkRat (519019) 1000000))⟩,
    ⟨238, true, ((mkRat (165067) 500000))⟩,
    ⟨29, true, ((mkRat (94783) 500000))⟩,
    ⟨26, true, ((mkRat (150463) 1000000))⟩,
    ⟨36, true, ((mkRat (207021) 1000000))⟩,
    ⟨135, true, ((mkRat (125831) 500000))⟩,
    ⟨124, true, ((mkRat (99091) 500000))⟩,
    ⟨134, true, ((mkRat (9633) 50000))⟩,
    ⟨139, true, ((mkRat (120117) 1000000))⟩,
    ⟨39, true, ((mkRat (55071) 250000))⟩,
    ⟨239, true, ((mkRat (21111) 200000))⟩,
    ⟨15, true, ((mkRat (154253) 1000000))⟩,
    ⟨56, true, ((mkRat (5883) 31250))⟩,
    ⟨15, true, ((mkRat (159089) 1000000))⟩,
    ⟨159, true, ((mkRat (242453) 1000000))⟩,
    ⟨135, true, ((mkRat (131951) 500000))⟩,
    ⟨236, true, ((mkRat (30703) 200000))⟩,
    ⟨235, true, ((mkRat (21149) 62500))⟩,
    ⟨59, true, ((mkRat (194997) 500000))⟩,
    ⟨236, true, ((mkRat (40957) 250000))⟩,
    ⟨12, true, ((mkRat (65701) 125000))⟩,
    ⟨129, true, ((mkRat (121741) 250000))⟩,
    ⟨36, true, ((mkRat (6761) 31250))⟩,
    ⟨25, true, ((mkRat (163963) 500000))⟩,
    ⟨123, true, ((mkRat (506993) 1000000))⟩,
    ⟨12, false, ((mkRat (142369) 250000))⟩,
    ⟨12, true, ((mkRat (116003) 200000))⟩]
theorem bittt_node_rmpppmmmmpmEndRecords_eq : bittt_node_rmpppmmmmpmEndRecords = bittt_node_rmpppmmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpmEndArea0_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea1_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea2_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea3_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea4_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea5_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea6_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea7_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea8_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea9_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea10_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea11_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea12_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea13_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea14_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea15_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea16_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea17_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea18_checked :
    bittt_node_rmpppmmmmpmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 bittt_node_rmpppmmmmpmEndRecords (216,6) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpmEndArea_checked :
    bittt_node_rmpppmmmmpmEnd.area.check .bittt bittt_node_rmpppmmmmpmEndInput bittt_node_rmpppmmmmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 6)] bittt_node_rmpppmmmmpmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpmEndArea0_checked, bittt_node_rmpppmmmmpmEndArea1_checked, bittt_node_rmpppmmmmpmEndArea2_checked, bittt_node_rmpppmmmmpmEndArea3_checked, bittt_node_rmpppmmmmpmEndArea4_checked, bittt_node_rmpppmmmmpmEndArea5_checked, bittt_node_rmpppmmmmpmEndArea6_checked, bittt_node_rmpppmmmmpmEndArea7_checked, bittt_node_rmpppmmmmpmEndArea8_checked, bittt_node_rmpppmmmmpmEndArea9_checked, bittt_node_rmpppmmmmpmEndArea10_checked, bittt_node_rmpppmmmmpmEndArea11_checked, bittt_node_rmpppmmmmpmEndArea12_checked, bittt_node_rmpppmmmmpmEndArea13_checked, bittt_node_rmpppmmmmpmEndArea14_checked, bittt_node_rmpppmmmmpmEndArea15_checked, bittt_node_rmpppmmmmpmEndArea16_checked, bittt_node_rmpppmmmmpmEndArea17_checked, bittt_node_rmpppmmmmpmEndArea18_checked]

theorem bittt_node_rmpppmmmmpmEnd_checked : bittt_node_rmpppmmmmpmEnd.check .bittt bittt_node_rmpppmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmpmEndSigns_checked bittt_node_rmpppmmmmpmEndArea_checked
  rw [← bittt_node_rmpppmmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmpm : Branch :=
  .refine bittt_node_rmpppmmmmpmStage0 (.area bittt_node_rmpppmmmmpmEnd)

theorem bittt_node_rmpppmmmmpm_checked : bittt_node_rmpppmmmmpm.check .bittt [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (177933) 250000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))] (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) = true := by
  change bittt_node_rmpppmmmmpmStage0.check .bittt bittt_node_rmpppmmmmpmStage0Input (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))) && (bittt_node_rmpppmmmmpmEnd.check .bittt bittt_node_rmpppmmmmpmEndInput (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmpppmmmmpmStage0_checked, bittt_node_rmpppmmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
