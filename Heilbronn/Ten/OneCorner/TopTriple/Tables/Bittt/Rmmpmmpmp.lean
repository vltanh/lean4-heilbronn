module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmpmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmpmpStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1282439221) 45350000000)),
    .box (0, 3, 6) true ((mkRat (-20411628357) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-28595508309) 226750000000)),
    .box (3, 5, 8) false ((mkRat (3944581517983) 181400000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (319054567623) 500000000000)),
    .plucker ⟨5, 0, 6, 7, 8⟩ ((5, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 7⟩ ((0, 6, 7), false),
    .plucker ⟨6, 0, 3, 5, 8⟩ ((0, 6, 8), false),
    .plucker ⟨6, 0, 3, 5, 9⟩ ((0, 6, 9), false),
    .plucker ⟨6, 2, 3, 5, 7⟩ ((2, 6, 7), false),
    .plucker ⟨6, 2, 3, 5, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 2, 3, 5, 9⟩ ((2, 6, 9), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false),
    .plucker ⟨7, 0, 3, 6, 9⟩ ((6, 7, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (211891) 500000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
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
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (118206629) 125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (80420479109) 113375000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (217004666107) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (122903460143) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (173202226849) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (62307665107) 100000000000)))], #[⟨.relation (.fan (0, 1, 4) 5), [48, 9, 3], ⟨areaIndex (1, 4, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [48, 19, 9], ⟨areaIndex (0, 1, 5), false, ((mkRat (108211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 33, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (12801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 9, 0, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 9, 1, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [26, 7, 29, 5, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (135283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 8, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (7257) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [28, 9, 36, 7, 57], ⟨areaIndex (0, 4, 8), true, ((mkRat (170037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [36, 3, 22, 9, 62], ⟨areaIndex (0, 5, 8), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [37, 3, 23, 9, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (79927) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 19, 67, 3, 7, 14, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (99169) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [12, 29, 46, 7, 13, 28, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (157223) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 30, 66, 38, 57], ⟨areaIndex (0, 6, 8), true, ((mkRat (42877) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [1, 46, 17, 13, 4, 33, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (96553) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 28, 13, 69, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (143301) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 41, 15, 73, 2, 34, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (3443) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 65, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [72, 66, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (483781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [22, 3, 70], ⟨areaIndex (0, 1, 8), true, ((mkRat (172927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 68, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (395363) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 74], ⟨areaIndex (0, 4, 8), true, ((mkRat (89377) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 18, 77], ⟨areaIndex (1, 3, 8), true, ((mkRat (18511) 62500))⟩⟩,
    ⟨.relation (.quad (0, 9, 4, 1) [5, 6] false), [48], ⟨areaIndex (0, 4, 9), true, ((mkRat (170789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 78, 6], ⟨areaIndex (0, 2, 5), true, ((mkRat (137263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [48, 19, 9, 3, 79, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (152739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [48, 19, 9, 3, 80, 82], ⟨areaIndex (0, 5, 8), true, ((mkRat (162547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, true⟩, [48, 19, 9, 3, 50, 54], ⟨areaIndex (3, 4, 5), false, ((mkRat (348537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [48, 19, 9, 3, 81, 83, 28], ⟨areaIndex (3, 5, 8), true, ((mkRat (309861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 68, 18, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (105049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 4, 8, false⟩, [48, 19, 9, 3, 53, 56], ⟨areaIndex (4, 5, 8), false, ((mkRat (557857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 75, 76], ⟨areaIndex (5, 7, 9), true, ((mkRat (21089) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [51, 33, 13, 68, 80, 83, 24], ⟨areaIndex (1, 8, 9), true, ((mkRat (144341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 13, 68, 82, 28, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (3593) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 5, 8, true⟩, [51, 33, 13, 68, 87, 89, 44], ⟨areaIndex (5, 8, 9), true, ((mkRat (31311) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 68, 74, 30, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (122779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [55, 34, 93, 18, 2, 50, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (418767) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 94, 34, 29, 7, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (160259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [59, 94, 34, 29, 72, 19, 22], ⟨areaIndex (1, 5, 9), true, ((mkRat (47119) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 92, 33, 90, 28, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (18071) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [91, 43, 38, 35, 7, 86, 81], ⟨areaIndex (0, 3, 6), true, ((mkRat (12789) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [91, 43, 38, 35, 84, 71, 73], ⟨areaIndex (0, 6, 9), true, ((mkRat (37679) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 85, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [72, 86, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (497647) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [99, 3, 71], ⟨areaIndex (0, 1, 9), true, ((mkRat (86773) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 98, 73], ⟨areaIndex (0, 3, 8), true, ((mkRat (205241) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [39, 10, 102], ⟨areaIndex (0, 4, 9), true, ((mkRat (74879) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (41321) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [34, 90, 95], ⟨areaIndex (3, 5, 8), true, ((mkRat (323293) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 96], ⟨areaIndex (3, 6, 8), true, ((mkRat (308779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 103, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (296859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [111, 3, 9, 103, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (14331) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 9, 104, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (154341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [107, 3, 9, 105, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (10421) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 106, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (10139) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [108, 9, 36, 7, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (37953) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [109, 9, 36, 113, 88], ⟨areaIndex (0, 5, 8), true, ((mkRat (4167) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 116, 40, 106, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (102647) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [108, 3, 116, 72, 106, 19, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (26871) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [118, 29, 46, 7, 13, 108, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (20647) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 110, 113, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (194187) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [104, 76, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (62141) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 108, 13, 116, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (38063) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 112, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (32931) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [72, 113, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (500851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [119, 3, 117], ⟨areaIndex (0, 1, 8), true, ((mkRat (91791) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [99, 3, 114], ⟨areaIndex (0, 1, 9), true, ((mkRat (176987) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 115, 120], ⟨areaIndex (0, 3, 8), true, ((mkRat (1051) 2500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 121], ⟨areaIndex (0, 4, 8), true, ((mkRat (380187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 124, 111], ⟨areaIndex (0, 2, 5), true, ((mkRat (36177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [48, 19, 9, 3, 125, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (309423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [48, 19, 9, 3, 126, 129], ⟨areaIndex (0, 5, 8), true, ((mkRat (172713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [48, 19, 9, 3, 127, 107], ⟨areaIndex (0, 5, 9), true, ((mkRat (84163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 115, 18, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (108997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 122, 123], ⟨areaIndex (5, 7, 9), true, ((mkRat (56961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [50, 27, 10, 101, 118, 32, 40], ⟨areaIndex (6, 7, 8), true, ((mkRat (5869) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 33, 13, 115, 129, 108, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (152079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 115, 121, 110, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (25877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 39, 102, 10, 118, 40, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (94071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 137, 34, 29, 7, 128], ⟨areaIndex (0, 3, 9), true, ((mkRat (163513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 135, 33, 134, 108, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (77489) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [61, 138, 34, 31, 72, 21, 119], ⟨areaIndex (1, 5, 9), true, ((mkRat (48221) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [91, 43, 38, 35, 107, 133, 120], ⟨areaIndex (0, 6, 9), true, ((mkRat (200579) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 130, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (82677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [72, 131, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62699) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [119, 3, 132], ⟨areaIndex (0, 1, 8), true, ((mkRat (373197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [142, 3, 133], ⟨areaIndex (0, 1, 9), true, ((mkRat (44721) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 140, 120], ⟨areaIndex (0, 3, 8), true, ((mkRat (421689) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [39, 10, 143], ⟨areaIndex (0, 4, 9), true, ((mkRat (386579) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 141], ⟨areaIndex (3, 4, 8), true, ((mkRat (170489) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 138], ⟨areaIndex (3, 6, 8), true, ((mkRat (63077) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 144, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (303099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [152, 3, 9, 144, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (146473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 9, 145, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (154797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [129, 3, 9, 146, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (174107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [149, 3, 9, 147, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (172019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [29, 145, 15, 140, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (93073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 148, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (1023) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [150, 9, 36, 7, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (380919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 159, 40, 148, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (104283) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [150, 3, 159, 72, 148, 19, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (109651) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [160, 29, 46, 7, 13, 150, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (166741) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 151, 154, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (19519) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [145, 123, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (129381) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 150, 13, 159, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (153413) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [145, 141, 15, 162, 2, 34, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (151513) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 153, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [72, 154, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (501763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [161, 3, 155], ⟨areaIndex (0, 1, 8), true, ((mkRat (188379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [142, 3, 156], ⟨areaIndex (0, 1, 9), true, ((mkRat (361461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 158, 162], ⟨areaIndex (0, 3, 8), true, ((mkRat (423421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 163], ⟨areaIndex (0, 4, 8), true, ((mkRat (38119) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 157, 166], ⟨areaIndex (1, 3, 8), true, ((mkRat (168793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 167, 152], ⟨areaIndex (0, 2, 5), true, ((mkRat (146881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [48, 19, 9, 3, 168, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (154817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 8, false⟩, [48, 19, 9, 3, 169, 172], ⟨areaIndex (0, 5, 8), true, ((mkRat (87581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [48, 19, 9, 3, 170, 149], ⟨areaIndex (0, 5, 9), true, ((mkRat (21609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 158, 157, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (109351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 164, 165], ⟨areaIndex (5, 7, 9), true, ((mkRat (115369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [51, 33, 13, 158, 169, 173, 24], ⟨areaIndex (1, 8, 9), true, ((mkRat (152483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 158, 163, 151, 139], ⟨areaIndex (6, 8, 9), true, ((mkRat (130371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [97, 39, 143, 10, 160, 40, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (23563) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [55, 34, 180, 157, 2, 50, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (10469) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 141, 34, 29, 7, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (32781) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 179, 33, 178, 150, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (9821) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [61, 181, 34, 31, 72, 21, 161], ⟨areaIndex (1, 5, 9), true, ((mkRat (12097) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [91, 43, 38, 35, 149, 177, 162], ⟨areaIndex (0, 6, 9), true, ((mkRat (51103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 174, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (332881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [72, 175, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (501803) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [161, 3, 176], ⟨areaIndex (0, 1, 8), true, ((mkRat (377813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [186, 3, 177], ⟨areaIndex (0, 1, 9), true, ((mkRat (45331) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 184, 162], ⟨areaIndex (0, 3, 8), true, ((mkRat (211823) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [39, 10, 187], ⟨areaIndex (0, 4, 9), true, ((mkRat (97603) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (10723) 31250))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 181], ⟨areaIndex (3, 6, 8), true, ((mkRat (316371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 188, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (7623) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [196, 3, 9, 188, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (36849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [7, 3, 9, 189, 48], ⟨areaIndex (0, 3, 5), true, ((mkRat (309643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [172, 3, 9, 190, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (87703) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [193, 3, 9, 191, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (174033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [29, 189, 15, 184, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (93203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 192, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (81967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [194, 9, 36, 7, 88], ⟨areaIndex (0, 4, 8), true, ((mkRat (381207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 203, 40, 192, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (4183) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [194, 3, 203, 72, 192, 19, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (55033) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [204, 29, 46, 7, 13, 194, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (8353) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 195, 198, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (3052) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [189, 165, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (130001) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 194, 13, 203, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (153653) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [189, 185, 15, 206, 2, 34, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (152729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 197, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (83349) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [72, 198, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (125453) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [205, 3, 199], ⟨areaIndex (0, 1, 8), true, ((mkRat (47309) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [186, 3, 200], ⟨areaIndex (0, 1, 9), true, ((mkRat (363809) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 202, 206], ⟨areaIndex (0, 3, 8), true, ((mkRat (211997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 207], ⟨areaIndex (0, 4, 8), true, ((mkRat (23833) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [34, 201, 210], ⟨areaIndex (1, 3, 8), true, ((mkRat (84733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 211, 196], ⟨areaIndex (0, 2, 5), true, ((mkRat (29503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [48, 19, 9, 3, 212, 7], ⟨areaIndex (0, 3, 5), true, ((mkRat (61929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [48, 19, 9, 3, 214, 193], ⟨areaIndex (0, 5, 9), true, ((mkRat (174301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 202, 201, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (109439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 208, 209], ⟨areaIndex (5, 7, 9), true, ((mkRat (115567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [51, 33, 13, 202, 213, 217, 24], ⟨areaIndex (1, 8, 9), true, ((mkRat (152827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 202, 207, 195, 182], ⟨areaIndex (6, 8, 9), true, ((mkRat (65319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [183, 39, 187, 10, 204, 40, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (18857) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [55, 34, 223, 201, 2, 50, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (104687) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 185, 34, 29, 7, 215], ⟨areaIndex (0, 3, 9), true, ((mkRat (163979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 222, 33, 221, 194, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (157553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 5, false⟩, [61, 224, 34, 31, 72, 21, 205], ⟨areaIndex (1, 5, 9), true, ((mkRat (2421) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [91, 43, 38, 35, 193, 220, 206], ⟨areaIndex (0, 6, 9), true, ((mkRat (102751) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 218, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [72, 219, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (250907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [229, 3, 220], ⟨areaIndex (0, 1, 9), true, ((mkRat (364141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 227, 206], ⟨areaIndex (0, 3, 8), true, ((mkRat (424039) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [39, 10, 230], ⟨areaIndex (0, 4, 9), true, ((mkRat (195751) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 228], ⟨areaIndex (3, 4, 8), true, ((mkRat (343553) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 224], ⟨areaIndex (3, 6, 8), true, ((mkRat (158319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 231, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (305451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [238, 3, 9, 231, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (29533) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [235, 3, 9, 233, 48], ⟨areaIndex (0, 5, 9), true, ((mkRat (174629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [29, 232, 15, 227, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (3729) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 234, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (32797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 216, 40, 234, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (52321) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [243, 29, 46, 7, 13, 236, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (167123) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 237, 219, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (48841) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [232, 209, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (32531) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 236, 13, 216, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (76853) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [232, 228, 15, 244, 2, 34, 50], ⟨areaIndex (1, 8, 9), true, ((mkRat (152959) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 239, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (66733) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [229, 3, 240], ⟨areaIndex (0, 1, 9), true, ((mkRat (364469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 242, 244], ⟨areaIndex (0, 3, 8), true, ((mkRat (106027) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 245], ⟨areaIndex (0, 4, 8), true, ((mkRat (95341) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 249, 238], ⟨areaIndex (0, 2, 5), true, ((mkRat (1477) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 9, false⟩, [48, 19, 9, 3, 250, 235], ⟨areaIndex (0, 5, 9), true, ((mkRat (34941) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 242, 241, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (6841) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 246, 247], ⟨areaIndex (5, 7, 9), true, ((mkRat (14451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 242, 245, 237, 225], ⟨areaIndex (6, 8, 9), true, ((mkRat (65349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [226, 39, 230, 10, 243, 40, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (23573) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 4, false⟩, [55, 34, 248, 241, 2, 50, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (837491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 228, 34, 29, 7, 251], ⟨areaIndex (0, 3, 9), true, ((mkRat (81997) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 256, 33, 255, 236, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (31527) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [91, 43, 38, 35, 235, 254, 244], ⟨areaIndex (0, 6, 9), true, ((mkRat (205793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 253, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (3337) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 260, 244], ⟨areaIndex (0, 3, 8), true, ((mkRat (424117) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (68727) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 257], ⟨areaIndex (3, 6, 8), true, ((mkRat (158349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 263, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [267, 3, 9, 263, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (4617) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [29, 232, 15, 260, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (93229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 264, 34, 7, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (32799) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 252, 40, 264, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (104657) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [271, 29, 46, 7, 13, 265, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (33427) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 266, 219, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (48843) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [232, 247, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (130151) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 265, 13, 252, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (76859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 268, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20859) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 270, 272], ⟨areaIndex (0, 3, 8), true, ((mkRat (42413) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 273], ⟨areaIndex (0, 4, 8), true, ((mkRat (95343) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 276, 267], ⟨areaIndex (0, 2, 5), true, ((mkRat (73877) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 270, 269, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (109459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 274, 275], ⟨areaIndex (5, 7, 9), true, ((mkRat (115617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 270, 273, 266, 258], ⟨areaIndex (6, 8, 9), true, ((mkRat (130711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [259, 39, 262, 10, 271, 40, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (47147) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 261, 34, 29, 7, 277], ⟨areaIndex (0, 3, 9), true, ((mkRat (163997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 281, 33, 280, 265, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (157651) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 279, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166877) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 284, 272], ⟨areaIndex (0, 3, 8), true, ((mkRat (106033) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 285], ⟨areaIndex (3, 4, 8), true, ((mkRat (343651) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 282], ⟨areaIndex (3, 6, 8), true, ((mkRat (316711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 286, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (305651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [290, 3, 9, 286, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (147767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [29, 232, 15, 284, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (9323) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [32, 278, 40, 287, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (5233) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [293, 29, 46, 7, 13, 288, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (83569) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 5), [7, 43, 9, 289, 219, 38, 88], ⟨areaIndex (0, 6, 8), true, ((mkRat (97687) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [232, 275, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (130157) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 288, 13, 278, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (3843) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 291, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (333767) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [34, 284, 294], ⟨areaIndex (0, 3, 8), true, ((mkRat (84827) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [38, 10, 295], ⟨areaIndex (0, 4, 8), true, ((mkRat (190687) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 298, 290], ⟨areaIndex (0, 2, 5), true, ((mkRat (14777) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 9, false⟩, [48, 19, 9, 3, 284, 292, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (5473) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 296, 297], ⟨areaIndex (5, 7, 9), true, ((mkRat (115619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 33, 13, 284, 295, 289, 283], ⟨areaIndex (6, 8, 9), true, ((mkRat (65357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 38, 295, 10, 13, 297, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (107361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [59, 285, 34, 29, 7, 299], ⟨areaIndex (0, 3, 9), true, ((mkRat (81999) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 303, 33, 302, 288, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (31531) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 301, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (33377) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [33, 306, 13], ⟨areaIndex (0, 3, 7), true, ((mkRat (174999) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 306, 294], ⟨areaIndex (0, 3, 8), true, ((mkRat (53017) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 307], ⟨areaIndex (3, 4, 8), true, ((mkRat (68731) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [33, 31, 305], ⟨areaIndex (3, 6, 7), true, ((mkRat (293361) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [34, 31, 304], ⟨areaIndex (3, 6, 8), true, ((mkRat (158357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 308, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (61133) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [314, 3, 9, 308, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (73887) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [7, 43, 311, 11, 310, 35, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (90397) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 46, 311, 13, 300, 33, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (153721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 315, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (166887) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 33, 317], ⟨areaIndex (3, 4, 7), true, ((mkRat (339721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [48, 19, 9, 3, 318, 314], ⟨areaIndex (0, 2, 5), true, ((mkRat (5911) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [52, 34, 294, 306, 11, 316, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (108517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [91, 43, 38, 35, 7, 219, 310], ⟨areaIndex (0, 3, 6), true, ((mkRat (416823) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [14, 320, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (13351) 40000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [35, 39, 321], ⟨areaIndex (4, 5, 9), true, ((mkRat (294517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 323, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (305669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [325, 3, 9, 323, 48], ⟨areaIndex (0, 2, 5), true, ((mkRat (2309) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [232, 317, 15, 13, 2, 33, 50], ⟨areaIndex (1, 7, 9), true, ((mkRat (130159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [14, 326, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (20861) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [48, 19, 9, 3, 13, 327, 317], ⟨areaIndex (5, 7, 9), true, ((mkRat (5781) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [60, 329, 33, 302, 311, 36, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (19707) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 34, 330], ⟨areaIndex (3, 4, 8), true, ((mkRat (42957) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 2, 7, 328, 47], ⟨areaIndex (0, 2, 4), true, ((mkRat (30567) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 332 (0, 2, 4) true, [((mkRat (-30567) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 328 (0, 1, 2) false, [((mkRat (-20861) 62500), []), (1, [0, 1])]⟩,
    ⟨.endpoint 309 (0, 3, 7) true, [((mkRat (-174999) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 232 (0, 1, 3) false, [((mkRat (-250907) 500000), []), (1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 319 (3, 4, 7) false, [((mkRat (-1339721) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 331 (3, 4, 8) false, [((mkRat (-167957) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 63 (0, 1, 5) false, [((mkRat (108211) 500000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 36 (4, 5, 8) true, [((mkRat (-279) 1000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 312 (3, 6, 7) false, [((mkRat (-293361) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 38 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 33 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 330 (4, 8, 9) false, [((mkRat (-19707) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 317 (4, 7, 9) false, [((mkRat (-153721) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 34 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 11 (0, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 321 (5, 6, 9) false, [((mkRat (-108517) 1000000), []), (-1, [4, 7]), (1, [4, 13]), (1, [5, 6]), (-1, [5, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 9 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 16 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 322 (0, 3, 6) true, [((mkRat (-416823) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 313 (3, 6, 8) false, [((mkRat (-158357) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 324 (4, 5, 9) true, [((mkRat (-294517) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 42 (5, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 305 (6, 7, 9) false, [((mkRat (-107361) 1000000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 6, 4, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.relation (.quad (1, 5, 8, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 11]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (3, 7, 8, 6) [9] false), [((mkRat (-449) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 25 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 43 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 329 (5, 7, 9) false, [((mkRat (-5781) 50000), []), (-1, [4, 9]), (1, [4, 13]), (1, [5, 8]), (-1, [5, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 27 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (30567) 100000))⟩,
    ⟨1, 1, true, ((mkRat (20861) 62500))⟩,
    ⟨2, 9, true, ((mkRat (101527) 250000))⟩,
    ⟨3, 0, true, ((mkRat (250907) 500000))⟩,
    ⟨4, 0, true, ((mkRat (693303) 1000000))⟩,
    ⟨4, 3, true, ((mkRat (279) 1000))⟩,
    ⟨5, 8, true, ((mkRat (186807) 250000))⟩,
    ⟨5, 9, true, ((mkRat (28209) 50000))⟩,
    ⟨6, 10, true, ((mkRat (657893) 1000000))⟩,
    ⟨6, 11, true, ((mkRat (143577) 200000))⟩,
    ⟨7, 9, false, ((mkRat (845811) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (312161) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (62443) 100000))⟩,
    ⟨10, 6, false, ((mkRat (610313) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (878723) 1000000))⟩,
    ⟨12, 12, false, ((mkRat (54779) 62500))⟩,
    ⟨13, 13, false, ((mkRat (147723) 200000))⟩,
    ⟨14, 12, true, ((mkRat (294659) 500000))⟩,
    ⟨14, 13, true, ((mkRat (23587) 62500))⟩,
    ⟨15, 13, false, ((mkRat (45027) 62500))⟩,
    ⟨16, 12, false, ((mkRat (430257) 500000))⟩,
    ⟨17, 5, true, ((mkRat (206469) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (373283) 1000000))⟩,
    ⟨19, 3, true, ((mkRat (297871) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (39571) 250000))⟩,
    ⟨19, 5, true, ((mkRat (231101) 500000))⟩,
    ⟨20, 7, true, ((mkRat (41993) 100000))⟩,
    ⟨21, 7, true, ((mkRat (44277) 100000))⟩,
    ⟨22, 6, false, ((mkRat (605367) 1000000))⟩,
    ⟨23, 12, true, ((mkRat (591839) 1000000))⟩,
    ⟨24, 7, true, ((mkRat (11713) 20000))⟩,
    ⟨25, 13, false, ((mkRat (715537) 1000000))⟩,
    ⟨26, 2, false, ((mkRat (228057) 1000000))⟩,
    ⟨27, 6, true, ((mkRat (17641) 62500))⟩,
    ⟨28, 5, false, ((mkRat (589973) 1000000))⟩,
    ⟨28, 10, true, ((mkRat (672571) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (812943) 1000000))⟩,
    ⟨29, 11, true, ((mkRat (379181) 500000))⟩,
    ⟨30, 6, false, ((mkRat (598881) 1000000))⟩,
    ⟨31, 1, true, ((mkRat (25487) 62500))⟩,
    ⟨32, 1, false, ((mkRat (918511) 1000000))⟩,
    ⟨33, 10, false, ((mkRat (54779) 62500))⟩,
    ⟨5, 9, true, ((mkRat (144211) 250000))⟩,
    ⟨6, 10, true, ((mkRat (169191) 250000))⟩,
    ⟨7, 9, false, ((mkRat (419633) 500000))⟩,
    ⟨9, 10, true, ((mkRat (362301) 500000))⟩,
    ⟨11, 7, false, ((mkRat (865069) 1000000))⟩,
    ⟨14, 12, true, ((mkRat (77577) 125000))⟩,
    ⟨14, 13, true, ((mkRat (10141) 25000))⟩,
    ⟨15, 13, false, ((mkRat (707181) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (427441) 500000))⟩,
    ⟨34, 6, true, ((mkRat (156477) 500000))⟩,
    ⟨35, 7, true, ((mkRat (327739) 500000))⟩,
    ⟨19, 3, true, ((mkRat (78817) 250000))⟩,
    ⟨19, 4, false, ((mkRat (72209) 500000))⟩,
    ⟨22, 6, false, ((mkRat (574201) 1000000))⟩,
    ⟨36, 13, false, ((mkRat (175159) 250000))⟩,
    ⟨25, 13, false, ((mkRat (2789) 4000))⟩,
    ⟨26, 2, false, ((mkRat (52111) 250000))⟩,
    ⟨28, 5, false, ((mkRat (573021) 1000000))⟩,
    ⟨29, 8, true, ((mkRat (832199) 1000000))⟩,
    ⟨29, 11, true, ((mkRat (777729) 1000000))⟩,
    ⟨30, 6, false, ((mkRat (560767) 1000000))⟩,
    ⟨31, 1, true, ((mkRat (223081) 500000))⟩,
    ⟨31, 2, true, ((mkRat (81) 800))⟩,
    ⟨32, 1, false, ((mkRat (908021) 1000000))⟩,
    ⟨33, 8, true, ((mkRat (418513) 500000))⟩,
    ⟨33, 10, false, ((mkRat (873987) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (597387) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (208387) 250000))⟩,
    ⟨37, 0, false, ((mkRat (198493) 200000))⟩,
    ⟨38, 4, true, ((mkRat (46853) 500000))⟩,
    ⟨9, 10, true, ((mkRat (371239) 500000))⟩,
    ⟨39, 6, false, ((mkRat (272513) 500000))⟩,
    ⟨11, 7, false, ((mkRat (168991) 200000))⟩,
    ⟨14, 12, true, ((mkRat (649401) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (85509) 200000))⟩,
    ⟨15, 13, false, ((mkRat (347139) 500000))⟩,
    ⟨16, 12, false, ((mkRat (425387) 500000))⟩,
    ⟨34, 6, true, ((mkRat (346259) 1000000))⟩,
    ⟨35, 7, true, ((mkRat (676967) 1000000))⟩,
    ⟨19, 3, true, ((mkRat (325827) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (34399) 250000))⟩,
    ⟨19, 5, true, ((mkRat (115989) 250000))⟩,
    ⟨36, 13, false, ((mkRat (684839) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (8443) 12500))⟩,
    ⟨26, 2, false, ((mkRat (196047) 1000000))⟩,
    ⟨26, 3, false, ((mkRat (49617) 125000))⟩,
    ⟨28, 5, false, ((mkRat (280383) 500000))⟩,
    ⟨29, 8, true, ((mkRat (848747) 1000000))⟩,
    ⟨29, 11, true, ((mkRat (798363) 1000000))⟩],
    [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]⟩⟩

def bittt_node_rmmpmmpmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-109245179247) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-285058143889) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-130376654811) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-271648553) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-1191545463) 3125000000)),
    .box (0, 5, 7) false ((mkRat (-69772098131) 250000000000)),
    .box (0, 5, 8) false ((mkRat (-25860140371) 125000000000)),
    .box (0, 5, 9) false ((mkRat (-52088912029) 250000000000)),
    .box (0, 6, 7) false ((mkRat (-120268378101) 1000000000000)),
    .box (0, 6, 8) false ((mkRat (21196447887) 500000000000)),
    .box (0, 6, 9) false ((mkRat (-71490685327) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (71868048717) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-26309708029) 200000000000)),
    .box (1, 3, 5) false ((mkRat (-12768218853) 250000000000)),
    .box (1, 3, 9) true ((mkRat (23862677191) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-43644360827) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-99292723203) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-54125279523) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-49502422569) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (67048072697) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-35123576501) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-24108622339) 100000000000)),
    .box (2, 4, 9) false ((mkRat (1604326547) 40000000000)),
    .box (2, 5, 6) false ((mkRat (-19108349203) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-185557521651) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-191912631777) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-36873210741) 200000000000)),
    .box (2, 6, 7) false ((mkRat (-33352926279) 200000000000)),
    .box (2, 6, 8) false ((mkRat (-25433038393) 250000000000)),
    .box (2, 6, 9) false ((mkRat (2533022593) 40000000000)),
    .box (3, 4, 5) true ((mkRat (-715917729) 1600000000)),
    .box (3, 5, 8) false ((mkRat (-212758280673) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-71774684511) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-6683127113) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-120809207227) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-19506260221) 100000000000)),
    .box (4, 6, 7) true ((mkRat (7176235587) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (15062606543) 200000000000)),
    .box (5, 6, 7) false ((mkRat (35375452999) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-15416260391) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (198612581) 5000000000)),
    .box (6, 8, 9) false ((mkRat (-101345443) 7812500000)),
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(4, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .capacity ⟨(1, 4, 8), [], 6, ((1, 6, 8), true)⟩ false ((mkRat (233817806319) 1000000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (693303) 1000000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115272736001) 125000000000))),
    (.floor (0, 3, 5) true, ((mkRat (109245179247) 250000000000))),
    (.floor (0, 3, 8) true, ((mkRat (627020470611) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 5, 8) false, ((mkRat (212758280673) 500000000000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (9848627181) 25000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (598089893) 800000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (369929641) 400000000))),
    (.cap (0, 4, 5) true .box, ((mkRat (8055138311) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (613858778799) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (142293659057) 200000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (103822697691) 250000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (67713018701) 125000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (148949200329) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (246847769777) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (1231647) 2500000))),
    (.cap (3, 5, 7) false .box, ((mkRat (165919320903) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (90968264757) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (340642061117) 1000000000000))),
    (.cap (4, 5, 9) true .box, ((mkRat (208431333261) 500000000000)))], #[⟨.relation (.fan (3, 4, 8) 9), [39, 17, 21], ⟨areaIndex (4, 8, 9), false, ((mkRat (306659) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [42, 22, 27], ⟨areaIndex (4, 6, 8), false, ((mkRat (154643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [17, 6, 21, 4, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (58489) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [16, 7, 23, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (475389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [23, 1, 12, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (62479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [18, 7, 23, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (271049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 8⟩), [22, 49, 7, 27, 42], ⟨areaIndex (0, 5, 6), true, ((mkRat (9939) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 4, 5, 8⟩), [22, 13, 10, 27, 45], ⟨areaIndex (1, 5, 6), true, ((mkRat (111857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 47, 26, 6, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (208103) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [52, 17, 28, 4, 8, 16, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (132737) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [20, 47, 8, 16, 46, 26, 30], ⟨areaIndex (4, 8, 9), true, ((mkRat (130221) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 16, 50, 6, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (139939) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 28, 9, 8, 2, 20, 31], ⟨areaIndex (1, 7, 9), true, ((mkRat (41859) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 16, 8, 47, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (33719) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [17, 4, 34], ⟨areaIndex (0, 3, 9), true, ((mkRat (303713) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 53], ⟨areaIndex (0, 3, 8), true, ((mkRat (662187) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [51, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (297857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (316221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 48, 7, 1, 59, 9, 61], ⟨areaIndex (3, 5, 8), true, ((mkRat (515143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [29, 48, 7, 1, 8, 56, 57], ⟨areaIndex (5, 7, 9), true, ((mkRat (1383) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [30, 20, 8, 58, 47, 61, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (33667) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [31, 21, 53, 58, 50, 55, 27], ⟨areaIndex (5, 6, 9), true, ((mkRat (73643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 55, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (13987) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 24, 22, 48, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (57717) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 65, 25, 22, 23, 64], ⟨areaIndex (4, 6, 8), true, ((mkRat (49899) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 5, 7, true⟩, [43, 65, 25, 22, 41, 63], ⟨areaIndex (5, 6, 7), false, ((mkRat (110521) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [67, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (150717) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 21, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (70867) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 68, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (142899) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [22, 25, 65], ⟨areaIndex (4, 5, 9), true, ((mkRat (166643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [71, 7, 72, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (497671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [17, 7, 73, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (530381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [64, 22, 72, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (50657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 73, 57, 72, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (87041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [72, 1, 70, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (8219) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [62, 7, 72, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (11601) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 70, 78, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (59099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 53, 74, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (231437) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [81, 17, 28, 4, 8, 71, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (284061) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 72, 58, 79, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (19943) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 71, 66, 59, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (152311) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [77, 66, 82, 22, 75, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (1939) 12500))⟩⟩,
    ⟨.relation (.six 5 6 4 7 8 9), [26, 85, 28, 22, 57, 27, 69], ⟨areaIndex (4, 8, 9), true, ((mkRat (87663) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 71, 8, 74, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (178411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 82], ⟨areaIndex (0, 3, 8), true, ((mkRat (340387) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [80, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (152099) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (180663) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 76, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (143657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 78, 7, 1, 88, 9, 90], ⟨areaIndex (3, 5, 8), true, ((mkRat (546497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 9, true⟩, [29, 78, 7, 1, 8, 56, 87], ⟨areaIndex (5, 7, 9), true, ((mkRat (140617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [31, 21, 82, 58, 66, 84, 27], ⟨areaIndex (5, 6, 9), true, ((mkRat (1599) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 84, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (115759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 5), 9, 4, 8, true⟩, [40, 93, 20, 83, 90, 91, 26], ⟨areaIndex (4, 8, 9), true, ((mkRat (4427) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 76, 22, 78, 89], ⟨areaIndex (1, 5, 6), true, ((mkRat (14869) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 94, 25, 22, 91, 96], ⟨areaIndex (4, 6, 8), true, ((mkRat (25901) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [97, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (38119) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [17, 21, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (9077) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 98, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (72401) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [22, 25, 94], ⟨areaIndex (4, 5, 9), true, ((mkRat (3459) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [100, 7, 101, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (504927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [17, 7, 102, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (109981) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [96, 22, 101, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (52057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 102, 87, 101, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (184321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [101, 1, 99, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (16643) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [92, 7, 101, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (297711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [83, 7, 102, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (142413) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 99, 107, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (59803) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 82, 103, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (9571) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [111, 17, 28, 4, 8, 100, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (17949) 62500))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 101, 58, 108, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (202477) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 100, 95, 88, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (311317) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 100, 8, 103, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (9001) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 112], ⟨areaIndex (0, 3, 8), true, ((mkRat (683897) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [110, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (152803) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (370321) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 105, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (145057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 107, 7, 1, 116, 9, 118], ⟨areaIndex (3, 5, 8), true, ((mkRat (276357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [31, 21, 112, 58, 95, 114, 27], ⟨areaIndex (5, 6, 9), true, ((mkRat (81541) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 114, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (29201) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 105, 22, 104, 109, 112], ⟨areaIndex (0, 6, 9), true, ((mkRat (4473) 12500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 105, 22, 107, 117], ⟨areaIndex (1, 5, 6), true, ((mkRat (14973) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 105, 22, 37, 118], ⟨areaIndex (3, 4, 6), false, ((mkRat (169373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 121, 25, 22, 119, 106], ⟨areaIndex (4, 6, 8), true, ((mkRat (26461) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [124, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (38223) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 126, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (72961) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [22, 25, 121], ⟨areaIndex (4, 5, 9), true, ((mkRat (174541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 125, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (107307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [118, 7, 128, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (127381) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [106, 22, 128, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (10623) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 129, 115, 128, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (186883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [128, 1, 127, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (16729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [120, 7, 128, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (75081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [113, 7, 129, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (57527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 127, 134, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (120021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 112, 131, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (15101) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [138, 17, 28, 4, 8, 118, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (288989) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 128, 58, 135, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (203981) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 118, 122, 116, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (156893) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 118, 8, 131, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (181211) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 139], ⟨areaIndex (0, 3, 8), true, ((mkRat (342851) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 130, 123], ⟨areaIndex (0, 4, 9), true, ((mkRat (558147) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [137, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (306021) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (372883) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 132, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (29223) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 134, 7, 1, 143, 9, 146], ⟨areaIndex (3, 5, 8), true, ((mkRat (554961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 5, 6, true⟩, [31, 21, 139, 58, 122, 141, 27], ⟨areaIndex (5, 6, 9), true, ((mkRat (5137) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 141, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (117189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 132, 22, 144, 136, 139], ⟨areaIndex (0, 6, 9), true, ((mkRat (180929) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 132, 22, 134, 145], ⟨areaIndex (1, 5, 6), true, ((mkRat (24017) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 132, 22, 37, 146], ⟨areaIndex (3, 4, 6), false, ((mkRat (84337) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 149, 25, 22, 147, 133], ⟨areaIndex (4, 6, 8), true, ((mkRat (106887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 130, 151], ⟨areaIndex (0, 4, 9), true, ((mkRat (112433) 200000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [152, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (61217) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 154, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (292887) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [22, 25, 149], ⟨areaIndex (4, 5, 9), true, ((mkRat (21899) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 153, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (107459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [146, 7, 157, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (255769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [133, 22, 157, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (53517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 158, 142, 157, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (188329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [157, 1, 156, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (134133) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [148, 7, 157, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (942) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [140, 7, 158, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (11553) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 156, 163, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (24037) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 139, 160, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (121387) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [167, 17, 28, 4, 8, 146, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (28969) 100000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 157, 58, 164, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (102333) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 146, 150, 143, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (15739) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [162, 150, 168, 22, 155, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (165009) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 146, 8, 160, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (181671) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 168], ⟨areaIndex (0, 3, 8), true, ((mkRat (686403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 159, 151], ⟨areaIndex (0, 4, 9), true, ((mkRat (562317) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [166, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (61237) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (374329) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 161, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (146517) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [22, 25, 171], ⟨areaIndex (4, 5, 9), true, ((mkRat (351009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 163, 7, 1, 173, 9, 176], ⟨areaIndex (3, 5, 8), true, ((mkRat (556051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 170, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (3667) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 161, 22, 174, 165, 168], ⟨areaIndex (0, 6, 9), true, ((mkRat (22733) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 161, 22, 163, 175], ⟨areaIndex (1, 5, 6), true, ((mkRat (30053) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 161, 22, 37, 176], ⟨areaIndex (3, 4, 6), false, ((mkRat (168279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 171, 25, 22, 177, 162], ⟨areaIndex (4, 6, 8), true, ((mkRat (107389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 159, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (564187) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [182, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (76553) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 184, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (293389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 183, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (13443) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [176, 7, 187, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (512541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [162, 22, 187, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (26867) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 178, 172, 187, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (94477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [187, 1, 186, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (67137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [179, 7, 187, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (150989) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [169, 7, 178, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (28939) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 186, 192, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (60129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 168, 189, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (243291) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [196, 17, 28, 4, 8, 176, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (14503) 50000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 187, 58, 193, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (51249) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 176, 180, 173, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (315257) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [191, 180, 197, 22, 185, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (165539) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 176, 8, 189, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (181917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 58, 197], ⟨areaIndex (0, 3, 8), true, ((mkRat (686773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 188, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (35267) 62500))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [195, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (153129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (187477) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 190, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (73367) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [22, 25, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (351539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 192, 7, 1, 202, 9, 205], ⟨areaIndex (3, 5, 8), true, ((mkRat (278277) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 199, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (117419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [39, 191, 21, 17, 4, 202], ⟨areaIndex (0, 3, 9), true, ((mkRat (12149) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 190, 22, 203, 194, 197], ⟨areaIndex (0, 6, 9), true, ((mkRat (364619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 190, 22, 192, 204], ⟨areaIndex (1, 5, 6), true, ((mkRat (120271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 190, 22, 37, 205], ⟨areaIndex (3, 4, 6), false, ((mkRat (42027) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 200, 25, 22, 206, 191], ⟨areaIndex (4, 6, 8), true, ((mkRat (861) 8000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [21, 210, 197], ⟨areaIndex (0, 3, 8), true, ((mkRat (137357) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 188, 211], ⟨areaIndex (0, 4, 9), true, ((mkRat (565163) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [212, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (306271) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 214, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (2349) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [17, 215, 21, 4, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (303727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 213, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (107581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [205, 7, 218, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (128251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [191, 22, 218, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (5383) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 207, 201, 218, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (37863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [218, 1, 217, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (6717) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [208, 7, 218, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (30223) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [198, 7, 207, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (289831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 217, 224, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (30073) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 197, 221, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (243543) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [228, 17, 28, 4, 8, 205, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (11609) 40000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 218, 219, 225, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (102579) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 205, 209, 215, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (7887) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [223, 209, 229, 22, 216, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (41451) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 205, 8, 221, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (182027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 219, 229], ⟨areaIndex (0, 3, 8), true, ((mkRat (85869) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 220, 211], ⟨areaIndex (0, 4, 9), true, ((mkRat (1413) 2500))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [227, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (76573) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 223], ⟨areaIndex (3, 4, 8), true, ((mkRat (75063) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 222, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (14683) 50000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [22, 25, 232], ⟨areaIndex (4, 5, 9), true, ((mkRat (87951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 224, 7, 1, 234, 9, 237], ⟨areaIndex (3, 5, 8), true, ((mkRat (27841) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 231, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (58727) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [39, 223, 21, 17, 4, 234], ⟨areaIndex (0, 3, 9), true, ((mkRat (151879) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 222, 22, 235, 226, 229], ⟨areaIndex (0, 6, 9), true, ((mkRat (182559) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 222, 22, 224, 236], ⟨areaIndex (1, 5, 6), true, ((mkRat (60149) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 222, 22, 37, 237], ⟨areaIndex (3, 4, 6), false, ((mkRat (16801) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 232, 25, 22, 238, 223], ⟨areaIndex (4, 6, 8), true, ((mkRat (107749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [21, 242, 229], ⟨areaIndex (0, 3, 8), true, ((mkRat (686983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 220, 243], ⟨areaIndex (0, 4, 9), true, ((mkRat (565699) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [244, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (153149) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 246, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (293749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [17, 247, 21, 4, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (75941) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 245, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (53801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [237, 7, 250, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (128313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [223, 22, 250, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (107769) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 239, 233, 250, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (18949) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [250, 1, 249, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (67187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [240, 7, 250, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (302363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [230, 7, 239, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (5801) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 249, 256, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (120309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 229, 253, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (243669) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [260, 17, 28, 4, 8, 237, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (290317) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 4 5 8), [7, 21, 250, 251, 257, 17, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (205257) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 237, 241, 247, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (315601) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [255, 241, 261, 22, 248, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (165943) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 237, 8, 253, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (22761) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 251, 261], ⟨areaIndex (0, 3, 8), true, ((mkRat (687081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 252, 243], ⟨areaIndex (0, 4, 9), true, ((mkRat (14143) 25000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [259, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (306309) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 255], ⟨areaIndex (3, 4, 8), true, ((mkRat (37549) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 254, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (293769) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [22, 25, 264], ⟨areaIndex (4, 5, 9), true, ((mkRat (351943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 263, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (117473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [39, 255, 21, 17, 4, 266], ⟨areaIndex (0, 3, 9), true, ((mkRat (303783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 254, 22, 267, 258, 261], ⟨areaIndex (0, 6, 9), true, ((mkRat (45673) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 254, 22, 256, 268], ⟨areaIndex (1, 5, 6), true, ((mkRat (15039) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 4, true⟩, [42, 27, 254, 22, 37, 269], ⟨areaIndex (3, 4, 6), false, ((mkRat (83981) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 264, 25, 22, 270, 255], ⟨areaIndex (4, 6, 8), true, ((mkRat (26953) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [21, 273, 261], ⟨areaIndex (0, 3, 8), true, ((mkRat (6871) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 252, 274], ⟨areaIndex (0, 4, 9), true, ((mkRat (282993) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [275, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (38289) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 277, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (73453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [17, 278, 21, 4, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (151893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [22, 4, 276, 32, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (107613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [269, 7, 281, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (513377) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [255, 22, 281, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (53911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 271, 265, 281, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (189583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [281, 1, 280, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (134391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [262, 7, 271, 5, 37], ⟨areaIndex (0, 5, 9), true, ((mkRat (36271) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 280, 287, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (60159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 261, 284, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (48747) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [290, 17, 28, 4, 8, 269, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (145181) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 269, 272, 278, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (19729) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [286, 272, 291, 22, 279, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (166017) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 269, 8, 284, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (91059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [287, 7, 1], ⟨areaIndex (0, 1, 4), true, ((mkRat (320391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [21, 282, 291], ⟨areaIndex (0, 3, 8), true, ((mkRat (171787) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [25, 283, 274], ⟨areaIndex (0, 4, 9), true, ((mkRat (565997) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [289, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (153159) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 286], ⟨areaIndex (3, 4, 8), true, ((mkRat (375583) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 285, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (146911) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [22, 25, 293], ⟨areaIndex (4, 5, 9), true, ((mkRat (352017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [29, 287, 7, 1, 296, 9, 299], ⟨areaIndex (3, 5, 8), true, ((mkRat (6963) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 292, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (58741) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [39, 286, 21, 17, 4, 296], ⟨areaIndex (0, 3, 9), true, ((mkRat (60759) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 9, false⟩, [42, 27, 285, 22, 297, 288, 291], ⟨areaIndex (0, 6, 9), true, ((mkRat (182763) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 1, 5, false⟩, [42, 27, 285, 22, 287, 298], ⟨areaIndex (1, 5, 6), true, ((mkRat (120319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 293, 25, 22, 300, 286], ⟨areaIndex (4, 6, 8), true, ((mkRat (21569) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [21, 304, 291], ⟨areaIndex (0, 3, 8), true, ((mkRat (687157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [25, 283, 305], ⟨areaIndex (0, 4, 9), true, ((mkRat (566139) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [306, 13, 27], ⟨areaIndex (1, 5, 8), true, ((mkRat (306319) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [22, 307, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (58769) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 8⟩), [299, 7, 311, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (513443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 6, 8, 9⟩), [286, 22, 311, 25, 43], ⟨areaIndex (4, 6, 8), true, ((mkRat (2157) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 5, 7, 8, 9⟩), [26, 301, 294, 311, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (189631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 8⟩), [311, 1, 310, 7, 35], ⟨areaIndex (1, 4, 5), true, ((mkRat (84) 625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [302, 7, 311, 5, 37], ⟨areaIndex (0, 5, 8), true, ((mkRat (302467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 4, 6, 8⟩), [22, 310, 315, 27, 42], ⟨areaIndex (1, 5, 6), true, ((mkRat (60161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [26, 291, 312, 28, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (30471) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [318, 17, 28, 4, 8, 299, 38], ⟨areaIndex (0, 8, 9), true, ((mkRat (145193) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [4, 27, 299, 303, 308, 22, 33], ⟨areaIndex (3, 5, 6), true, ((mkRat (63139) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 4 8 9), [314, 303, 319, 22, 309, 27, 33], ⟨areaIndex (5, 6, 9), true, ((mkRat (20757) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 28, 299, 8, 312, 20, 31], ⟨areaIndex (4, 7, 9), true, ((mkRat (91067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [36, 4, 295], ⟨areaIndex (0, 1, 3), true, ((mkRat (175217) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [315, 7, 1], ⟨areaIndex (0, 1, 4), true, ((mkRat (801) 2500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [317, 1, 303], ⟨areaIndex (0, 1, 6), true, ((mkRat (82701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [310, 1, 316], ⟨areaIndex (0, 1, 8), true, ((mkRat (350893) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [17, 20, 322], ⟨areaIndex (3, 4, 7), true, ((mkRat (184067) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [17, 21, 314], ⟨areaIndex (3, 4, 8), true, ((mkRat (375631) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [22, 313, 27], ⟨areaIndex (4, 5, 8), true, ((mkRat (5877) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, true⟩, [37, 22, 320, 15, 5, 7], ⟨areaIndex (0, 5, 6), true, ((mkRat (117487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 4, 8, true⟩, [43, 321, 25, 22, 329, 314], ⟨areaIndex (4, 6, 8), true, ((mkRat (53931) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 323 (0, 1, 3) false, [((mkRat (-175217) 250000), []), (1, [0])]⟩,
    ⟨.endpoint 312 (0, 4, 8) false, [((mkRat (-513443) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 326 (0, 1, 8) false, [((mkRat (-350893) 500000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 324 (0, 1, 4) false, [((mkRat (-801) 2500), []), (1, [0, 3])]⟩,
    ⟨.endpoint 14 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 19 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 327 (3, 4, 7) false, [((mkRat (-684067) 500000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 328 (3, 4, 8) false, [((mkRat (-1375631) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 9 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 26 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 11 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 329 (4, 5, 8) true, [((mkRat (-5877) 20000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 15 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 10 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 331 (4, 6, 8) true, [((mkRat (-53931) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 325 (0, 1, 6) false, [((mkRat (-82701) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 314 (4, 8, 9) false, [((mkRat (-189631) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 17 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 322 (4, 7, 9) false, [((mkRat (-91067) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 330 (0, 5, 6) false, [((mkRat (-117487) 1000000), []), (-1, [4, 7]), (1, [5, 6])]⟩,
    ⟨.endpoint 27 (5, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 7]), (1, [4, 11]), (1, [5, 6]), (-1, [5, 10]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 7 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩],
    [⟨0, 1, true, ((mkRat (59297) 125000))⟩,
    ⟨0, 2, true, ((mkRat (5121) 50000))⟩,
    ⟨1, 0, true, ((mkRat (175217) 250000))⟩,
    ⟨2, 10, true, ((mkRat (773571) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (80297) 100000))⟩,
    ⟨4, 0, true, ((mkRat (807183) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (112579) 125000))⟩,
    ⟨6, 8, true, ((mkRat (447877) 500000))⟩,
    ⟨6, 10, false, ((mkRat (1091) 1250))⟩,
    ⟨7, 9, true, ((mkRat (81059) 125000))⟩,
    ⟨8, 11, true, ((mkRat (51809) 62500))⟩,
    ⟨9, 11, true, ((mkRat (177213) 200000))⟩,
    ⟨10, 9, false, ((mkRat (414987) 500000))⟩,
    ⟨11, 0, false, ((mkRat (224901) 250000))⟩,
    ⟨12, 4, true, ((mkRat (51689) 500000))⟩,
    ⟨13, 3, false, ((mkRat (192167) 500000))⟩,
    ⟨13, 5, false, ((mkRat (509107) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (103341) 125000))⟩,
    ⟨13, 11, false, ((mkRat (498543) 500000))⟩,
    ⟨14, 6, false, ((mkRat (258017) 500000))⟩,
    ⟨15, 7, false, ((mkRat (827133) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (401347) 500000))⟩,
    ⟨17, 6, true, ((mkRat (367721) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (130317) 200000))⟩,
    ⟨19, 12, true, ((mkRat (691133) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (439043) 1000000))⟩,
    ⟨20, 13, false, ((mkRat (637711) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (848191) 1000000))⟩,
    ⟨22, 6, true, ((mkRat (368233) 1000000))⟩,
    ⟨23, 6, false, ((mkRat (126817) 250000))⟩,
    ⟨23, 7, true, ((mkRat (722869) 1000000))⟩],
    [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (192167) 500000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (509107) 1000000)), ((mkRat (368233) 1000000), (mkRat (126817) 250000)), ((mkRat (722869) 1000000), (mkRat (401347) 500000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (103341) 125000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), (mkRat (498543) 500000)), ((mkRat (691133) 1000000), (mkRat (848191) 1000000)), ((mkRat (439043) 1000000), (mkRat (637711) 1000000))]⟩⟩

def bittt_node_rmmpmmpmpEnd : CoordinateLeaf := ⟨bittt_node_rmmpmmpmpStage1, 24⟩

def bittt_node_rmmpmmpmpStage0Input : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]

def bittt_node_rmmpmmpmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmpmpStage0SignData1 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 0).take 8
def bittt_node_rmmpmmpmpStage0Facts1 : List SFact := bittt_node_rmmpmmpmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts0
theorem bittt_node_rmmpmmpmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts0 bittt_node_rmmpmmpmpStage0SignData1 = some bittt_node_rmmpmmpmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0SignData2 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 8).take 8
def bittt_node_rmmpmmpmpStage0Facts2 : List SFact := bittt_node_rmmpmmpmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts1
theorem bittt_node_rmmpmmpmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts1 bittt_node_rmmpmmpmpStage0SignData2 = some bittt_node_rmmpmmpmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0SignData3 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 16).take 8
def bittt_node_rmmpmmpmpStage0Facts3 : List SFact := bittt_node_rmmpmmpmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts2
theorem bittt_node_rmmpmmpmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts2 bittt_node_rmmpmmpmpStage0SignData3 = some bittt_node_rmmpmmpmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0SignData4 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 24).take 8
def bittt_node_rmmpmmpmpStage0Facts4 : List SFact := bittt_node_rmmpmmpmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts3
theorem bittt_node_rmmpmmpmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts3 bittt_node_rmmpmmpmpStage0SignData4 = some bittt_node_rmmpmmpmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0SignData5 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 32).take 8
def bittt_node_rmmpmmpmpStage0Facts5 : List SFact := bittt_node_rmmpmmpmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts4
theorem bittt_node_rmmpmmpmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts4 bittt_node_rmmpmmpmpStage0SignData5 = some bittt_node_rmmpmmpmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0SignData6 : List SignStep := (bittt_node_rmmpmmpmpStage0.signs.drop 40).take 4
def bittt_node_rmmpmmpmpStage0Facts6 : List SFact := bittt_node_rmmpmmpmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage0Facts5
theorem bittt_node_rmmpmmpmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts5 bittt_node_rmmpmmpmpStage0SignData6 = some bittt_node_rmmpmmpmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts0 bittt_node_rmmpmmpmpStage0.signs = some bittt_node_rmmpmmpmpStage0Facts6 := by
  let chunks := bittt_node_rmmpmmpmpStage0SignData1 ++ (bittt_node_rmmpmmpmpStage0SignData2 ++ (bittt_node_rmmpmmpmpStage0SignData3 ++ (bittt_node_rmmpmmpmpStage0SignData4 ++ (bittt_node_rmmpmmpmpStage0SignData5 ++ (bittt_node_rmmpmmpmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmpmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts0 steps = some bittt_node_rmmpmmpmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmpmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmpmmpmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmpmmpmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmpmmpmpStage0Signs4_checked (replaySigns_compose bittt_node_rmmpmmpmpStage0Signs5_checked (bittt_node_rmmpmmpmpStage0Signs6_checked))))))

theorem bittt_node_rmmpmmpmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds7_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Seeds_checked : bittt_node_rmmpmmpmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage0Seeds0_checked, bittt_node_rmmpmmpmpStage0Seeds1_checked, bittt_node_rmmpmmpmpStage0Seeds2_checked, bittt_node_rmmpmmpmpStage0Seeds3_checked, bittt_node_rmmpmmpmpStage0Seeds4_checked, bittt_node_rmmpmmpmpStage0Seeds5_checked, bittt_node_rmmpmmpmpStage0Seeds6_checked, bittt_node_rmmpmmpmpStage0Seeds7_checked]

def bittt_node_rmmpmmpmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (211891) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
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
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨567, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨38, false, ((mkRat (118206629) 125000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨134, false, ((mkRat (80420479109) 113375000000))⟩,
    ⟨138, false, ((mkRat (217004666107) 250000000000))⟩,
    ⟨148, false, ((mkRat (122903460143) 250000000000))⟩,
    ⟨345, false, ((mkRat (173202226849) 226750000000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨357, false, ((mkRat (17894203) 25000000))⟩,
    ⟨368, false, ((mkRat (62307665107) 100000000000))⟩,
    ⟨145, false, ((mkRat (108211) 500000))⟩,
    ⟨15, false, ((mkRat (108211) 500000))⟩,
    ⟨39, false, ((mkRat (12801) 20000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (72903) 250000))⟩,
    ⟨234, true, ((mkRat (135283) 1000000))⟩,
    ⟨39, true, ((mkRat (7257) 50000))⟩,
    ⟨48, true, ((mkRat (170037) 500000))⟩,
    ⟨58, true, ((mkRat (79927) 500000))⟩,
    ⟨59, true, ((mkRat (79927) 500000))⟩,
    ⟨135, true, ((mkRat (99169) 1000000))⟩,
    ⟨89, true, ((mkRat (157223) 1000000))⟩,
    ⟨68, true, ((mkRat (42877) 250000))⟩,
    ⟨179, true, ((mkRat (96553) 1000000))⟩,
    ⟨479, true, ((mkRat (143301) 1000000))⟩,
    ⟨189, true, ((mkRat (3443) 31250))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (483781) 1000000))⟩,
    ⟨18, true, ((mkRat (172927) 500000))⟩,
    ⟨38, true, ((mkRat (395363) 1000000))⟩,
    ⟨48, true, ((mkRat (89377) 250000))⟩,
    ⟨138, true, ((mkRat (18511) 62500))⟩,
    ⟨49, true, ((mkRat (170789) 500000))⟩,
    ⟨25, true, ((mkRat (137263) 1000000))⟩,
    ⟨35, true, ((mkRat (152739) 500000))⟩,
    ⟨58, true, ((mkRat (162547) 1000000))⟩,
    ⟨345, false, ((mkRat (348537) 500000))⟩,
    ⟨358, true, ((mkRat (309861) 1000000))⟩,
    ⟨359, true, ((mkRat (105049) 1000000))⟩,
    ⟨458, false, ((mkRat (557857) 1000000))⟩,
    ⟨579, true, ((mkRat (21089) 200000))⟩,
    ⟨189, true, ((mkRat (144341) 1000000))⟩,
    ⟨489, true, ((mkRat (3593) 25000))⟩,
    ⟨589, true, ((mkRat (31311) 250000))⟩,
    ⟨689, true, ((mkRat (122779) 1000000))⟩,
    ⟨49, false, ((mkRat (418767) 500000))⟩,
    ⟨39, true, ((mkRat (160259) 1000000))⟩,
    ⟨159, true, ((mkRat (47119) 500000))⟩,
    ⟨489, true, ((mkRat (18071) 125000))⟩,
    ⟨36, true, ((mkRat (12789) 31250))⟩,
    ⟨69, true, ((mkRat (37679) 200000))⟩,
    ⟨12, true, ((mkRat (323263) 1000000))⟩,
    ⟨13, true, ((mkRat (497647) 1000000))⟩,
    ⟨19, true, ((mkRat (86773) 250000))⟩,
    ⟨38, true, ((mkRat (205241) 500000))⟩,
    ⟨49, true, ((mkRat (74879) 200000))⟩,
    ⟨348, true, ((mkRat (41321) 125000))⟩,
    ⟨358, true, ((mkRat (323293) 1000000))⟩,
    ⟨368, true, ((mkRat (308779) 1000000))⟩,
    ⟨24, true, ((mkRat (296859) 1000000))⟩,
    ⟨25, true, ((mkRat (14331) 100000))⟩,
    ⟨35, true, ((mkRat (154341) 500000))⟩,
    ⟨59, true, ((mkRat (10421) 62500))⟩,
    ⟨39, true, ((mkRat (10139) 62500))⟩,
    ⟨48, true, ((mkRat (37953) 100000))⟩,
    ⟨58, true, ((mkRat (4167) 25000))⟩,
    ⟨78, true, ((mkRat (102647) 1000000))⟩,
    ⟨158, true, ((mkRat (26871) 250000))⟩,
    ⟨89, true, ((mkRat (20647) 125000))⟩,
    ⟨68, true, ((mkRat (194187) 1000000))⟩,
    ⟨179, true, ((mkRat (62141) 500000))⟩,
    ⟨479, true, ((mkRat (38063) 250000))⟩,
    ⟨12, true, ((mkRat (32931) 100000))⟩,
    ⟨13, true, ((mkRat (500851) 1000000))⟩,
    ⟨18, true, ((mkRat (91791) 250000))⟩,
    ⟨19, true, ((mkRat (176987) 500000))⟩,
    ⟨38, true, ((mkRat (1051) 2500))⟩,
    ⟨48, true, ((mkRat (380187) 1000000))⟩,
    ⟨25, true, ((mkRat (36177) 250000))⟩,
    ⟨35, true, ((mkRat (309423) 1000000))⟩,
    ⟨58, true, ((mkRat (172713) 1000000))⟩,
    ⟨59, true, ((mkRat (84163) 500000))⟩,
    ⟨359, true, ((mkRat (108997) 1000000))⟩,
    ⟨579, true, ((mkRat (56961) 500000))⟩,
    ⟨678, true, ((mkRat (5869) 62500))⟩,
    ⟨489, true, ((mkRat (152079) 1000000))⟩,
    ⟨689, true, ((mkRat (25877) 200000))⟩,
    ⟨678, true, ((mkRat (94071) 1000000))⟩,
    ⟨39, true, ((mkRat (163513) 1000000))⟩,
    ⟨489, true, ((mkRat (77489) 500000))⟩,
    ⟨159, true, ((mkRat (48221) 500000))⟩,
    ⟨69, true, ((mkRat (200579) 1000000))⟩,
    ⟨12, true, ((mkRat (82677) 250000))⟩,
    ⟨13, true, ((mkRat (62699) 125000))⟩,
    ⟨18, true, ((mkRat (373197) 1000000))⟩,
    ⟨19, true, ((mkRat (44721) 125000))⟩,
    ⟨38, true, ((mkRat (421689) 1000000))⟩,
    ⟨49, true, ((mkRat (386579) 1000000))⟩,
    ⟨348, true, ((mkRat (170489) 500000))⟩,
    ⟨368, true, ((mkRat (63077) 200000))⟩,
    ⟨24, true, ((mkRat (303099) 1000000))⟩,
    ⟨25, true, ((mkRat (146473) 1000000))⟩,
    ⟨35, true, ((mkRat (154797) 500000))⟩,
    ⟨58, true, ((mkRat (174107) 1000000))⟩,
    ⟨59, true, ((mkRat (172019) 1000000))⟩,
    ⟨139, true, ((mkRat (93073) 1000000))⟩,
    ⟨39, true, ((mkRat (1023) 6250))⟩,
    ⟨48, true, ((mkRat (380919) 1000000))⟩,
    ⟨78, true, ((mkRat (104283) 1000000))⟩,
    ⟨158, true, ((mkRat (109651) 1000000))⟩,
    ⟨89, true, ((mkRat (166741) 1000000))⟩,
    ⟨68, true, ((mkRat (19519) 100000))⟩,
    ⟨179, true, ((mkRat (129381) 1000000))⟩,
    ⟨479, true, ((mkRat (153413) 1000000))⟩,
    ⟨189, true, ((mkRat (151513) 1000000))⟩,
    ⟨12, true, ((mkRat (332473) 1000000))⟩,
    ⟨13, true, ((mkRat (501763) 1000000))⟩,
    ⟨18, true, ((mkRat (188379) 500000))⟩,
    ⟨19, true, ((mkRat (361461) 1000000))⟩,
    ⟨38, true, ((mkRat (423421) 1000000))⟩,
    ⟨48, true, ((mkRat (38119) 100000))⟩,
    ⟨138, true, ((mkRat (168793) 500000))⟩,
    ⟨25, true, ((mkRat (146881) 1000000))⟩,
    ⟨35, true, ((mkRat (154817) 500000))⟩,
    ⟨58, true, ((mkRat (87581) 500000))⟩,
    ⟨59, true, ((mkRat (21609) 125000))⟩,
    ⟨359, true, ((mkRat (109351) 1000000))⟩,
    ⟨579, true, ((mkRat (115369) 1000000))⟩,
    ⟨189, true, ((mkRat (152483) 1000000))⟩,
    ⟨689, true, ((mkRat (130371) 1000000))⟩,
    ⟨678, true, ((mkRat (23563) 250000))⟩,
    ⟨49, false, ((mkRat (10469) 12500))⟩,
    ⟨39, true, ((mkRat (32781) 200000))⟩,
    ⟨489, true, ((mkRat (9821) 62500))⟩,
    ⟨159, true, ((mkRat (12097) 125000))⟩,
    ⟨69, true, ((mkRat (51103) 250000))⟩,
    ⟨12, true, ((mkRat (332881) 1000000))⟩,
    ⟨13, true, ((mkRat (501803) 1000000))⟩,
    ⟨18, true, ((mkRat (377813) 1000000))⟩,
    ⟨19, true, ((mkRat (45331) 125000))⟩,
    ⟨38, true, ((mkRat (211823) 500000))⟩,
    ⟨49, true, ((mkRat (97603) 250000))⟩,
    ⟨348, true, ((mkRat (10723) 31250))⟩,
    ⟨368, true, ((mkRat (316371) 1000000))⟩,
    ⟨24, true, ((mkRat (7623) 25000))⟩,
    ⟨25, true, ((mkRat (36849) 250000))⟩,
    ⟨35, true, ((mkRat (309643) 1000000))⟩,
    ⟨58, true, ((mkRat (87703) 500000))⟩,
    ⟨59, true, ((mkRat (174033) 1000000))⟩,
    ⟨139, true, ((mkRat (93203) 1000000))⟩,
    ⟨39, true, ((mkRat (81967) 500000))⟩,
    ⟨48, true, ((mkRat (381207) 1000000))⟩,
    ⟨78, true, ((mkRat (4183) 40000))⟩,
    ⟨158, true, ((mkRat (55033) 500000))⟩,
    ⟨89, true, ((mkRat (8353) 50000))⟩,
    ⟨68, true, ((mkRat (3052) 15625))⟩,
    ⟨179, true, ((mkRat (130001) 1000000))⟩,
    ⟨479, true, ((mkRat (153653) 1000000))⟩,
    ⟨189, true, ((mkRat (152729) 1000000))⟩,
    ⟨12, true, ((mkRat (83349) 250000))⟩,
    ⟨13, true, ((mkRat (125453) 250000))⟩,
    ⟨18, true, ((mkRat (47309) 125000))⟩,
    ⟨19, true, ((mkRat (363809) 1000000))⟩,
    ⟨38, true, ((mkRat (211997) 500000))⟩,
    ⟨48, true, ((mkRat (23833) 62500))⟩,
    ⟨138, true, ((mkRat (84733) 250000))⟩,
    ⟨25, true, ((mkRat (29503) 200000))⟩,
    ⟨35, true, ((mkRat (61929) 200000))⟩,
    ⟨59, true, ((mkRat (174301) 1000000))⟩,
    ⟨359, true, ((mkRat (109439) 1000000))⟩,
    ⟨579, true, ((mkRat (115567) 1000000))⟩,
    ⟨189, true, ((mkRat (152827) 1000000))⟩,
    ⟨689, true, ((mkRat (65319) 500000))⟩,
    ⟨678, true, ((mkRat (18857) 200000))⟩,
    ⟨49, false, ((mkRat (104687) 125000))⟩,
    ⟨39, true, ((mkRat (163979) 1000000))⟩,
    ⟨489, true, ((mkRat (157553) 1000000))⟩,
    ⟨159, true, ((mkRat (2421) 25000))⟩,
    ⟨69, true, ((mkRat (102751) 500000))⟩,
    ⟨12, true, ((mkRat (66703) 200000))⟩,
    ⟨13, true, ((mkRat (250907) 500000))⟩,
    ⟨19, true, ((mkRat (364141) 1000000))⟩,
    ⟨38, true, ((mkRat (424039) 1000000))⟩,
    ⟨49, true, ((mkRat (195751) 500000))⟩,
    ⟨348, true, ((mkRat (343553) 1000000))⟩,
    ⟨368, true, ((mkRat (158319) 500000))⟩,
    ⟨24, true, ((mkRat (305451) 1000000))⟩,
    ⟨25, true, ((mkRat (29533) 200000))⟩,
    ⟨59, true, ((mkRat (174629) 1000000))⟩,
    ⟨139, true, ((mkRat (3729) 40000))⟩,
    ⟨39, true, ((mkRat (32797) 200000))⟩,
    ⟨78, true, ((mkRat (52321) 500000))⟩,
    ⟨89, true, ((mkRat (167123) 1000000))⟩,
    ⟨68, true, ((mkRat (48841) 250000))⟩,
    ⟨179, true, ((mkRat (32531) 250000))⟩,
    ⟨479, true, ((mkRat (76853) 500000))⟩,
    ⟨189, true, ((mkRat (152959) 1000000))⟩,
    ⟨12, true, ((mkRat (66733) 200000))⟩,
    ⟨19, true, ((mkRat (364469) 1000000))⟩,
    ⟨38, true, ((mkRat (106027) 250000))⟩,
    ⟨48, true, ((mkRat (95341) 250000))⟩,
    ⟨25, true, ((mkRat (1477) 10000))⟩,
    ⟨59, true, ((mkRat (34941) 200000))⟩,
    ⟨359, true, ((mkRat (6841) 62500))⟩,
    ⟨579, true, ((mkRat (14451) 125000))⟩,
    ⟨689, true, ((mkRat (65349) 500000))⟩,
    ⟨678, true, ((mkRat (23573) 250000))⟩,
    ⟨49, false, ((mkRat (837491) 1000000))⟩,
    ⟨39, true, ((mkRat (81997) 500000))⟩,
    ⟨489, true, ((mkRat (31527) 200000))⟩,
    ⟨69, true, ((mkRat (205793) 1000000))⟩,
    ⟨12, true, ((mkRat (3337) 10000))⟩,
    ⟨38, true, ((mkRat (424117) 1000000))⟩,
    ⟨348, true, ((mkRat (68727) 200000))⟩,
    ⟨368, true, ((mkRat (158349) 500000))⟩,
    ⟨24, true, ((mkRat (152803) 500000))⟩,
    ⟨25, true, ((mkRat (4617) 31250))⟩,
    ⟨139, true, ((mkRat (93229) 1000000))⟩,
    ⟨39, true, ((mkRat (32799) 200000))⟩,
    ⟨78, true, ((mkRat (104657) 1000000))⟩,
    ⟨89, true, ((mkRat (33427) 200000))⟩,
    ⟨68, true, ((mkRat (48843) 250000))⟩,
    ⟨179, true, ((mkRat (130151) 1000000))⟩,
    ⟨479, true, ((mkRat (76859) 500000))⟩,
    ⟨12, true, ((mkRat (20859) 62500))⟩,
    ⟨38, true, ((mkRat (42413) 100000))⟩,
    ⟨48, true, ((mkRat (95343) 250000))⟩,
    ⟨25, true, ((mkRat (73877) 500000))⟩,
    ⟨359, true, ((mkRat (109459) 1000000))⟩,
    ⟨579, true, ((mkRat (115617) 1000000))⟩,
    ⟨689, true, ((mkRat (130711) 1000000))⟩,
    ⟨678, true, ((mkRat (47147) 500000))⟩,
    ⟨39, true, ((mkRat (163997) 1000000))⟩,
    ⟨489, true, ((mkRat (157651) 1000000))⟩,
    ⟨12, true, ((mkRat (166877) 500000))⟩,
    ⟨38, true, ((mkRat (106033) 250000))⟩,
    ⟨348, true, ((mkRat (343651) 1000000))⟩,
    ⟨368, true, ((mkRat (316711) 1000000))⟩,
    ⟨24, true, ((mkRat (305651) 1000000))⟩,
    ⟨25, true, ((mkRat (147767) 1000000))⟩,
    ⟨139, true, ((mkRat (9323) 100000))⟩,
    ⟨78, true, ((mkRat (5233) 50000))⟩,
    ⟨89, true, ((mkRat (83569) 500000))⟩,
    ⟨68, true, ((mkRat (97687) 500000))⟩,
    ⟨179, true, ((mkRat (130157) 1000000))⟩,
    ⟨479, true, ((mkRat (3843) 25000))⟩,
    ⟨12, true, ((mkRat (333767) 1000000))⟩,
    ⟨38, true, ((mkRat (84827) 200000))⟩,
    ⟨48, true, ((mkRat (190687) 500000))⟩,
    ⟨25, true, ((mkRat (14777) 100000))⟩,
    ⟨359, true, ((mkRat (5473) 50000))⟩,
    ⟨579, true, ((mkRat (115619) 1000000))⟩,
    ⟨689, true, ((mkRat (65357) 500000))⟩,
    ⟨679, true, ((mkRat (107361) 1000000))⟩,
    ⟨39, true, ((mkRat (81999) 500000))⟩,
    ⟨489, true, ((mkRat (31531) 200000))⟩,
    ⟨12, true, ((mkRat (33377) 100000))⟩,
    ⟨37, true, ((mkRat (174999) 500000))⟩,
    ⟨38, true, ((mkRat (53017) 125000))⟩,
    ⟨348, true, ((mkRat (68731) 200000))⟩,
    ⟨367, true, ((mkRat (293361) 1000000))⟩,
    ⟨368, true, ((mkRat (158357) 500000))⟩,
    ⟨24, true, ((mkRat (61133) 200000))⟩,
    ⟨25, true, ((mkRat (73887) 500000))⟩,
    ⟨356, true, ((mkRat (90397) 500000))⟩,
    ⟨479, true, ((mkRat (153721) 1000000))⟩,
    ⟨12, true, ((mkRat (166887) 500000))⟩,
    ⟨347, true, ((mkRat (339721) 1000000))⟩,
    ⟨25, true, ((mkRat (5911) 40000))⟩,
    ⟨569, true, ((mkRat (108517) 1000000))⟩,
    ⟨36, true, ((mkRat (416823) 1000000))⟩,
    ⟨12, true, ((mkRat (13351) 40000))⟩,
    ⟨459, true, ((mkRat (294517) 1000000))⟩,
    ⟨24, true, ((mkRat (305669) 1000000))⟩,
    ⟨25, true, ((mkRat (2309) 15625))⟩,
    ⟨179, true, ((mkRat (130159) 1000000))⟩,
    ⟨12, true, ((mkRat (20861) 62500))⟩,
    ⟨579, true, ((mkRat (5781) 50000))⟩,
    ⟨489, true, ((mkRat (19707) 125000))⟩,
    ⟨348, true, ((mkRat (42957) 125000))⟩,
    ⟨24, true, ((mkRat (30567) 100000))⟩]
theorem bittt_node_rmmpmmpmpStage0Records_eq : bittt_node_rmmpmmpmpStage0Records = bittt_node_rmmpmmpmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmpmpStage0Area0_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area1_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area2_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area3_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area4_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area5_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area6_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area7_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area8_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area9_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area10_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area11_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area12_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area13_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area14_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area15_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area16_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area17_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area18_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area19_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area20_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area21_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area22_checked :
    bittt_node_rmmpmmpmpStage0.area.checkSlice .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records (264,7) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Area_checked :
    bittt_node_rmmpmmpmpStage0.area.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmpmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 7)] bittt_node_rmmpmmpmpStage0Records_eq (by decide +kernel) bittt_node_rmmpmmpmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage0Area0_checked, bittt_node_rmmpmmpmpStage0Area1_checked, bittt_node_rmmpmmpmpStage0Area2_checked, bittt_node_rmmpmmpmpStage0Area3_checked, bittt_node_rmmpmmpmpStage0Area4_checked, bittt_node_rmmpmmpmpStage0Area5_checked, bittt_node_rmmpmmpmpStage0Area6_checked, bittt_node_rmmpmmpmpStage0Area7_checked, bittt_node_rmmpmmpmpStage0Area8_checked, bittt_node_rmmpmmpmpStage0Area9_checked, bittt_node_rmmpmmpmpStage0Area10_checked, bittt_node_rmmpmmpmpStage0Area11_checked, bittt_node_rmmpmmpmpStage0Area12_checked, bittt_node_rmmpmmpmpStage0Area13_checked, bittt_node_rmmpmmpmpStage0Area14_checked, bittt_node_rmmpmmpmpStage0Area15_checked, bittt_node_rmmpmmpmpStage0Area16_checked, bittt_node_rmmpmmpmpStage0Area17_checked, bittt_node_rmmpmmpmpStage0Area18_checked, bittt_node_rmmpmmpmpStage0Area19_checked, bittt_node_rmmpmmpmpStage0Area20_checked, bittt_node_rmmpmmpmpStage0Area21_checked, bittt_node_rmmpmmpmpStage0Area22_checked]

theorem bittt_node_rmmpmmpmpStage0Factors0_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Factors1_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Factors2_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Factors3_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Factors4_checked :
    (listSlice bittt_node_rmmpmmpmpStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Factors_checked : bittt_node_rmmpmmpmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage0Factors0_checked, bittt_node_rmmpmmpmpStage0Factors1_checked, bittt_node_rmmpmmpmpStage0Factors2_checked, bittt_node_rmmpmmpmpStage0Factors3_checked, bittt_node_rmmpmmpmpStage0Factors4_checked]

def bittt_node_rmmpmmpmpStage0CutData1 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmpmpStage0CutBox1 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (101527) 250000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0CutData1 = some bittt_node_rmmpmmpmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData2 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmpmpStage0CutBox2 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (11027) 12500)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox1 bittt_node_rmmpmmpmpStage0CutData2 = some bittt_node_rmmpmmpmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData3 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmpmpStage0CutBox3 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (191401) 1000000), (mkRat (62443) 100000)), ((mkRat (279) 1000), (mkRat (610313) 1000000)), ((mkRat (70991) 200000), (mkRat (878723) 1000000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox2 bittt_node_rmmpmmpmpStage0CutData3 = some bittt_node_rmmpmmpmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData4 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmmpmpStage0CutBox4 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (279) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (312161) 1000000)), ((mkRat (191401) 1000000), (mkRat (62443) 100000)), ((mkRat (279) 1000), (mkRat (610313) 1000000)), ((mkRat (70991) 200000), (mkRat (878723) 1000000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (294659) 500000), (mkRat (54779) 62500)), ((mkRat (23587) 62500), (mkRat (45027) 62500))]
theorem bittt_node_rmmpmmpmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox3 bittt_node_rmmpmmpmpStage0CutData4 = some bittt_node_rmmpmmpmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData5 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmpmmpmpStage0CutBox5 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (206469) 1000000), (mkRat (62443) 100000)), ((mkRat (279) 1000), (mkRat (610313) 1000000)), ((mkRat (373283) 1000000), (mkRat (878723) 1000000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (294659) 500000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (45027) 62500))]
theorem bittt_node_rmmpmmpmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox4 bittt_node_rmmpmmpmpStage0CutData5 = some bittt_node_rmmpmmpmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData6 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmpmmpmpStage0CutBox6 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (231101) 500000), (mkRat (62443) 100000)), ((mkRat (279) 1000), (mkRat (605367) 1000000)), ((mkRat (44277) 100000), (mkRat (878723) 1000000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (591839) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (45027) 62500))]
theorem bittt_node_rmmpmmpmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox5 bittt_node_rmmpmmpmpStage0CutData6 = some bittt_node_rmmpmmpmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData7 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmpmmpmpStage0CutBox7 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (20861) 62500), 1), ((mkRat (93) 1000), (mkRat (228057) 1000000)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (231101) 500000), (mkRat (589973) 1000000)), ((mkRat (17641) 62500), (mkRat (605367) 1000000)), ((mkRat (11713) 20000), (mkRat (878723) 1000000)), ((mkRat (186807) 250000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (657893) 1000000), (mkRat (441077) 500000)), ((mkRat (143577) 200000), 1), ((mkRat (591839) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (715537) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox6 bittt_node_rmmpmmpmpStage0CutData7 = some bittt_node_rmmpmmpmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData8 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmpmmpmpStage0CutBox8 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (25487) 62500), 1), ((mkRat (93) 1000), (mkRat (228057) 1000000)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (231101) 500000), (mkRat (589973) 1000000)), ((mkRat (17641) 62500), (mkRat (598881) 1000000)), ((mkRat (11713) 20000), (mkRat (878723) 1000000)), ((mkRat (812943) 1000000), 1), ((mkRat (28209) 50000), (mkRat (845811) 1000000)), ((mkRat (672571) 1000000), (mkRat (441077) 500000)), ((mkRat (379181) 500000), 1), ((mkRat (591839) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (715537) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox7 bittt_node_rmmpmmpmpStage0CutData8 = some bittt_node_rmmpmmpmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData9 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmpmmpmpStage0CutBox9 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (25487) 62500), (mkRat (918511) 1000000)), ((mkRat (93) 1000), (mkRat (228057) 1000000)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (231101) 500000), (mkRat (589973) 1000000)), ((mkRat (17641) 62500), (mkRat (598881) 1000000)), ((mkRat (11713) 20000), (mkRat (878723) 1000000)), ((mkRat (812943) 1000000), 1), ((mkRat (144211) 250000), (mkRat (419633) 500000)), ((mkRat (169191) 250000), (mkRat (54779) 62500)), ((mkRat (379181) 500000), 1), ((mkRat (591839) 1000000), (mkRat (430257) 500000)), ((mkRat (23587) 62500), (mkRat (715537) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox8 bittt_node_rmmpmmpmpStage0CutData9 = some bittt_node_rmmpmmpmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData10 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmpmmpmpStage0CutBox10 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (25487) 62500), (mkRat (918511) 1000000)), ((mkRat (93) 1000), (mkRat (228057) 1000000)), ((mkRat (297871) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (39571) 250000)), ((mkRat (231101) 500000), (mkRat (589973) 1000000)), ((mkRat (17641) 62500), (mkRat (598881) 1000000)), ((mkRat (11713) 20000), (mkRat (865069) 1000000)), ((mkRat (812943) 1000000), 1), ((mkRat (144211) 250000), (mkRat (419633) 500000)), ((mkRat (362301) 500000), (mkRat (54779) 62500)), ((mkRat (379181) 500000), 1), ((mkRat (77577) 125000), (mkRat (430257) 500000)), ((mkRat (10141) 25000), (mkRat (707181) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox9 bittt_node_rmmpmmpmpStage0CutData10 = some bittt_node_rmmpmmpmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData11 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmpmmpmpStage0CutBox11 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (25487) 62500), (mkRat (918511) 1000000)), ((mkRat (93) 1000), (mkRat (228057) 1000000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (589973) 1000000)), ((mkRat (156477) 500000), (mkRat (598881) 1000000)), ((mkRat (327739) 500000), (mkRat (865069) 1000000)), ((mkRat (812943) 1000000), 1), ((mkRat (144211) 250000), (mkRat (419633) 500000)), ((mkRat (362301) 500000), (mkRat (54779) 62500)), ((mkRat (379181) 500000), 1), ((mkRat (77577) 125000), (mkRat (427441) 500000)), ((mkRat (10141) 25000), (mkRat (707181) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox10 bittt_node_rmmpmmpmpStage0CutData11 = some bittt_node_rmmpmmpmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData12 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmpmmpmpStage0CutBox12 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (25487) 62500), (mkRat (918511) 1000000)), ((mkRat (93) 1000), (mkRat (52111) 250000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (573021) 1000000)), ((mkRat (156477) 500000), (mkRat (574201) 1000000)), ((mkRat (327739) 500000), (mkRat (865069) 1000000)), ((mkRat (812943) 1000000), 1), ((mkRat (144211) 250000), (mkRat (419633) 500000)), ((mkRat (362301) 500000), (mkRat (54779) 62500)), ((mkRat (379181) 500000), 1), ((mkRat (77577) 125000), (mkRat (427441) 500000)), ((mkRat (10141) 25000), (mkRat (2789) 4000))]
theorem bittt_node_rmmpmmpmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox11 bittt_node_rmmpmmpmpStage0CutData12 = some bittt_node_rmmpmmpmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData13 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmpmmpmpStage0CutBox13 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (223081) 500000), (mkRat (918511) 1000000)), ((mkRat (81) 800), (mkRat (52111) 250000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (573021) 1000000)), ((mkRat (156477) 500000), (mkRat (560767) 1000000)), ((mkRat (327739) 500000), (mkRat (865069) 1000000)), ((mkRat (832199) 1000000), 1), ((mkRat (144211) 250000), (mkRat (419633) 500000)), ((mkRat (362301) 500000), (mkRat (54779) 62500)), ((mkRat (777729) 1000000), 1), ((mkRat (77577) 125000), (mkRat (427441) 500000)), ((mkRat (10141) 25000), (mkRat (2789) 4000))]
theorem bittt_node_rmmpmmpmpStage0Cut13_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox12 bittt_node_rmmpmmpmpStage0CutData13 = some bittt_node_rmmpmmpmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData14 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmpmmpmpStage0CutBox14 : Box := [((mkRat (693303) 1000000), 1), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (52111) 250000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (573021) 1000000)), ((mkRat (156477) 500000), (mkRat (560767) 1000000)), ((mkRat (327739) 500000), (mkRat (865069) 1000000)), ((mkRat (418513) 500000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (362301) 500000), (mkRat (873987) 1000000)), ((mkRat (777729) 1000000), 1), ((mkRat (77577) 125000), (mkRat (427441) 500000)), ((mkRat (10141) 25000), (mkRat (2789) 4000))]
theorem bittt_node_rmmpmmpmpStage0Cut14_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox13 bittt_node_rmmpmmpmpStage0CutData14 = some bittt_node_rmmpmmpmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData15 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmpmmpmpStage0CutBox15 : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (52111) 250000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (46853) 500000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (573021) 1000000)), ((mkRat (156477) 500000), (mkRat (272513) 500000)), ((mkRat (327739) 500000), (mkRat (168991) 200000)), ((mkRat (418513) 500000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (777729) 1000000), 1), ((mkRat (77577) 125000), (mkRat (427441) 500000)), ((mkRat (10141) 25000), (mkRat (2789) 4000))]
theorem bittt_node_rmmpmmpmpStage0Cut15_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox14 bittt_node_rmmpmmpmpStage0CutData15 = some bittt_node_rmmpmmpmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData16 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmpmmpmpStage0CutBox16 : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (52111) 250000)), ((mkRat (78817) 250000), (mkRat (91249) 226750)), ((mkRat (46853) 500000), (mkRat (72209) 500000)), ((mkRat (231101) 500000), (mkRat (573021) 1000000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (327739) 500000), (mkRat (168991) 200000)), ((mkRat (418513) 500000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (777729) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (347139) 500000))]
theorem bittt_node_rmmpmmpmpStage0Cut16_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox15 bittt_node_rmmpmmpmpStage0CutData16 = some bittt_node_rmmpmmpmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData17 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmpmmpmpStage0CutBox17 : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (52111) 250000)), ((mkRat (325827) 1000000), (mkRat (91249) 226750)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (573021) 1000000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (418513) 500000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (777729) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (684839) 1000000))]
theorem bittt_node_rmmpmmpmpStage0Cut17_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox16 bittt_node_rmmpmmpmpStage0CutData17 = some bittt_node_rmmpmmpmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData18 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 85).take 5
def bittt_node_rmmpmmpmpStage0CutBox18 : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (777729) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage0Cut18_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox17 bittt_node_rmmpmmpmpStage0CutData18 = some bittt_node_rmmpmmpmpStage0CutBox18 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage0CutData19 : List Cut := (bittt_node_rmmpmmpmpStage0.coordinate.updates.drop 90).take 1
def bittt_node_rmmpmmpmpStage0CutBox19 : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage0Cut19_checked : fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0CutBox18 bittt_node_rmmpmmpmpStage0CutData19 = some bittt_node_rmmpmmpmpStage0CutBox19 := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0.coordinate.updates = some bittt_node_rmmpmmpmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmpmmpmpStage0CutData1 ++ (bittt_node_rmmpmmpmpStage0CutData2 ++ (bittt_node_rmmpmmpmpStage0CutData3 ++ (bittt_node_rmmpmmpmpStage0CutData4 ++ (bittt_node_rmmpmmpmpStage0CutData5 ++ (bittt_node_rmmpmmpmpStage0CutData6 ++ (bittt_node_rmmpmmpmpStage0CutData7 ++ (bittt_node_rmmpmmpmpStage0CutData8 ++ (bittt_node_rmmpmmpmpStage0CutData9 ++ (bittt_node_rmmpmmpmpStage0CutData10 ++ (bittt_node_rmmpmmpmpStage0CutData11 ++ (bittt_node_rmmpmmpmpStage0CutData12 ++ (bittt_node_rmmpmmpmpStage0CutData13 ++ (bittt_node_rmmpmmpmpStage0CutData14 ++ (bittt_node_rmmpmmpmpStage0CutData15 ++ (bittt_node_rmmpmmpmpStage0CutData16 ++ (bittt_node_rmmpmmpmpStage0CutData17 ++ (bittt_node_rmmpmmpmpStage0CutData18 ++ (bittt_node_rmmpmmpmpStage0CutData19))))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmpmmpmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmpmpStage0CutBox19 = bittt_node_rmmpmmpmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0Input updates = some bittt_node_rmmpmmpmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmpmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut17_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage0Cut18_checked (bittt_node_rmmpmmpmpStage0Cut19_checked))))))))))))))))))))

theorem bittt_node_rmmpmmpmpStage0Coordinate_checked :
    bittt_node_rmmpmmpmpStage0.coordinate.check .bittt bittt_node_rmmpmmpmpStage0Input bittt_node_rmmpmmpmpStage0Facts6 bittt_node_rmmpmmpmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmpmpStage0Factors_checked bittt_node_rmmpmmpmpStage0Cuts_checked

theorem bittt_node_rmmpmmpmpStage0_checked : bittt_node_rmmpmmpmpStage0.check .bittt bittt_node_rmmpmmpmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmpmpStage0Signs_checked bittt_node_rmmpmmpmpStage0Area_checked (bittt_node_rmmpmmpmpStage0Records_eq ▸ bittt_node_rmmpmmpmpStage0Coordinate_checked)

def bittt_node_rmmpmmpmpStage1Input : Box := [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]

def bittt_node_rmmpmmpmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmpmpStage1SignData1 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 0).take 8
def bittt_node_rmmpmmpmpStage1Facts1 : List SFact := bittt_node_rmmpmmpmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts0
theorem bittt_node_rmmpmmpmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts0 bittt_node_rmmpmmpmpStage1SignData1 = some bittt_node_rmmpmmpmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1SignData2 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 8).take 8
def bittt_node_rmmpmmpmpStage1Facts2 : List SFact := bittt_node_rmmpmmpmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts1
theorem bittt_node_rmmpmmpmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts1 bittt_node_rmmpmmpmpStage1SignData2 = some bittt_node_rmmpmmpmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1SignData3 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 16).take 8
def bittt_node_rmmpmmpmpStage1Facts3 : List SFact := bittt_node_rmmpmmpmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts2
theorem bittt_node_rmmpmmpmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts2 bittt_node_rmmpmmpmpStage1SignData3 = some bittt_node_rmmpmmpmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1SignData4 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 24).take 8
def bittt_node_rmmpmmpmpStage1Facts4 : List SFact := bittt_node_rmmpmmpmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts3
theorem bittt_node_rmmpmmpmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts3 bittt_node_rmmpmmpmpStage1SignData4 = some bittt_node_rmmpmmpmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1SignData5 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 32).take 8
def bittt_node_rmmpmmpmpStage1Facts5 : List SFact := bittt_node_rmmpmmpmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts4
theorem bittt_node_rmmpmmpmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts4 bittt_node_rmmpmmpmpStage1SignData5 = some bittt_node_rmmpmmpmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1SignData6 : List SignStep := (bittt_node_rmmpmmpmpStage1.signs.drop 40).take 5
def bittt_node_rmmpmmpmpStage1Facts6 : List SFact := bittt_node_rmmpmmpmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpmpStage1Facts5
theorem bittt_node_rmmpmmpmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts5 bittt_node_rmmpmmpmpStage1SignData6 = some bittt_node_rmmpmmpmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts0 bittt_node_rmmpmmpmpStage1.signs = some bittt_node_rmmpmmpmpStage1Facts6 := by
  let chunks := bittt_node_rmmpmmpmpStage1SignData1 ++ (bittt_node_rmmpmmpmpStage1SignData2 ++ (bittt_node_rmmpmmpmpStage1SignData3 ++ (bittt_node_rmmpmmpmpStage1SignData4 ++ (bittt_node_rmmpmmpmpStage1SignData5 ++ (bittt_node_rmmpmmpmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmpmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts0 steps = some bittt_node_rmmpmmpmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmpmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmpmmpmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmpmmpmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmpmmpmpStage1Signs4_checked (replaySigns_compose bittt_node_rmmpmmpmpStage1Signs5_checked (bittt_node_rmmpmmpmpStage1Signs6_checked))))))

theorem bittt_node_rmmpmmpmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Seeds_checked : bittt_node_rmmpmmpmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage1Seeds0_checked, bittt_node_rmmpmmpmpStage1Seeds1_checked, bittt_node_rmmpmmpmpStage1Seeds2_checked, bittt_node_rmmpmmpmpStage1Seeds3_checked, bittt_node_rmmpmmpmpStage1Seeds4_checked, bittt_node_rmmpmmpmpStage1Seeds5_checked]

def bittt_node_rmmpmmpmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (693303) 1000000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115272736001) 125000000000))⟩,
    ⟨35, true, ((mkRat (109245179247) 250000000000))⟩,
    ⟨38, true, ((mkRat (627020470611) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (212758280673) 500000000000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (9848627181) 25000000000))⟩,
    ⟨37, false, ((mkRat (598089893) 800000000))⟩,
    ⟨38, false, ((mkRat (369929641) 400000000))⟩,
    ⟨45, false, ((mkRat (8055138311) 62500000000))⟩,
    ⟨48, false, ((mkRat (613858778799) 1000000000000))⟩,
    ⟨49, false, ((mkRat (142293659057) 200000000000))⟩,
    ⟨58, false, ((mkRat (103822697691) 250000000000))⟩,
    ⟨134, false, ((mkRat (67713018701) 125000000000))⟩,
    ⟨345, false, ((mkRat (148949200329) 250000000000))⟩,
    ⟨347, false, ((mkRat (246847769777) 500000000000))⟩,
    ⟨348, false, ((mkRat (1231647) 2500000))⟩,
    ⟨357, false, ((mkRat (165919320903) 250000000000))⟩,
    ⟨457, false, ((mkRat (90968264757) 200000000000))⟩,
    ⟨458, false, ((mkRat (340642061117) 1000000000000))⟩,
    ⟨459, false, ((mkRat (208431333261) 500000000000))⟩,
    ⟨489, false, ((mkRat (306659) 1000000))⟩,
    ⟨468, false, ((mkRat (154643) 1000000))⟩,
    ⟨39, true, ((mkRat (58489) 200000))⟩,
    ⟨48, true, ((mkRat (475389) 1000000))⟩,
    ⟨145, true, ((mkRat (62479) 500000))⟩,
    ⟨58, true, ((mkRat (271049) 1000000))⟩,
    ⟨56, true, ((mkRat (9939) 100000))⟩,
    ⟨156, true, ((mkRat (111857) 1000000))⟩,
    ⟨78, true, ((mkRat (208103) 1000000))⟩,
    ⟨89, true, ((mkRat (132737) 500000))⟩,
    ⟨489, true, ((mkRat (130221) 1000000))⟩,
    ⟨356, true, ((mkRat (139939) 500000))⟩,
    ⟨179, true, ((mkRat (41859) 200000))⟩,
    ⟨479, true, ((mkRat (33719) 200000))⟩,
    ⟨39, true, ((mkRat (303713) 1000000))⟩,
    ⟨38, true, ((mkRat (662187) 1000000))⟩,
    ⟨158, true, ((mkRat (297857) 1000000))⟩,
    ⟨348, true, ((mkRat (316221) 1000000))⟩,
    ⟨358, true, ((mkRat (515143) 1000000))⟩,
    ⟨579, true, ((mkRat (1383) 10000))⟩,
    ⟨489, true, ((mkRat (33667) 200000))⟩,
    ⟨569, true, ((mkRat (73643) 500000))⟩,
    ⟨56, true, ((mkRat (13987) 125000))⟩,
    ⟨156, true, ((mkRat (57717) 500000))⟩,
    ⟨468, true, ((mkRat (49899) 500000))⟩,
    ⟨567, false, ((mkRat (110521) 500000))⟩,
    ⟨158, true, ((mkRat (150717) 500000))⟩,
    ⟨348, true, ((mkRat (70867) 200000))⟩,
    ⟨458, true, ((mkRat (142899) 500000))⟩,
    ⟨459, true, ((mkRat (166643) 500000))⟩,
    ⟨48, true, ((mkRat (497671) 1000000))⟩,
    ⟨49, true, ((mkRat (530381) 1000000))⟩,
    ⟨468, true, ((mkRat (50657) 500000))⟩,
    ⟨489, true, ((mkRat (87041) 500000))⟩,
    ⟨145, true, ((mkRat (8219) 62500))⟩,
    ⟨58, true, ((mkRat (11601) 40000))⟩,
    ⟨156, true, ((mkRat (59099) 500000))⟩,
    ⟨78, true, ((mkRat (231437) 1000000))⟩,
    ⟨89, true, ((mkRat (284061) 1000000))⟩,
    ⟨359, true, ((mkRat (19943) 100000))⟩,
    ⟨356, true, ((mkRat (152311) 500000))⟩,
    ⟨569, true, ((mkRat (1939) 12500))⟩,
    ⟨489, true, ((mkRat (87663) 500000))⟩,
    ⟨479, true, ((mkRat (178411) 1000000))⟩,
    ⟨38, true, ((mkRat (340387) 500000))⟩,
    ⟨158, true, ((mkRat (152099) 500000))⟩,
    ⟨348, true, ((mkRat (180663) 500000))⟩,
    ⟨458, true, ((mkRat (143657) 500000))⟩,
    ⟨358, true, ((mkRat (546497) 1000000))⟩,
    ⟨579, true, ((mkRat (140617) 1000000))⟩,
    ⟨569, true, ((mkRat (1599) 10000))⟩,
    ⟨56, true, ((mkRat (115759) 1000000))⟩,
    ⟨489, true, ((mkRat (4427) 25000))⟩,
    ⟨156, true, ((mkRat (14869) 125000))⟩,
    ⟨468, true, ((mkRat (25901) 250000))⟩,
    ⟨158, true, ((mkRat (38119) 125000))⟩,
    ⟨348, true, ((mkRat (9077) 25000))⟩,
    ⟨458, true, ((mkRat (72401) 250000))⟩,
    ⟨459, true, ((mkRat (3459) 10000))⟩,
    ⟨48, true, ((mkRat (504927) 1000000))⟩,
    ⟨49, true, ((mkRat (109981) 200000))⟩,
    ⟨468, true, ((mkRat (52057) 500000))⟩,
    ⟨489, true, ((mkRat (184321) 1000000))⟩,
    ⟨145, true, ((mkRat (16643) 125000))⟩,
    ⟨58, true, ((mkRat (297711) 1000000))⟩,
    ⟨59, true, ((mkRat (142413) 500000))⟩,
    ⟨156, true, ((mkRat (59803) 500000))⟩,
    ⟨78, true, ((mkRat (9571) 40000))⟩,
    ⟨89, true, ((mkRat (17949) 62500))⟩,
    ⟨359, true, ((mkRat (202477) 1000000))⟩,
    ⟨356, true, ((mkRat (311317) 1000000))⟩,
    ⟨479, true, ((mkRat (9001) 50000))⟩,
    ⟨38, true, ((mkRat (683897) 1000000))⟩,
    ⟨158, true, ((mkRat (152803) 500000))⟩,
    ⟨348, true, ((mkRat (370321) 1000000))⟩,
    ⟨458, true, ((mkRat (145057) 500000))⟩,
    ⟨358, true, ((mkRat (276357) 500000))⟩,
    ⟨569, true, ((mkRat (81541) 500000))⟩,
    ⟨56, true, ((mkRat (29201) 250000))⟩,
    ⟨69, true, ((mkRat (4473) 12500))⟩,
    ⟨156, true, ((mkRat (14973) 125000))⟩,
    ⟨346, false, ((mkRat (169373) 1000000))⟩,
    ⟨468, true, ((mkRat (26461) 250000))⟩,
    ⟨158, true, ((mkRat (38223) 125000))⟩,
    ⟨458, true, ((mkRat (72961) 250000))⟩,
    ⟨459, true, ((mkRat (174541) 500000))⟩,
    ⟨46, true, ((mkRat (107307) 1000000))⟩,
    ⟨48, true, ((mkRat (127381) 250000))⟩,
    ⟨468, true, ((mkRat (10623) 100000))⟩,
    ⟨489, true, ((mkRat (186883) 1000000))⟩,
    ⟨145, true, ((mkRat (16729) 125000))⟩,
    ⟨58, true, ((mkRat (75081) 250000))⟩,
    ⟨59, true, ((mkRat (57527) 200000))⟩,
    ⟨156, true, ((mkRat (120021) 1000000))⟩,
    ⟨78, true, ((mkRat (15101) 62500))⟩,
    ⟨89, true, ((mkRat (288989) 1000000))⟩,
    ⟨359, true, ((mkRat (203981) 1000000))⟩,
    ⟨356, true, ((mkRat (156893) 500000))⟩,
    ⟨479, true, ((mkRat (181211) 1000000))⟩,
    ⟨38, true, ((mkRat (342851) 500000))⟩,
    ⟨49, true, ((mkRat (558147) 1000000))⟩,
    ⟨158, true, ((mkRat (306021) 1000000))⟩,
    ⟨348, true, ((mkRat (372883) 1000000))⟩,
    ⟨458, true, ((mkRat (29223) 100000))⟩,
    ⟨358, true, ((mkRat (554961) 1000000))⟩,
    ⟨569, true, ((mkRat (5137) 31250))⟩,
    ⟨56, true, ((mkRat (117189) 1000000))⟩,
    ⟨69, true, ((mkRat (180929) 500000))⟩,
    ⟨156, true, ((mkRat (24017) 200000))⟩,
    ⟨346, false, ((mkRat (84337) 500000))⟩,
    ⟨468, true, ((mkRat (106887) 1000000))⟩,
    ⟨49, true, ((mkRat (112433) 200000))⟩,
    ⟨158, true, ((mkRat (61217) 200000))⟩,
    ⟨458, true, ((mkRat (292887) 1000000))⟩,
    ⟨459, true, ((mkRat (21899) 62500))⟩,
    ⟨46, true, ((mkRat (107459) 1000000))⟩,
    ⟨48, true, ((mkRat (255769) 500000))⟩,
    ⟨468, true, ((mkRat (53517) 500000))⟩,
    ⟨489, true, ((mkRat (188329) 1000000))⟩,
    ⟨145, true, ((mkRat (134133) 1000000))⟩,
    ⟨58, true, ((mkRat (942) 3125))⟩,
    ⟨59, true, ((mkRat (11553) 40000))⟩,
    ⟨156, true, ((mkRat (24037) 200000))⟩,
    ⟨78, true, ((mkRat (121387) 500000))⟩,
    ⟨89, true, ((mkRat (28969) 100000))⟩,
    ⟨359, true, ((mkRat (102333) 500000))⟩,
    ⟨356, true, ((mkRat (15739) 50000))⟩,
    ⟨569, true, ((mkRat (165009) 1000000))⟩,
    ⟨479, true, ((mkRat (181671) 1000000))⟩,
    ⟨38, true, ((mkRat (686403) 1000000))⟩,
    ⟨49, true, ((mkRat (562317) 1000000))⟩,
    ⟨158, true, ((mkRat (61237) 200000))⟩,
    ⟨348, true, ((mkRat (374329) 1000000))⟩,
    ⟨458, true, ((mkRat (146517) 500000))⟩,
    ⟨459, true, ((mkRat (351009) 1000000))⟩,
    ⟨358, true, ((mkRat (556051) 1000000))⟩,
    ⟨56, true, ((mkRat (3667) 31250))⟩,
    ⟨69, true, ((mkRat (22733) 62500))⟩,
    ⟨156, true, ((mkRat (30053) 250000))⟩,
    ⟨346, false, ((mkRat (168279) 1000000))⟩,
    ⟨468, true, ((mkRat (107389) 1000000))⟩,
    ⟨49, true, ((mkRat (564187) 1000000))⟩,
    ⟨158, true, ((mkRat (76553) 250000))⟩,
    ⟨458, true, ((mkRat (293389) 1000000))⟩,
    ⟨46, true, ((mkRat (13443) 125000))⟩,
    ⟨48, true, ((mkRat (512541) 1000000))⟩,
    ⟨468, true, ((mkRat (26867) 250000))⟩,
    ⟨489, true, ((mkRat (94477) 500000))⟩,
    ⟨145, true, ((mkRat (67137) 500000))⟩,
    ⟨58, true, ((mkRat (150989) 500000))⟩,
    ⟨59, true, ((mkRat (28939) 100000))⟩,
    ⟨156, true, ((mkRat (60129) 500000))⟩,
    ⟨78, true, ((mkRat (243291) 1000000))⟩,
    ⟨89, true, ((mkRat (14503) 50000))⟩,
    ⟨359, true, ((mkRat (51249) 250000))⟩,
    ⟨356, true, ((mkRat (315257) 1000000))⟩,
    ⟨569, true, ((mkRat (165539) 1000000))⟩,
    ⟨479, true, ((mkRat (181917) 1000000))⟩,
    ⟨38, true, ((mkRat (686773) 1000000))⟩,
    ⟨49, true, ((mkRat (35267) 62500))⟩,
    ⟨158, true, ((mkRat (153129) 500000))⟩,
    ⟨348, true, ((mkRat (187477) 500000))⟩,
    ⟨458, true, ((mkRat (73367) 250000))⟩,
    ⟨459, true, ((mkRat (351539) 1000000))⟩,
    ⟨358, true, ((mkRat (278277) 500000))⟩,
    ⟨56, true, ((mkRat (117419) 1000000))⟩,
    ⟨39, true, ((mkRat (12149) 40000))⟩,
    ⟨69, true, ((mkRat (364619) 1000000))⟩,
    ⟨156, true, ((mkRat (120271) 1000000))⟩,
    ⟨346, false, ((mkRat (42027) 250000))⟩,
    ⟨468, true, ((mkRat (861) 8000))⟩,
    ⟨38, true, ((mkRat (137357) 200000))⟩,
    ⟨49, true, ((mkRat (565163) 1000000))⟩,
    ⟨158, true, ((mkRat (306271) 1000000))⟩,
    ⟨458, true, ((mkRat (2349) 8000))⟩,
    ⟨39, true, ((mkRat (303727) 1000000))⟩,
    ⟨46, true, ((mkRat (107581) 1000000))⟩,
    ⟨48, true, ((mkRat (128251) 250000))⟩,
    ⟨468, true, ((mkRat (5383) 50000))⟩,
    ⟨489, true, ((mkRat (37863) 200000))⟩,
    ⟨145, true, ((mkRat (6717) 50000))⟩,
    ⟨58, true, ((mkRat (30223) 100000))⟩,
    ⟨59, true, ((mkRat (289831) 1000000))⟩,
    ⟨156, true, ((mkRat (30073) 250000))⟩,
    ⟨78, true, ((mkRat (243543) 1000000))⟩,
    ⟨89, true, ((mkRat (11609) 40000))⟩,
    ⟨359, true, ((mkRat (102579) 500000))⟩,
    ⟨356, true, ((mkRat (7887) 25000))⟩,
    ⟨569, true, ((mkRat (41451) 250000))⟩,
    ⟨479, true, ((mkRat (182027) 1000000))⟩,
    ⟨38, true, ((mkRat (85869) 125000))⟩,
    ⟨49, true, ((mkRat (1413) 2500))⟩,
    ⟨158, true, ((mkRat (76573) 250000))⟩,
    ⟨348, true, ((mkRat (75063) 200000))⟩,
    ⟨458, true, ((mkRat (14683) 50000))⟩,
    ⟨459, true, ((mkRat (87951) 250000))⟩,
    ⟨358, true, ((mkRat (27841) 50000))⟩,
    ⟨56, true, ((mkRat (58727) 500000))⟩,
    ⟨39, true, ((mkRat (151879) 500000))⟩,
    ⟨69, true, ((mkRat (182559) 500000))⟩,
    ⟨156, true, ((mkRat (60149) 500000))⟩,
    ⟨346, false, ((mkRat (16801) 100000))⟩,
    ⟨468, true, ((mkRat (107749) 1000000))⟩,
    ⟨38, true, ((mkRat (686983) 1000000))⟩,
    ⟨49, true, ((mkRat (565699) 1000000))⟩,
    ⟨158, true, ((mkRat (153149) 500000))⟩,
    ⟨458, true, ((mkRat (293749) 1000000))⟩,
    ⟨39, true, ((mkRat (75941) 250000))⟩,
    ⟨46, true, ((mkRat (53801) 500000))⟩,
    ⟨48, true, ((mkRat (128313) 250000))⟩,
    ⟨468, true, ((mkRat (107769) 1000000))⟩,
    ⟨489, true, ((mkRat (18949) 100000))⟩,
    ⟨145, true, ((mkRat (67187) 500000))⟩,
    ⟨58, true, ((mkRat (302363) 1000000))⟩,
    ⟨59, true, ((mkRat (5801) 20000))⟩,
    ⟨156, true, ((mkRat (120309) 1000000))⟩,
    ⟨78, true, ((mkRat (243669) 1000000))⟩,
    ⟨89, true, ((mkRat (290317) 1000000))⟩,
    ⟨359, true, ((mkRat (205257) 1000000))⟩,
    ⟨356, true, ((mkRat (315601) 1000000))⟩,
    ⟨569, true, ((mkRat (165943) 1000000))⟩,
    ⟨479, true, ((mkRat (22761) 125000))⟩,
    ⟨38, true, ((mkRat (687081) 1000000))⟩,
    ⟨49, true, ((mkRat (14143) 25000))⟩,
    ⟨158, true, ((mkRat (306309) 1000000))⟩,
    ⟨348, true, ((mkRat (37549) 100000))⟩,
    ⟨458, true, ((mkRat (293769) 1000000))⟩,
    ⟨459, true, ((mkRat (351943) 1000000))⟩,
    ⟨56, true, ((mkRat (117473) 1000000))⟩,
    ⟨39, true, ((mkRat (303783) 1000000))⟩,
    ⟨69, true, ((mkRat (45673) 125000))⟩,
    ⟨156, true, ((mkRat (15039) 125000))⟩,
    ⟨346, false, ((mkRat (83981) 500000))⟩,
    ⟨468, true, ((mkRat (26953) 250000))⟩,
    ⟨38, true, ((mkRat (6871) 10000))⟩,
    ⟨49, true, ((mkRat (282993) 500000))⟩,
    ⟨158, true, ((mkRat (38289) 125000))⟩,
    ⟨458, true, ((mkRat (73453) 250000))⟩,
    ⟨39, true, ((mkRat (151893) 500000))⟩,
    ⟨46, true, ((mkRat (107613) 1000000))⟩,
    ⟨48, true, ((mkRat (513377) 1000000))⟩,
    ⟨468, true, ((mkRat (53911) 500000))⟩,
    ⟨489, true, ((mkRat (189583) 1000000))⟩,
    ⟨145, true, ((mkRat (134391) 1000000))⟩,
    ⟨59, true, ((mkRat (36271) 125000))⟩,
    ⟨156, true, ((mkRat (60159) 500000))⟩,
    ⟨78, true, ((mkRat (48747) 200000))⟩,
    ⟨89, true, ((mkRat (145181) 500000))⟩,
    ⟨356, true, ((mkRat (19729) 62500))⟩,
    ⟨569, true, ((mkRat (166017) 1000000))⟩,
    ⟨479, true, ((mkRat (91059) 500000))⟩,
    ⟨14, true, ((mkRat (320391) 1000000))⟩,
    ⟨38, true, ((mkRat (171787) 250000))⟩,
    ⟨49, true, ((mkRat (565997) 1000000))⟩,
    ⟨158, true, ((mkRat (153159) 500000))⟩,
    ⟨348, true, ((mkRat (375583) 1000000))⟩,
    ⟨458, true, ((mkRat (146911) 500000))⟩,
    ⟨459, true, ((mkRat (352017) 1000000))⟩,
    ⟨358, true, ((mkRat (6963) 12500))⟩,
    ⟨56, true, ((mkRat (58741) 500000))⟩,
    ⟨39, true, ((mkRat (60759) 200000))⟩,
    ⟨69, true, ((mkRat (182763) 500000))⟩,
    ⟨156, true, ((mkRat (120319) 1000000))⟩,
    ⟨468, true, ((mkRat (21569) 200000))⟩,
    ⟨38, true, ((mkRat (687157) 1000000))⟩,
    ⟨49, true, ((mkRat (566139) 1000000))⟩,
    ⟨158, true, ((mkRat (306319) 1000000))⟩,
    ⟨458, true, ((mkRat (58769) 200000))⟩,
    ⟨48, true, ((mkRat (513443) 1000000))⟩,
    ⟨468, true, ((mkRat (2157) 20000))⟩,
    ⟨489, true, ((mkRat (189631) 1000000))⟩,
    ⟨145, true, ((mkRat (84) 625))⟩,
    ⟨58, true, ((mkRat (302467) 1000000))⟩,
    ⟨156, true, ((mkRat (60161) 500000))⟩,
    ⟨78, true, ((mkRat (30471) 125000))⟩,
    ⟨89, true, ((mkRat (145193) 500000))⟩,
    ⟨356, true, ((mkRat (63139) 200000))⟩,
    ⟨569, true, ((mkRat (20757) 125000))⟩,
    ⟨479, true, ((mkRat (91067) 500000))⟩,
    ⟨13, true, ((mkRat (175217) 250000))⟩,
    ⟨14, true, ((mkRat (801) 2500))⟩,
    ⟨16, true, ((mkRat (82701) 250000))⟩,
    ⟨18, true, ((mkRat (350893) 500000))⟩,
    ⟨347, true, ((mkRat (184067) 500000))⟩,
    ⟨348, true, ((mkRat (375631) 1000000))⟩,
    ⟨458, true, ((mkRat (5877) 20000))⟩,
    ⟨56, true, ((mkRat (117487) 1000000))⟩,
    ⟨468, true, ((mkRat (53931) 500000))⟩]
theorem bittt_node_rmmpmmpmpStage1Records_eq : bittt_node_rmmpmmpmpStage1Records = bittt_node_rmmpmmpmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmpmpStage1Area0_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area1_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area2_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area3_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area4_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area5_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area6_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area7_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area8_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area9_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area10_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area11_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area12_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area13_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area14_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area15_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area16_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area17_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area18_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area19_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area20_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area21_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area22_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area23_checked :
    bittt_node_rmmpmmpmpStage1.area.checkSlice .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Area_checked :
    bittt_node_rmmpmmpmpStage1.area.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmpmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12)] bittt_node_rmmpmmpmpStage1Records_eq (by decide +kernel) bittt_node_rmmpmmpmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage1Area0_checked, bittt_node_rmmpmmpmpStage1Area1_checked, bittt_node_rmmpmmpmpStage1Area2_checked, bittt_node_rmmpmmpmpStage1Area3_checked, bittt_node_rmmpmmpmpStage1Area4_checked, bittt_node_rmmpmmpmpStage1Area5_checked, bittt_node_rmmpmmpmpStage1Area6_checked, bittt_node_rmmpmmpmpStage1Area7_checked, bittt_node_rmmpmmpmpStage1Area8_checked, bittt_node_rmmpmmpmpStage1Area9_checked, bittt_node_rmmpmmpmpStage1Area10_checked, bittt_node_rmmpmmpmpStage1Area11_checked, bittt_node_rmmpmmpmpStage1Area12_checked, bittt_node_rmmpmmpmpStage1Area13_checked, bittt_node_rmmpmmpmpStage1Area14_checked, bittt_node_rmmpmmpmpStage1Area15_checked, bittt_node_rmmpmmpmpStage1Area16_checked, bittt_node_rmmpmmpmpStage1Area17_checked, bittt_node_rmmpmmpmpStage1Area18_checked, bittt_node_rmmpmmpmpStage1Area19_checked, bittt_node_rmmpmmpmpStage1Area20_checked, bittt_node_rmmpmmpmpStage1Area21_checked, bittt_node_rmmpmmpmpStage1Area22_checked, bittt_node_rmmpmmpmpStage1Area23_checked]

theorem bittt_node_rmmpmmpmpStage1Factors0_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Factors1_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Factors2_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Factors3_checked :
    (listSlice bittt_node_rmmpmmpmpStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Factors_checked : bittt_node_rmmpmmpmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpmpStage1Factors0_checked, bittt_node_rmmpmmpmpStage1Factors1_checked, bittt_node_rmmpmmpmpStage1Factors2_checked, bittt_node_rmmpmmpmpStage1Factors3_checked]

def bittt_node_rmmpmmpmpStage1CutData1 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmpmpStage1CutBox1 : Box := [((mkRat (80297) 100000), (mkRat (198493) 200000)), ((mkRat (59297) 125000), (mkRat (908021) 1000000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (773571) 1000000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1CutData1 = some bittt_node_rmmpmmpmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData2 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmpmpStage1CutBox2 : Box := [((mkRat (807183) 1000000), (mkRat (198493) 200000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (208387) 250000)), ((mkRat (773571) 1000000), (mkRat (1091) 1250)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox1 bittt_node_rmmpmmpmpStage1CutData2 = some bittt_node_rmmpmmpmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData3 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmpmpStage1CutBox3 : Box := [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (773571) 1000000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox2 bittt_node_rmmpmmpmpStage1CutData3 = some bittt_node_rmmpmmpmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData4 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmpmmpmpStage1CutBox4 : Box := [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (192167) 500000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (509107) 1000000)), ((mkRat (346259) 1000000), (mkRat (258017) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (103341) 125000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), (mkRat (498543) 500000)), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))]
theorem bittt_node_rmmpmmpmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox3 bittt_node_rmmpmmpmpStage1CutData4 = some bittt_node_rmmpmmpmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData5 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmpmmpmpStage1CutBox5 : Box := [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (192167) 500000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (509107) 1000000)), ((mkRat (367721) 1000000), (mkRat (258017) 500000)), ((mkRat (676967) 1000000), (mkRat (401347) 500000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (103341) 125000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), (mkRat (498543) 500000)), ((mkRat (691133) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (130317) 200000))]
theorem bittt_node_rmmpmmpmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox4 bittt_node_rmmpmmpmpStage1CutData5 = some bittt_node_rmmpmmpmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData6 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmpmmpmpStage1CutBox6 : Box := [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (192167) 500000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (509107) 1000000)), ((mkRat (368233) 1000000), (mkRat (126817) 250000)), ((mkRat (676967) 1000000), (mkRat (401347) 500000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (103341) 125000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), (mkRat (498543) 500000)), ((mkRat (691133) 1000000), (mkRat (848191) 1000000)), ((mkRat (439043) 1000000), (mkRat (637711) 1000000))]
theorem bittt_node_rmmpmmpmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox5 bittt_node_rmmpmmpmpStage1CutData6 = some bittt_node_rmmpmmpmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmpmmpmpStage1CutData7 : List Cut := (bittt_node_rmmpmmpmpStage1.coordinate.updates.drop 30).take 1
def bittt_node_rmmpmmpmpStage1CutBox7 : Box := [((mkRat (807183) 1000000), (mkRat (224901) 250000)), ((mkRat (59297) 125000), (mkRat (112579) 125000)), ((mkRat (5121) 50000), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (192167) 500000)), ((mkRat (51689) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (509107) 1000000)), ((mkRat (368233) 1000000), (mkRat (126817) 250000)), ((mkRat (722869) 1000000), (mkRat (401347) 500000)), ((mkRat (447877) 500000), 1), ((mkRat (81059) 125000), (mkRat (414987) 500000)), ((mkRat (103341) 125000), (mkRat (1091) 1250)), ((mkRat (177213) 200000), (mkRat (498543) 500000)), ((mkRat (691133) 1000000), (mkRat (848191) 1000000)), ((mkRat (439043) 1000000), (mkRat (637711) 1000000))]
theorem bittt_node_rmmpmmpmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1CutBox6 bittt_node_rmmpmmpmpStage1CutData7 = some bittt_node_rmmpmmpmpStage1CutBox7 := by
  decide +kernel

theorem bittt_node_rmmpmmpmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1.coordinate.updates = some bittt_node_rmmpmmpmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmpmmpmpStage1CutData1 ++ (bittt_node_rmmpmmpmpStage1CutData2 ++ (bittt_node_rmmpmmpmpStage1CutData3 ++ (bittt_node_rmmpmmpmpStage1CutData4 ++ (bittt_node_rmmpmmpmpStage1CutData5 ++ (bittt_node_rmmpmmpmpStage1CutData6 ++ (bittt_node_rmmpmmpmpStage1CutData7))))))
  have hUpdates : chunks = bittt_node_rmmpmmpmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmpmpStage1CutBox7 = bittt_node_rmmpmmpmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1Input updates = some bittt_node_rmmpmmpmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmpmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmpmmpmpStage1Cut6_checked (bittt_node_rmmpmmpmpStage1Cut7_checked))))))))

theorem bittt_node_rmmpmmpmpStage1Coordinate_checked :
    bittt_node_rmmpmmpmpStage1.coordinate.check .bittt bittt_node_rmmpmmpmpStage1Input bittt_node_rmmpmmpmpStage1Facts6 bittt_node_rmmpmmpmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmpmpStage1Factors_checked bittt_node_rmmpmmpmpStage1Cuts_checked

theorem bittt_node_rmmpmmpmpStage1_checked : bittt_node_rmmpmmpmpStage1.check .bittt bittt_node_rmmpmmpmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmpmpStage1Signs_checked bittt_node_rmmpmmpmpStage1Area_checked (bittt_node_rmmpmmpmpStage1Records_eq ▸ bittt_node_rmmpmmpmpStage1Coordinate_checked)

theorem bittt_node_rmmpmmpmpEnd_checked : bittt_node_rmmpmmpmpEnd.check .bittt [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmpmmpmpStage1_checked
  decide +kernel

def bittt_node_rmmpmmpmp : Branch :=
  .refine bittt_node_rmmpmmpmpStage0 (.coordinateEnd bittt_node_rmmpmmpmpEnd)

theorem bittt_node_rmmpmmpmp_checked : bittt_node_rmmpmmpmp.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpmmpmpStage0.check .bittt bittt_node_rmmpmmpmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) && (bittt_node_rmmpmmpmpEnd.check .bittt [((mkRat (693303) 1000000), (mkRat (198493) 200000)), ((mkRat (223081) 500000), (mkRat (908021) 1000000)), ((mkRat (81) 800), (mkRat (196047) 1000000)), ((mkRat (325827) 1000000), (mkRat (49617) 125000)), ((mkRat (46853) 500000), (mkRat (34399) 250000)), ((mkRat (115989) 250000), (mkRat (280383) 500000)), ((mkRat (346259) 1000000), (mkRat (272513) 500000)), ((mkRat (676967) 1000000), (mkRat (168991) 200000)), ((mkRat (848747) 1000000), 1), ((mkRat (597387) 1000000), (mkRat (208387) 250000)), ((mkRat (371239) 500000), (mkRat (873987) 1000000)), ((mkRat (798363) 1000000), 1), ((mkRat (649401) 1000000), (mkRat (425387) 500000)), ((mkRat (85509) 200000), (mkRat (8443) 12500))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true
  rw [bittt_node_rmmpmmpmpStage0_checked, bittt_node_rmmpmmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
