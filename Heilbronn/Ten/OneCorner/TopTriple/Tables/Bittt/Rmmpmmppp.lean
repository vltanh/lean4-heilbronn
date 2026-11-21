module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpmmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmpmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (1282439221) 45350000000)),
    .box (0, 3, 6) true ((mkRat (-20411628357) 226750000000)),
    .box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (21499) 250000)),
    .box (0, 4, 9) false ((mkRat (-28595508309) 226750000000)),
    .box (3, 5, 8) false ((mkRat (3944581517983) 181400000000000)),
    .support ⟨(0, 2, 5), [], 4, ((2, 4, 5), true)⟩ 8 4 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(3, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(3, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(3, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(4, 5, 7), [], 0, ((0, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 0, ((0, 5, 8), false)⟩ 0 2 true,
    .support ⟨(4, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .line ⟨0, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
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
    .plucker ⟨8, 0, 1, 5, 9⟩ ((1, 8, 9), false),
    .plucker ⟨8, 0, 5, 6, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 2) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 3) false, ((mkRat (211891) 500000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (168332697) 1000000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.floor (0, 3, 8) true, ((mkRat (7039044363) 28343750000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (91249) 226750))),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (826049101) 1000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000))),
    (.cap (0, 5, 8) false .box, ((mkRat (53869466781) 100000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (80420479109) 113375000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (22557383) 28343750))),
    (.cap (3, 4, 5) true .box, ((mkRat (173202226849) 226750000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [45, 32, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.fan (0, 5, 8) 9), [46, 16, 35], ⟨areaIndex (0, 5, 9), false, ((mkRat (70539) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [6, 3, 10, 0, 39], ⟨areaIndex (0, 2, 5), true, ((mkRat (64477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 1, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (72903) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 8⟩), [13, 3, 10, 4, 39], ⟨areaIndex (0, 5, 8), true, ((mkRat (5012) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [8, 16, 9, 14, 45], ⟨areaIndex (0, 3, 9), true, ((mkRat (22279) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 22, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (62881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 22, 5, 48], ⟨areaIndex (0, 3, 7), true, ((mkRat (65267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [23, 10, 28, 8, 51], ⟨areaIndex (3, 4, 5), true, ((mkRat (94707) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [23, 10, 28, 8, 49], ⟨areaIndex (0, 4, 9), true, ((mkRat (79357) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [22, 13, 30, 8, 44], ⟨areaIndex (3, 4, 8), true, ((mkRat (141037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 19, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (9809) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 8, 9⟩), [19, 55, 3, 35, 52], ⟨areaIndex (1, 5, 8), true, ((mkRat (109103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 5, 9⟩), [63, 16, 4, 35, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (138647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 9⟩), [27, 16, 13, 35, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (83989) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 62, 57, 3, 8, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (98757) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [61, 3, 13, 66, 9, 62, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (120169) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [55, 23, 35, 8, 16, 59, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (199789) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [55, 23, 35, 8, 16, 59, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (202727) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [15, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (19653) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [65, 58, 16, 22, 60, 24, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (93693) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [2, 25, 18, 56, 4, 23, 45], ⟨areaIndex (1, 3, 9), true, ((mkRat (129611) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [55, 29, 35, 11, 16, 26, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (66813) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [8, 37, 22, 16, 58, 65, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (130681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 53, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (157477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [66, 54, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (483369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [22, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (154313) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [69, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (104367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 70], ⟨areaIndex (0, 4, 9), true, ((mkRat (42903) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [65, 45, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (282533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 68, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (385789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 70, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (42903) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [74, 72, 64], ⟨areaIndex (1, 3, 8), true, ((mkRat (398939) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 71, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (279693) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 73, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (159813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 62, 10, 3, 76, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (305383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, true⟩, [39, 62, 10, 3, 42, 47], ⟨areaIndex (3, 4, 5), false, ((mkRat (348537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [39, 62, 10, 3, 78, 83, 69], ⟨areaIndex (3, 5, 8), true, ((mkRat (404961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 67, 81, 3, 75, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (155483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 65, 16, 79, 77, 84, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (63243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 8, true⟩, [80, 29, 70, 11, 13, 65], ⟨areaIndex (4, 6, 8), true, ((mkRat (70933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 0, 4, false⟩, [46, 35, 16, 68, 10, 45], ⟨areaIndex (0, 4, 9), false, ((mkRat (524773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 3, 8, false⟩, [46, 35, 16, 68, 78, 88], ⟨areaIndex (3, 8, 9), true, ((mkRat (141983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 68, 13, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (174991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 94, 93, 23, 66, 62, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (101121) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 89, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (341483) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [66, 86, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (24857) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 90, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (156243) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 93, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (204987) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [26, 91, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (163933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 4, 78, 96, 38], ⟨areaIndex (0, 2, 8), true, ((mkRat (2071) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [101, 3, 96, 81, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (42793) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 97, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (61713) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 98, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (32383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 9⟩), [23, 10, 28, 8, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (462041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 8, 9⟩), [94, 11, 29, 13, 92], ⟨areaIndex (4, 6, 8), true, ((mkRat (77001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 95, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (100231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 9⟩), [100, 16, 13, 35, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (88207) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 9), [105, 16, 28, 78, 23, 81, 45], ⟨areaIndex (3, 5, 9), true, ((mkRat (118227) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [21, 16, 29, 78, 23, 82, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (6007) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 107, 104, 3, 8, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (99307) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [99, 3, 13, 111, 78, 107, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (37547) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [81, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (219049) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [81, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (444541) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 5), [8, 34, 10, 110, 103, 29, 87], ⟨areaIndex (0, 6, 9), true, ((mkRat (165799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 102, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (89293) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [111, 103, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62609) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [107, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (286231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (187799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [114, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (91311) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 8, 92], ⟨areaIndex (0, 3, 9), true, ((mkRat (101571) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 115], ⟨areaIndex (0, 4, 9), true, ((mkRat (351799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 113, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (405049) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 115, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (351799) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [93, 109, 35], ⟨areaIndex (3, 5, 8), true, ((mkRat (471437) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 106, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (170001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 107, 10, 3, 117, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (77357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 112, 123, 3, 116, 101], ⟨areaIndex (0, 2, 5), true, ((mkRat (23229) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 108, 16, 122, 119, 98, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (34489) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 4, 8, true⟩, [92, 29, 115, 11, 13, 108], ⟨areaIndex (4, 6, 8), true, ((mkRat (77127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 3, 8, false⟩, [46, 35, 16, 113, 120, 125], ⟨areaIndex (3, 8, 9), true, ((mkRat (10013) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 113, 13, 126], ⟨areaIndex (4, 8, 9), true, ((mkRat (178509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 132, 131, 23, 111, 107, 112], ⟨areaIndex (1, 5, 9), true, ((mkRat (26531) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 128, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (46479) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [111, 127, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (100347) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 129, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (80989) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [26, 130, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (170127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 4, 120, 134, 38], ⟨areaIndex (0, 2, 8), true, ((mkRat (234303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [138, 118, 13, 134, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (92137) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [138, 3, 134, 123, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (195431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 135, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (309627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 139, 120, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (46967) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 136, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (16353) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 133, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (101551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 9⟩), [137, 16, 13, 35, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (178553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [23, 113, 28, 121, 92], ⟨areaIndex (3, 5, 9), true, ((mkRat (31853) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [146, 16, 121, 35, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (174323) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 144, 143, 3, 8, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (1991) 20000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [114, 3, 13, 148, 120, 144, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (158161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [123, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (13847) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [123, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (449619) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [124, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (166683) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [123, 29, 35, 11, 16, 26, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (3117) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 140, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (381431) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [148, 141, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (502177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [144, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (287551) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [136, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (199269) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (461633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 152], ⟨areaIndex (0, 4, 9), true, ((mkRat (352683) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 150, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (6368) 15625))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 152, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (352683) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 153, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (6837) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 144, 10, 3, 155, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (309729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 149, 160, 3, 154, 142], ⟨areaIndex (0, 2, 5), true, ((mkRat (12561) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 8, false⟩, [40, 149, 160, 3, 40], ⟨areaIndex (1, 5, 8), false, ((mkRat (190801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 145, 16, 159, 157, 136, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (35493) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 1, 5, true⟩, [46, 35, 16, 150, 3, 165], ⟨areaIndex (1, 5, 9), false, ((mkRat (58447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 150, 13, 162], ⟨areaIndex (4, 8, 9), true, ((mkRat (44707) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 168, 147, 23, 148, 144, 149], ⟨areaIndex (1, 5, 9), true, ((mkRat (26913) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 164, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (12093) 31250))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [148, 163, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (502279) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 166, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (81993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 4, 158, 170, 38], ⟨areaIndex (0, 2, 8), true, ((mkRat (121591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [173, 156, 13, 170, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (191853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [173, 3, 170, 160, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (102209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 171, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (309753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 174, 158, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (243781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 172, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (32819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 169, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (101953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [23, 150, 28, 121, 92], ⟨areaIndex (3, 5, 9), true, ((mkRat (255267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [180, 16, 121, 35, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (4361) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 179, 178, 3, 8, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (99629) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [151, 3, 13, 182, 158, 179, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (797) 5000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [160, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (221877) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [160, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (450279) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [161, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (83399) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [160, 29, 35, 11, 16, 26, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (15651) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 175, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (195209) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [182, 176, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (251191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [179, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (287953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [172, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (40657) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [185, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (462293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 186], ⟨areaIndex (0, 4, 9), true, ((mkRat (176399) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 184, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (407877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 186, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (176399) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 187, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (34251) 100000))⟩⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [167], ⟨areaIndex (1, 4, 9), true, ((mkRat (53803) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 179, 10, 3, 189, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (309777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 183, 194, 3, 188, 177], ⟨areaIndex (0, 2, 5), true, ((mkRat (41243) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 8, false⟩, [40, 183, 194, 3, 40], ⟨areaIndex (1, 5, 8), false, ((mkRat (381277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 168, 16, 193, 191, 172, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (143329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 1, 5, true⟩, [46, 35, 16, 184, 3, 200], ⟨areaIndex (1, 5, 9), false, ((mkRat (9343) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 184, 13, 196], ⟨areaIndex (4, 8, 9), true, ((mkRat (89471) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 203, 181, 23, 182, 179, 183], ⟨areaIndex (1, 5, 9), true, ((mkRat (107961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 199, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (78443) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [182, 198, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (251203) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 201, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (329329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 4, 192, 205, 38], ⟨areaIndex (0, 2, 8), true, ((mkRat (12293) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [208, 190, 13, 205, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (388813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [208, 3, 205, 194, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (41453) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 206, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (154891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 209, 192, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (123209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 207, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (131429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 190, 197, 8, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (197361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 204, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (20407) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [23, 184, 28, 121, 92], ⟨areaIndex (3, 5, 9), true, ((mkRat (10213) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [216, 16, 121, 35, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (34891) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 215, 213, 3, 8, 17, 41], ⟨areaIndex (1, 3, 5), true, ((mkRat (99651) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [185, 3, 13, 218, 192, 215, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (4987) 31250))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [194, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (221919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [194, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (90073) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [195, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (166813) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [194, 29, 35, 11, 16, 26, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (31319) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 210, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (78653) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [214, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (999051) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [218, 211, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (502433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [215, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (57607) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [207, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (102321) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [221, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (462379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (352813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 220, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (407919) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 222, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (352813) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 223, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (68519) 200000))⟩⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [202], ⟨areaIndex (1, 4, 9), true, ((mkRat (8617) 40000))⟩⟩,
    ⟨.relation (.contact 0), [225], ⟨areaIndex (0, 2, 4), false, ((mkRat (999051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 215, 10, 3, 226, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (77447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 219, 231, 3, 224, 212], ⟨areaIndex (0, 2, 5), true, ((mkRat (51957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 8, false⟩, [40, 219, 231, 3, 40], ⟨areaIndex (1, 5, 8), false, ((mkRat (76247) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 203, 16, 230, 228, 207, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (143791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 1, 5, true⟩, [46, 35, 16, 220, 3, 238], ⟨areaIndex (1, 5, 9), false, ((mkRat (58387) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 220, 13, 233], ⟨areaIndex (4, 8, 9), true, ((mkRat (178957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 241, 217, 23, 218, 215, 219], ⟨areaIndex (1, 5, 9), true, ((mkRat (108019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 237, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (98457) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [218, 236, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (502439) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 239, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (329791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [5, 4, 229, 243, 225], ⟨areaIndex (0, 2, 8), true, ((mkRat (123437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [246, 227, 13, 243, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (97609) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [246, 3, 243, 231, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (208137) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 244, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (30979) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 247, 229, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (247209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 245, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (131481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 227, 234, 8, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (98769) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 242, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (2041) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 5⟩), [23, 220, 28, 121, 92], ⟨areaIndex (3, 5, 9), true, ((mkRat (63833) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 5, 8⟩), [254, 16, 121, 35, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (174457) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 253, 251, 3, 8, 17, 235], ⟨areaIndex (1, 3, 5), true, ((mkRat (12469) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [221, 3, 13, 256, 229, 253, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (79839) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [231, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (55481) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [231, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (56297) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [232, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (83407) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 5 8 9), [231, 29, 35, 11, 16, 26, 52], ⟨areaIndex (4, 6, 8), true, ((mkRat (78303) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 248, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [252, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (998697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [256, 249, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (251271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [253, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (5761) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [245, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (12819) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [259, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (46239) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 260], ⟨areaIndex (0, 4, 9), true, ((mkRat (176407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 258, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (101981) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 260, 36], ⟨areaIndex (0, 6, 8), true, ((mkRat (176407) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [26, 261, 33], ⟨areaIndex (4, 5, 8), true, ((mkRat (171303) 500000))⟩⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [240], ⟨areaIndex (1, 4, 9), true, ((mkRat (53863) 250000))⟩⟩,
    ⟨.relation (.contact 0), [263], ⟨areaIndex (0, 2, 4), false, ((mkRat (998697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 253, 10, 3, 264, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (154907) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 257, 269, 3, 262, 250], ⟨areaIndex (0, 2, 5), true, ((mkRat (208317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 1, 8, false⟩, [40, 257, 269, 3, 40], ⟨areaIndex (1, 5, 8), false, ((mkRat (38123) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 241, 16, 268, 266, 245, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (28789) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 1, 5, true⟩, [46, 35, 16, 258, 3, 276], ⟨areaIndex (1, 5, 9), false, ((mkRat (29193) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 5), 9, 4, 8, true⟩, [46, 35, 16, 258, 13, 271], ⟨areaIndex (4, 8, 9), true, ((mkRat (178959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 279, 255, 23, 256, 253, 257], ⟨areaIndex (1, 5, 9), true, ((mkRat (54049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 275, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [256, 274, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (251283) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 277, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (65989) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [250, 265, 13, 281, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (195467) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [250, 3, 281, 269, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (208401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 282, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (309819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 284, 267, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (123723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 283, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (65749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 265, 272, 8, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (197561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 280, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (102071) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 290, 288, 3, 8, 17, 273], ⟨areaIndex (1, 3, 5), true, ((mkRat (99791) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [259, 3, 13, 291, 267, 290, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (159717) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [269, 23, 35, 8, 16, 105, 50], ⟨areaIndex (0, 5, 9), true, ((mkRat (8877) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [269, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (450377) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [270, 23, 36, 8, 16, 21, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (33363) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 285, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [289, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (998651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [291, 286, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (50261) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [290, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (288071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [283, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (102629) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [294, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (462391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [29, 11, 295], ⟨areaIndex (0, 4, 9), true, ((mkRat (70563) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 8, 9)), [16, 293, 35], ⟨areaIndex (0, 5, 8), true, ((mkRat (16317) 40000))⟩⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [278], ⟨areaIndex (1, 4, 9), true, ((mkRat (6733) 31250))⟩⟩,
    ⟨.relation (.contact 0), [297], ⟨areaIndex (0, 2, 4), false, ((mkRat (998651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 290, 10, 3, 298, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (309829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 292, 303, 3, 296, 287], ⟨areaIndex (0, 2, 5), true, ((mkRat (41693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 279, 16, 302, 300, 283, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (35999) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 279, 255, 23, 291, 290, 292], ⟨areaIndex (1, 5, 9), true, ((mkRat (27033) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 307, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (78893) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [291, 306, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (25131) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 308, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (82499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [287, 299, 13, 310, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (195567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [287, 3, 310, 303, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (104247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [8, 3, 10, 311, 39], ⟨areaIndex (0, 3, 5), true, ((mkRat (38729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 313, 301, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (247539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 312, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (8219) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 299, 304, 8, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (98783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 309, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (319) 3125))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 319, 317, 3, 8, 17, 305], ⟨areaIndex (1, 3, 5), true, ((mkRat (99797) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [294, 3, 13, 320, 301, 319, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (79863) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 5 8 9), [303, 23, 35, 8, 16, 105, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (225189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 314, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (197247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [318, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (998641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [320, 315, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (502629) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [319, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (3601) 12500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [312, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (205309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [322, 8, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (57799) 125000))⟩⟩,
    ⟨.relation (.contact 0), [324], ⟨areaIndex (0, 2, 4), false, ((mkRat (998641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, false⟩, [39, 319, 10, 3, 325, 8], ⟨areaIndex (0, 3, 5), true, ((mkRat (154917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 321, 303, 3, 323, 316], ⟨areaIndex (0, 2, 5), true, ((mkRat (104259) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 279, 16, 302, 327, 312, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (144013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [50, 279, 255, 23, 320, 319, 321], ⟨areaIndex (1, 5, 9), true, ((mkRat (5407) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 331, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (197259) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 332, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (330013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [316, 326, 13, 334, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (48901) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [316, 3, 334, 303, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (208529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [5, 13, 336, 328, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (123787) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 8, 335, 5, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (65753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [23, 326, 304, 8, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (197567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 4, 9⟩), [28, 3, 333, 10, 52], ⟨areaIndex (1, 4, 5), true, ((mkRat (51041) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 341, 339, 3, 8, 17, 329], ⟨areaIndex (1, 3, 5), true, ((mkRat (49899) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [322, 3, 13, 342, 328, 341, 42], ⟨areaIndex (1, 5, 8), true, ((mkRat (9983) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 337, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [340, 42, 39], ⟨areaIndex (0, 1, 3), false, ((mkRat (998639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [342, 330, 3], ⟨areaIndex (0, 1, 3), true, ((mkRat (62829) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 5)), [341, 10, 3], ⟨areaIndex (0, 1, 4), true, ((mkRat (144041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [335, 8, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (102663) 500000))⟩⟩,
    ⟨.relation (.contact 0), [345], ⟨areaIndex (0, 2, 4), false, ((mkRat (998639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 2, false⟩, [40, 343, 303, 3, 344, 338], ⟨areaIndex (0, 2, 5), true, ((mkRat (208537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 279, 16, 302, 348, 335, 24], ⟨areaIndex (3, 7, 9), true, ((mkRat (144019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 350, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394537) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [23, 351, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (330019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [338, 347, 13, 352, 40], ⟨areaIndex (0, 2, 4), true, ((mkRat (78247) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 8⟩), [338, 3, 352, 303, 40], ⟨areaIndex (0, 2, 5), true, ((mkRat (208541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 355, 3], ⟨areaIndex (0, 1, 2), true, ((mkRat (394541) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 354 (0, 2, 4) true, [((mkRat (-78247) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 349 (0, 2, 4) true, [((mkRat (998639) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 356 (0, 1, 2) false, [((mkRat (-394541) 1000000), []), (1, [0, 1])]⟩,
    ⟨.endpoint 346 (0, 1, 3) false, [((mkRat (-62829) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 345 (0, 1, 3) false, [((mkRat (998639) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 12 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 347 (0, 1, 4) false, [((mkRat (-144041) 500000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 24 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 353 (3, 4, 7) false, [((mkRat (-1330019) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 322 (3, 4, 8) false, [((mkRat (-725189) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 340 (1, 3, 4) true, [((mkRat (302433) 500000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩],
    [⟨0, 1, true, ((mkRat (78247) 200000))⟩,
    ⟨1, 1, false, ((mkRat (998639) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (394541) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (62829) 125000))⟩,
    ⟨4, 0, false, ((mkRat (998639) 1000000))⟩,
    ⟨5, 8, true, ((mkRat (91407) 125000))⟩,
    ⟨6, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨7, 0, true, ((mkRat (78671) 100000))⟩,
    ⟨8, 0, true, ((mkRat (461887) 500000))⟩,
    ⟨8, 3, true, ((mkRat (144237) 500000))⟩,
    ⟨9, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨9, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨10, 9, true, ((mkRat (278409) 500000))⟩,
    ⟨11, 2, false, ((mkRat (12069) 50000))⟩,
    ⟨11, 10, true, ((mkRat (785031) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (219049) 250000))⟩],
    [((mkRat (461887) 500000), (mkRat (998639) 1000000)), ((mkRat (394541) 1000000), (mkRat (998639) 1000000)), ((mkRat (93) 1000), (mkRat (12069) 50000)), ((mkRat (144237) 500000), (mkRat (311853) 1000000)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (278409) 500000), (mkRat (11027) 12500)), ((mkRat (785031) 1000000), (mkRat (441077) 500000)), ((mkRat (219049) 250000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]⟩⟩

def bittt_node_rmmpmmpppEnd : CoordinateLeaf := ⟨bittt_node_rmmpmmpppStage0, 12⟩

def bittt_node_rmmpmmpppStage0Input : Box := [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]

def bittt_node_rmmpmmpppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))

def bittt_node_rmmpmmpppStage0SignData1 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 0).take 8
def bittt_node_rmmpmmpppStage0Facts1 : List SFact := bittt_node_rmmpmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts0
theorem bittt_node_rmmpmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts0 bittt_node_rmmpmmpppStage0SignData1 = some bittt_node_rmmpmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0SignData2 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 8).take 8
def bittt_node_rmmpmmpppStage0Facts2 : List SFact := bittt_node_rmmpmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts1
theorem bittt_node_rmmpmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts1 bittt_node_rmmpmmpppStage0SignData2 = some bittt_node_rmmpmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0SignData3 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 16).take 8
def bittt_node_rmmpmmpppStage0Facts3 : List SFact := bittt_node_rmmpmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts2
theorem bittt_node_rmmpmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts2 bittt_node_rmmpmmpppStage0SignData3 = some bittt_node_rmmpmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0SignData4 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 24).take 8
def bittt_node_rmmpmmpppStage0Facts4 : List SFact := bittt_node_rmmpmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts3
theorem bittt_node_rmmpmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts3 bittt_node_rmmpmmpppStage0SignData4 = some bittt_node_rmmpmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0SignData5 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 32).take 8
def bittt_node_rmmpmmpppStage0Facts5 : List SFact := bittt_node_rmmpmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts4
theorem bittt_node_rmmpmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts4 bittt_node_rmmpmmpppStage0SignData5 = some bittt_node_rmmpmmpppStage0Facts5 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0SignData6 : List SignStep := (bittt_node_rmmpmmpppStage0.signs.drop 40).take 2
def bittt_node_rmmpmmpppStage0Facts6 : List SFact := bittt_node_rmmpmmpppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmmpmmpppStage0Facts5
theorem bittt_node_rmmpmmpppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts5 bittt_node_rmmpmmpppStage0SignData6 = some bittt_node_rmmpmmpppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts0 bittt_node_rmmpmmpppStage0.signs = some bittt_node_rmmpmmpppStage0Facts6 := by
  let chunks := bittt_node_rmmpmmpppStage0SignData1 ++ (bittt_node_rmmpmmpppStage0SignData2 ++ (bittt_node_rmmpmmpppStage0SignData3 ++ (bittt_node_rmmpmmpppStage0SignData4 ++ (bittt_node_rmmpmmpppStage0SignData5 ++ (bittt_node_rmmpmmpppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmmpmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts0 steps = some bittt_node_rmmpmmpppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmmpmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rmmpmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rmmpmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rmmpmmpppStage0Signs4_checked (replaySigns_compose bittt_node_rmmpmmpppStage0Signs5_checked (bittt_node_rmmpmmpppStage0Signs6_checked))))))

theorem bittt_node_rmmpmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rmmpmmpppStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Seeds_checked : bittt_node_rmmpmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpppStage0Seeds0_checked, bittt_node_rmmpmmpppStage0Seeds1_checked, bittt_node_rmmpmmpppStage0Seeds2_checked, bittt_node_rmmpmmpppStage0Seeds3_checked, bittt_node_rmmpmmpppStage0Seeds4_checked, bittt_node_rmmpmmpppStage0Seeds5_checked, bittt_node_rmmpmmpppStage0Seeds6_checked]

def bittt_node_rmmpmmpppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (279) 1000))⟩,
    ⟨13, true, ((mkRat (211891) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (168332697) 1000000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨38, true, ((mkRat (7039044363) 28343750000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (91249) 226750))⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨37, false, ((mkRat (826049101) 1000000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨58, false, ((mkRat (53869466781) 100000000000))⟩,
    ⟨134, false, ((mkRat (80420479109) 113375000000))⟩,
    ⟨234, false, ((mkRat (22557383) 28343750))⟩,
    ⟨345, false, ((mkRat (173202226849) 226750000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨49, false, ((mkRat (160011) 250000))⟩,
    ⟨59, false, ((mkRat (70539) 200000))⟩,
    ⟨25, true, ((mkRat (64477) 500000))⟩,
    ⟨35, true, ((mkRat (72903) 250000))⟩,
    ⟨58, true, ((mkRat (5012) 15625))⟩,
    ⟨39, true, ((mkRat (22279) 125000))⟩,
    ⟨234, true, ((mkRat (62881) 500000))⟩,
    ⟨37, true, ((mkRat (65267) 500000))⟩,
    ⟨345, true, ((mkRat (94707) 250000))⟩,
    ⟨49, true, ((mkRat (79357) 250000))⟩,
    ⟨348, true, ((mkRat (141037) 500000))⟩,
    ⟨145, true, ((mkRat (9809) 100000))⟩,
    ⟨158, true, ((mkRat (109103) 1000000))⟩,
    ⟨189, true, ((mkRat (138647) 1000000))⟩,
    ⟨489, true, ((mkRat (83989) 500000))⟩,
    ⟨135, true, ((mkRat (98757) 1000000))⟩,
    ⟨158, true, ((mkRat (120169) 1000000))⟩,
    ⟨59, true, ((mkRat (199789) 1000000))⟩,
    ⟨348, true, ((mkRat (202727) 500000))⟩,
    ⟨69, true, ((mkRat (19653) 125000))⟩,
    ⟨379, true, ((mkRat (93693) 1000000))⟩,
    ⟨139, true, ((mkRat (129611) 1000000))⟩,
    ⟨468, true, ((mkRat (66813) 500000))⟩,
    ⟨389, true, ((mkRat (130681) 1000000))⟩,
    ⟨12, true, ((mkRat (157477) 500000))⟩,
    ⟨13, true, ((mkRat (483369) 1000000))⟩,
    ⟨37, true, ((mkRat (154313) 1000000))⟩,
    ⟨38, true, ((mkRat (104367) 250000))⟩,
    ⟨49, true, ((mkRat (42903) 125000))⟩,
    ⟨49, false, ((mkRat (282533) 500000))⟩,
    ⟨58, true, ((mkRat (385789) 1000000))⟩,
    ⟨68, true, ((mkRat (42903) 125000))⟩,
    ⟨138, true, ((mkRat (398939) 1000000))⟩,
    ⟨347, true, ((mkRat (279693) 1000000))⟩,
    ⟨458, true, ((mkRat (159813) 500000))⟩,
    ⟨35, true, ((mkRat (305383) 1000000))⟩,
    ⟨345, false, ((mkRat (348537) 500000))⟩,
    ⟨358, true, ((mkRat (404961) 1000000))⟩,
    ⟨25, true, ((mkRat (155483) 1000000))⟩,
    ⟨379, true, ((mkRat (63243) 500000))⟩,
    ⟨468, true, ((mkRat (70933) 500000))⟩,
    ⟨49, false, ((mkRat (524773) 1000000))⟩,
    ⟨389, true, ((mkRat (141983) 1000000))⟩,
    ⟨489, true, ((mkRat (174991) 1000000))⟩,
    ⟨159, true, ((mkRat (101121) 1000000))⟩,
    ⟨12, true, ((mkRat (341483) 1000000))⟩,
    ⟨13, true, ((mkRat (24857) 50000))⟩,
    ⟨347, true, ((mkRat (156243) 500000))⟩,
    ⟨348, true, ((mkRat (204987) 500000))⟩,
    ⟨458, true, ((mkRat (163933) 500000))⟩,
    ⟨28, true, ((mkRat (2071) 10000))⟩,
    ⟨25, true, ((mkRat (42793) 250000))⟩,
    ⟨35, true, ((mkRat (61713) 200000))⟩,
    ⟨234, true, ((mkRat (32383) 250000))⟩,
    ⟨345, true, ((mkRat (462041) 1000000))⟩,
    ⟨468, true, ((mkRat (77001) 500000))⟩,
    ⟨145, true, ((mkRat (100231) 1000000))⟩,
    ⟨489, true, ((mkRat (88207) 500000))⟩,
    ⟨359, true, ((mkRat (118227) 500000))⟩,
    ⟨369, true, ((mkRat (6007) 62500))⟩,
    ⟨135, true, ((mkRat (99307) 1000000))⟩,
    ⟨158, true, ((mkRat (37547) 250000))⟩,
    ⟨59, true, ((mkRat (219049) 1000000))⟩,
    ⟨348, true, ((mkRat (444541) 1000000))⟩,
    ⟨69, true, ((mkRat (165799) 1000000))⟩,
    ⟨12, true, ((mkRat (89293) 250000))⟩,
    ⟨13, true, ((mkRat (62609) 125000))⟩,
    ⟨14, true, ((mkRat (286231) 1000000))⟩,
    ⟨37, true, ((mkRat (187799) 1000000))⟩,
    ⟨38, true, ((mkRat (91311) 200000))⟩,
    ⟨39, true, ((mkRat (101571) 250000))⟩,
    ⟨49, true, ((mkRat (351799) 1000000))⟩,
    ⟨58, true, ((mkRat (405049) 1000000))⟩,
    ⟨68, true, ((mkRat (351799) 1000000))⟩,
    ⟨358, true, ((mkRat (471437) 1000000))⟩,
    ⟨458, true, ((mkRat (170001) 500000))⟩,
    ⟨35, true, ((mkRat (77357) 250000))⟩,
    ⟨25, true, ((mkRat (23229) 125000))⟩,
    ⟨379, true, ((mkRat (34489) 250000))⟩,
    ⟨468, true, ((mkRat (77127) 500000))⟩,
    ⟨389, true, ((mkRat (10013) 62500))⟩,
    ⟨489, true, ((mkRat (178509) 1000000))⟩,
    ⟨159, true, ((mkRat (26531) 250000))⟩,
    ⟨12, true, ((mkRat (46479) 125000))⟩,
    ⟨13, true, ((mkRat (100347) 200000))⟩,
    ⟨347, true, ((mkRat (80989) 250000))⟩,
    ⟨458, true, ((mkRat (170127) 500000))⟩,
    ⟨28, true, ((mkRat (234303) 1000000))⟩,
    ⟨24, true, ((mkRat (92137) 250000))⟩,
    ⟨25, true, ((mkRat (195431) 1000000))⟩,
    ⟨35, true, ((mkRat (309627) 1000000))⟩,
    ⟨28, true, ((mkRat (46967) 200000))⟩,
    ⟨234, true, ((mkRat (16353) 125000))⟩,
    ⟨145, true, ((mkRat (101551) 1000000))⟩,
    ⟨489, true, ((mkRat (178553) 1000000))⟩,
    ⟨359, true, ((mkRat (31853) 125000))⟩,
    ⟨389, true, ((mkRat (174323) 1000000))⟩,
    ⟨135, true, ((mkRat (1991) 20000))⟩,
    ⟨158, true, ((mkRat (158161) 1000000))⟩,
    ⟨59, true, ((mkRat (13847) 62500))⟩,
    ⟨348, true, ((mkRat (449619) 1000000))⟩,
    ⟨69, true, ((mkRat (166683) 1000000))⟩,
    ⟨468, true, ((mkRat (3117) 20000))⟩,
    ⟨12, true, ((mkRat (381431) 1000000))⟩,
    ⟨13, true, ((mkRat (502177) 1000000))⟩,
    ⟨14, true, ((mkRat (287551) 1000000))⟩,
    ⟨37, true, ((mkRat (199269) 1000000))⟩,
    ⟨38, true, ((mkRat (461633) 1000000))⟩,
    ⟨49, true, ((mkRat (352683) 1000000))⟩,
    ⟨58, true, ((mkRat (6368) 15625))⟩,
    ⟨68, true, ((mkRat (352683) 1000000))⟩,
    ⟨458, true, ((mkRat (6837) 20000))⟩,
    ⟨35, true, ((mkRat (309729) 1000000))⟩,
    ⟨25, true, ((mkRat (12561) 62500))⟩,
    ⟨158, false, ((mkRat (190801) 500000))⟩,
    ⟨379, true, ((mkRat (35493) 250000))⟩,
    ⟨159, false, ((mkRat (58447) 250000))⟩,
    ⟨489, true, ((mkRat (44707) 250000))⟩,
    ⟨159, true, ((mkRat (26913) 250000))⟩,
    ⟨12, true, ((mkRat (12093) 31250))⟩,
    ⟨13, true, ((mkRat (502279) 1000000))⟩,
    ⟨347, true, ((mkRat (81993) 250000))⟩,
    ⟨28, true, ((mkRat (121591) 500000))⟩,
    ⟨24, true, ((mkRat (191853) 500000))⟩,
    ⟨25, true, ((mkRat (102209) 500000))⟩,
    ⟨35, true, ((mkRat (309753) 1000000))⟩,
    ⟨28, true, ((mkRat (243781) 1000000))⟩,
    ⟨234, true, ((mkRat (32819) 250000))⟩,
    ⟨145, true, ((mkRat (101953) 1000000))⟩,
    ⟨359, true, ((mkRat (255267) 1000000))⟩,
    ⟨389, true, ((mkRat (4361) 25000))⟩,
    ⟨135, true, ((mkRat (99629) 1000000))⟩,
    ⟨158, true, ((mkRat (797) 5000))⟩,
    ⟨59, true, ((mkRat (221877) 1000000))⟩,
    ⟨348, true, ((mkRat (450279) 1000000))⟩,
    ⟨69, true, ((mkRat (83399) 500000))⟩,
    ⟨468, true, ((mkRat (15651) 100000))⟩,
    ⟨12, true, ((mkRat (195209) 500000))⟩,
    ⟨13, true, ((mkRat (251191) 500000))⟩,
    ⟨14, true, ((mkRat (287953) 1000000))⟩,
    ⟨37, true, ((mkRat (40657) 200000))⟩,
    ⟨38, true, ((mkRat (462293) 1000000))⟩,
    ⟨49, true, ((mkRat (176399) 500000))⟩,
    ⟨58, true, ((mkRat (407877) 1000000))⟩,
    ⟨68, true, ((mkRat (176399) 500000))⟩,
    ⟨458, true, ((mkRat (34251) 100000))⟩,
    ⟨149, true, ((mkRat (53803) 250000))⟩,
    ⟨35, true, ((mkRat (309777) 1000000))⟩,
    ⟨25, true, ((mkRat (41243) 200000))⟩,
    ⟨158, false, ((mkRat (381277) 1000000))⟩,
    ⟨379, true, ((mkRat (143329) 1000000))⟩,
    ⟨159, false, ((mkRat (9343) 40000))⟩,
    ⟨489, true, ((mkRat (89471) 500000))⟩,
    ⟨159, true, ((mkRat (107961) 1000000))⟩,
    ⟨12, true, ((mkRat (78443) 200000))⟩,
    ⟨13, true, ((mkRat (251203) 500000))⟩,
    ⟨347, true, ((mkRat (329329) 1000000))⟩,
    ⟨28, true, ((mkRat (12293) 50000))⟩,
    ⟨24, true, ((mkRat (388813) 1000000))⟩,
    ⟨25, true, ((mkRat (41453) 200000))⟩,
    ⟨35, true, ((mkRat (154891) 500000))⟩,
    ⟨28, true, ((mkRat (123209) 500000))⟩,
    ⟨234, true, ((mkRat (131429) 1000000))⟩,
    ⟨134, true, ((mkRat (197361) 500000))⟩,
    ⟨145, true, ((mkRat (20407) 200000))⟩,
    ⟨359, true, ((mkRat (10213) 40000))⟩,
    ⟨389, true, ((mkRat (34891) 200000))⟩,
    ⟨135, true, ((mkRat (99651) 1000000))⟩,
    ⟨158, true, ((mkRat (4987) 31250))⟩,
    ⟨59, true, ((mkRat (221919) 1000000))⟩,
    ⟨348, true, ((mkRat (90073) 200000))⟩,
    ⟨69, true, ((mkRat (166813) 1000000))⟩,
    ⟨468, true, ((mkRat (31319) 200000))⟩,
    ⟨12, true, ((mkRat (78653) 200000))⟩,
    ⟨13, false, ((mkRat (999051) 1000000))⟩,
    ⟨13, true, ((mkRat (502433) 1000000))⟩,
    ⟨14, true, ((mkRat (57607) 200000))⟩,
    ⟨37, true, ((mkRat (102321) 500000))⟩,
    ⟨38, true, ((mkRat (462379) 1000000))⟩,
    ⟨49, true, ((mkRat (352813) 1000000))⟩,
    ⟨58, true, ((mkRat (407919) 1000000))⟩,
    ⟨68, true, ((mkRat (352813) 1000000))⟩,
    ⟨458, true, ((mkRat (68519) 200000))⟩,
    ⟨149, true, ((mkRat (8617) 40000))⟩,
    ⟨24, false, ((mkRat (999051) 1000000))⟩,
    ⟨35, true, ((mkRat (77447) 250000))⟩,
    ⟨25, true, ((mkRat (51957) 250000))⟩,
    ⟨158, false, ((mkRat (76247) 200000))⟩,
    ⟨379, true, ((mkRat (143791) 1000000))⟩,
    ⟨159, false, ((mkRat (58387) 250000))⟩,
    ⟨489, true, ((mkRat (178957) 1000000))⟩,
    ⟨159, true, ((mkRat (108019) 1000000))⟩,
    ⟨12, true, ((mkRat (98457) 250000))⟩,
    ⟨13, true, ((mkRat (502439) 1000000))⟩,
    ⟨347, true, ((mkRat (329791) 1000000))⟩,
    ⟨28, true, ((mkRat (123437) 500000))⟩,
    ⟨24, true, ((mkRat (97609) 250000))⟩,
    ⟨25, true, ((mkRat (208137) 1000000))⟩,
    ⟨35, true, ((mkRat (30979) 100000))⟩,
    ⟨28, true, ((mkRat (247209) 1000000))⟩,
    ⟨234, true, ((mkRat (131481) 1000000))⟩,
    ⟨134, true, ((mkRat (98769) 250000))⟩,
    ⟨145, true, ((mkRat (2041) 20000))⟩,
    ⟨359, true, ((mkRat (63833) 250000))⟩,
    ⟨389, true, ((mkRat (174457) 1000000))⟩,
    ⟨135, true, ((mkRat (12469) 125000))⟩,
    ⟨158, true, ((mkRat (79839) 500000))⟩,
    ⟨59, true, ((mkRat (55481) 250000))⟩,
    ⟨348, true, ((mkRat (56297) 125000))⟩,
    ⟨69, true, ((mkRat (83407) 500000))⟩,
    ⟨468, true, ((mkRat (78303) 500000))⟩,
    ⟨12, true, ((mkRat (394137) 1000000))⟩,
    ⟨13, false, ((mkRat (998697) 1000000))⟩,
    ⟨13, true, ((mkRat (251271) 500000))⟩,
    ⟨14, true, ((mkRat (5761) 20000))⟩,
    ⟨37, true, ((mkRat (12819) 62500))⟩,
    ⟨38, true, ((mkRat (46239) 100000))⟩,
    ⟨49, true, ((mkRat (176407) 500000))⟩,
    ⟨58, true, ((mkRat (101981) 250000))⟩,
    ⟨68, true, ((mkRat (176407) 500000))⟩,
    ⟨458, true, ((mkRat (171303) 500000))⟩,
    ⟨149, true, ((mkRat (53863) 250000))⟩,
    ⟨24, false, ((mkRat (998697) 1000000))⟩,
    ⟨35, true, ((mkRat (154907) 500000))⟩,
    ⟨25, true, ((mkRat (208317) 1000000))⟩,
    ⟨158, false, ((mkRat (38123) 100000))⟩,
    ⟨379, true, ((mkRat (28789) 200000))⟩,
    ⟨159, false, ((mkRat (29193) 125000))⟩,
    ⟨489, true, ((mkRat (178959) 1000000))⟩,
    ⟨159, true, ((mkRat (54049) 500000))⟩,
    ⟨12, true, ((mkRat (394317) 1000000))⟩,
    ⟨13, true, ((mkRat (251283) 500000))⟩,
    ⟨347, true, ((mkRat (65989) 200000))⟩,
    ⟨24, true, ((mkRat (195467) 500000))⟩,
    ⟨25, true, ((mkRat (208401) 1000000))⟩,
    ⟨35, true, ((mkRat (309819) 1000000))⟩,
    ⟨28, true, ((mkRat (123723) 500000))⟩,
    ⟨234, true, ((mkRat (65749) 500000))⟩,
    ⟨134, true, ((mkRat (197561) 500000))⟩,
    ⟨145, true, ((mkRat (102071) 1000000))⟩,
    ⟨135, true, ((mkRat (99791) 1000000))⟩,
    ⟨158, true, ((mkRat (159717) 1000000))⟩,
    ⟨59, true, ((mkRat (8877) 40000))⟩,
    ⟨348, true, ((mkRat (450377) 1000000))⟩,
    ⟨69, true, ((mkRat (33363) 200000))⟩,
    ⟨12, true, ((mkRat (394401) 1000000))⟩,
    ⟨13, false, ((mkRat (998651) 1000000))⟩,
    ⟨13, true, ((mkRat (50261) 100000))⟩,
    ⟨14, true, ((mkRat (288071) 1000000))⟩,
    ⟨37, true, ((mkRat (102629) 500000))⟩,
    ⟨38, true, ((mkRat (462391) 1000000))⟩,
    ⟨49, true, ((mkRat (70563) 200000))⟩,
    ⟨58, true, ((mkRat (16317) 40000))⟩,
    ⟨149, true, ((mkRat (6733) 31250))⟩,
    ⟨24, false, ((mkRat (998651) 1000000))⟩,
    ⟨35, true, ((mkRat (309829) 1000000))⟩,
    ⟨25, true, ((mkRat (41693) 200000))⟩,
    ⟨379, true, ((mkRat (35999) 250000))⟩,
    ⟨159, true, ((mkRat (27033) 250000))⟩,
    ⟨12, true, ((mkRat (78893) 200000))⟩,
    ⟨13, true, ((mkRat (25131) 50000))⟩,
    ⟨347, true, ((mkRat (82499) 250000))⟩,
    ⟨24, true, ((mkRat (195567) 500000))⟩,
    ⟨25, true, ((mkRat (104247) 500000))⟩,
    ⟨35, true, ((mkRat (38729) 125000))⟩,
    ⟨28, true, ((mkRat (247539) 1000000))⟩,
    ⟨234, true, ((mkRat (8219) 62500))⟩,
    ⟨134, true, ((mkRat (98783) 250000))⟩,
    ⟨145, true, ((mkRat (319) 3125))⟩,
    ⟨135, true, ((mkRat (99797) 1000000))⟩,
    ⟨158, true, ((mkRat (79863) 500000))⟩,
    ⟨348, true, ((mkRat (225189) 500000))⟩,
    ⟨12, true, ((mkRat (197247) 500000))⟩,
    ⟨13, false, ((mkRat (998641) 1000000))⟩,
    ⟨13, true, ((mkRat (502629) 1000000))⟩,
    ⟨14, true, ((mkRat (3601) 12500))⟩,
    ⟨37, true, ((mkRat (205309) 1000000))⟩,
    ⟨38, true, ((mkRat (57799) 125000))⟩,
    ⟨24, false, ((mkRat (998641) 1000000))⟩,
    ⟨35, true, ((mkRat (154917) 500000))⟩,
    ⟨25, true, ((mkRat (104259) 500000))⟩,
    ⟨379, true, ((mkRat (144013) 1000000))⟩,
    ⟨159, true, ((mkRat (5407) 50000))⟩,
    ⟨12, true, ((mkRat (197259) 500000))⟩,
    ⟨347, true, ((mkRat (330013) 1000000))⟩,
    ⟨24, true, ((mkRat (48901) 125000))⟩,
    ⟨25, true, ((mkRat (208529) 1000000))⟩,
    ⟨28, true, ((mkRat (123787) 500000))⟩,
    ⟨234, true, ((mkRat (65753) 500000))⟩,
    ⟨134, true, ((mkRat (197567) 500000))⟩,
    ⟨145, true, ((mkRat (51041) 500000))⟩,
    ⟨135, true, ((mkRat (49899) 500000))⟩,
    ⟨158, true, ((mkRat (9983) 62500))⟩,
    ⟨12, true, ((mkRat (394529) 1000000))⟩,
    ⟨13, false, ((mkRat (998639) 1000000))⟩,
    ⟨13, true, ((mkRat (62829) 125000))⟩,
    ⟨14, true, ((mkRat (144041) 500000))⟩,
    ⟨37, true, ((mkRat (102663) 500000))⟩,
    ⟨24, false, ((mkRat (998639) 1000000))⟩,
    ⟨25, true, ((mkRat (208537) 1000000))⟩,
    ⟨379, true, ((mkRat (144019) 1000000))⟩,
    ⟨12, true, ((mkRat (394537) 1000000))⟩,
    ⟨347, true, ((mkRat (330019) 1000000))⟩,
    ⟨24, true, ((mkRat (78247) 200000))⟩,
    ⟨25, true, ((mkRat (208541) 1000000))⟩,
    ⟨12, true, ((mkRat (394541) 1000000))⟩]
theorem bittt_node_rmmpmmpppStage0Records_eq : bittt_node_rmmpmmpppStage0Records = bittt_node_rmmpmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmpmmpppStage0Area0_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area1_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area2_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area3_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area4_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area5_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area6_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area7_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area8_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area9_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area10_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area11_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area12_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area13_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area14_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area15_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area16_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area17_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area18_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area19_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area20_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area21_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area22_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area23_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area24_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area25_checked :
    bittt_node_rmmpmmpppStage0.area.checkSlice .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records (300,6) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Area_checked :
    bittt_node_rmmpmmpppStage0.area.check .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmpmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 6)] bittt_node_rmmpmmpppStage0Records_eq (by decide +kernel) bittt_node_rmmpmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpppStage0Area0_checked, bittt_node_rmmpmmpppStage0Area1_checked, bittt_node_rmmpmmpppStage0Area2_checked, bittt_node_rmmpmmpppStage0Area3_checked, bittt_node_rmmpmmpppStage0Area4_checked, bittt_node_rmmpmmpppStage0Area5_checked, bittt_node_rmmpmmpppStage0Area6_checked, bittt_node_rmmpmmpppStage0Area7_checked, bittt_node_rmmpmmpppStage0Area8_checked, bittt_node_rmmpmmpppStage0Area9_checked, bittt_node_rmmpmmpppStage0Area10_checked, bittt_node_rmmpmmpppStage0Area11_checked, bittt_node_rmmpmmpppStage0Area12_checked, bittt_node_rmmpmmpppStage0Area13_checked, bittt_node_rmmpmmpppStage0Area14_checked, bittt_node_rmmpmmpppStage0Area15_checked, bittt_node_rmmpmmpppStage0Area16_checked, bittt_node_rmmpmmpppStage0Area17_checked, bittt_node_rmmpmmpppStage0Area18_checked, bittt_node_rmmpmmpppStage0Area19_checked, bittt_node_rmmpmmpppStage0Area20_checked, bittt_node_rmmpmmpppStage0Area21_checked, bittt_node_rmmpmmpppStage0Area22_checked, bittt_node_rmmpmmpppStage0Area23_checked, bittt_node_rmmpmmpppStage0Area24_checked, bittt_node_rmmpmmpppStage0Area25_checked]

theorem bittt_node_rmmpmmpppStage0Factors0_checked :
    (listSlice bittt_node_rmmpmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Factors1_checked :
    (listSlice bittt_node_rmmpmmpppStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Factors_checked : bittt_node_rmmpmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmpmmpppStage0Factors0_checked, bittt_node_rmmpmmpppStage0Factors1_checked]

def bittt_node_rmmpmmpppStage0CutData1 : List Cut := (bittt_node_rmmpmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmpmmpppStage0CutBox1 : Box := [((mkRat (62829) 125000), (mkRat (998639) 1000000)), ((mkRat (394541) 1000000), (mkRat (998639) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0CutData1 = some bittt_node_rmmpmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0CutData2 : List Cut := (bittt_node_rmmpmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmpmmpppStage0CutBox2 : Box := [((mkRat (461887) 500000), (mkRat (998639) 1000000)), ((mkRat (394541) 1000000), (mkRat (998639) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0CutBox1 bittt_node_rmmpmmpppStage0CutData2 = some bittt_node_rmmpmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0CutData3 : List Cut := (bittt_node_rmmpmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmpmmpppStage0CutBox3 : Box := [((mkRat (461887) 500000), (mkRat (998639) 1000000)), ((mkRat (394541) 1000000), (mkRat (998639) 1000000)), ((mkRat (93) 1000), (mkRat (12069) 50000)), ((mkRat (144237) 500000), (mkRat (311853) 1000000)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (278409) 500000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0CutBox2 bittt_node_rmmpmmpppStage0CutData3 = some bittt_node_rmmpmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmpmmpppStage0CutData4 : List Cut := (bittt_node_rmmpmmpppStage0.coordinate.updates.drop 15).take 2
def bittt_node_rmmpmmpppStage0CutBox4 : Box := [((mkRat (461887) 500000), (mkRat (998639) 1000000)), ((mkRat (394541) 1000000), (mkRat (998639) 1000000)), ((mkRat (93) 1000), (mkRat (12069) 50000)), ((mkRat (144237) 500000), (mkRat (311853) 1000000)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (795817) 1000000), 1), ((mkRat (278409) 500000), (mkRat (11027) 12500)), ((mkRat (785031) 1000000), (mkRat (441077) 500000)), ((mkRat (219049) 250000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))]
theorem bittt_node_rmmpmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0CutBox3 bittt_node_rmmpmmpppStage0CutData4 = some bittt_node_rmmpmmpppStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rmmpmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0.coordinate.updates = some bittt_node_rmmpmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rmmpmmpppStage0CutData1 ++ (bittt_node_rmmpmmpppStage0CutData2 ++ (bittt_node_rmmpmmpppStage0CutData3 ++ (bittt_node_rmmpmmpppStage0CutData4)))
  have hUpdates : chunks = bittt_node_rmmpmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmpmmpppStage0CutBox4 = bittt_node_rmmpmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0Input updates = some bittt_node_rmmpmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmpmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmpmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmpmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmpmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmpmmpppStage0Cut3_checked (bittt_node_rmmpmmpppStage0Cut4_checked)))))

theorem bittt_node_rmmpmmpppStage0Coordinate_checked :
    bittt_node_rmmpmmpppStage0.coordinate.check .bittt bittt_node_rmmpmmpppStage0Input bittt_node_rmmpmmpppStage0Facts6 bittt_node_rmmpmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmpmmpppStage0Factors_checked bittt_node_rmmpmmpppStage0Cuts_checked

theorem bittt_node_rmmpmmpppStage0_checked : bittt_node_rmmpmmpppStage0.check .bittt bittt_node_rmmpmmpppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmpmmpppStage0Signs_checked bittt_node_rmmpmmpppStage0Area_checked (bittt_node_rmmpmmpppStage0Records_eq ▸ bittt_node_rmmpmmpppStage0Coordinate_checked)

theorem bittt_node_rmmpmmpppEnd_checked : bittt_node_rmmpmmpppEnd.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmmpmmpppStage0_checked
  decide +kernel

def bittt_node_rmmpmmppp : Branch :=
  .coordinateEnd bittt_node_rmmpmmpppEnd

theorem bittt_node_rmmpmmppp_checked : bittt_node_rmmpmmppp.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true := by
  change bittt_node_rmmpmmpppEnd.check .bittt [((mkRat (211891) 500000), 1), ((mkRat (279) 1000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (109179) 200000)), ((mkRat (191401) 1000000), (mkRat (134853) 200000)), ((mkRat (279) 1000), (mkRat (658357) 1000000)), ((mkRat (70991) 200000), (mkRat (907) 1000)), ((mkRat (603343) 1000000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (73047) 125000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (467689) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (848809) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))) = true
  rw [bittt_node_rmmpmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
