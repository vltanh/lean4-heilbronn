module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(0, 1, 4), [], 6, ((0, 4, 6), false)⟩ false ((mkRat (10940837993) 50000000000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.floor (0, 2, 8) true, ((mkRat (67633813941) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (23270584663) 100000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (208274374561) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (456059201129) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [35, 26, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (141499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 12, 7, 8, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (193857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [10, 12, 8, 13, 39], ⟨areaIndex (0, 6, 8), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 21, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 42, 23, 5, 33], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [43, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (368079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [43, 11, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [14, 41, 16, 4, 15, 6, 30], ⟨areaIndex (2, 3, 6), true, ((mkRat (16891) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [38, 32, 10], ⟨areaIndex (0, 3, 8), false, ((mkRat (471001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [45, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (20417) 40000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [46, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (40141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 40, 1, 11, 19, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (114409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, false⟩, [35, 26, 13, 11, 29, 30], ⟨areaIndex (0, 1, 9), false, ((mkRat (4969) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 1, 4, false⟩, [35, 26, 13, 11, 29, 36], ⟨areaIndex (1, 4, 9), false, ((mkRat (185159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 50, 12, 8, 5, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (23949) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [39, 50, 12, 8, 29, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (278847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [50, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (300409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 55, 3, 48, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (58401) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 43, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [44, 57, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (152007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [58, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (380161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 55, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (34379) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [49, 12, 16, 56, 15, 48, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (39871) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 15, 3, 16, 31, 54, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (99749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [60, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (129657) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [61, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (86371) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 53, 62, 55, 19, 60], ⟨areaIndex (4, 6, 9), true, ((mkRat (117571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 65, 12, 8, 5, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (120419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [39, 65, 12, 8, 29, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (139) 500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [65, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (303571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 68, 3, 63, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (118601) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 58, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (76033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [59, 70, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (19359) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [71, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (191103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [71, 68, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (27781) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [64, 12, 16, 69, 15, 63, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (164897) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 15, 3, 16, 31, 67, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (25003) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [73, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (520017) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [74, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (350897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 66, 75, 68, 19, 73], ⟨areaIndex (4, 6, 9), true, ((mkRat (7377) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 78, 12, 8, 5, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (120533) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [39, 78, 12, 8, 29, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (277877) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [78, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (9501) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 81, 3, 76, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (59451) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 71, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (152463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [72, 83, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (38841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [84, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (382557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [84, 81, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (34783) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [77, 12, 16, 82, 15, 76, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (83003) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 15, 3, 16, 31, 80, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (2001) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (130061) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [87, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (176003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 79, 88, 81, 19, 86], ⟨areaIndex (4, 6, 9), true, ((mkRat (59051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 91, 12, 8, 5, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (241103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [39, 91, 12, 8, 29, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (138929) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [91, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (152051) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 94, 3, 89, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (118951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 84, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (152531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [85, 96, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (19431) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [97, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (382617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [97, 94, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (139169) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [90, 12, 16, 95, 15, 89, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 15, 3, 16, 31, 93, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (12507) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [98, 5, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (577729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [99, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (520281) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [100, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (352221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 92, 101, 94, 19, 99], ⟨areaIndex (4, 6, 9), true, ((mkRat (3691) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 105, 12, 8, 5, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (241109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 1, 4, false⟩, [39, 105, 12, 8, 29, 52], ⟨areaIndex (1, 4, 6), false, ((mkRat (55571) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [105, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (19007) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 108, 3, 103, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (118959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 97, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (76271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [98, 110, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (77731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [111, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (382627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [111, 108, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (5567) 40000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [104, 12, 16, 109, 15, 103, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (166261) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 15, 3, 16, 31, 107, 37], ⟨areaIndex (0, 1, 6), true, ((mkRat (100057) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [112, 115, 10, 16, 102, 17, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (158139) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 27, 111, 13, 110, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (7501) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [112, 5, 35], ⟨areaIndex (0, 3, 8), true, ((mkRat (577739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [113, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (520287) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [114, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (352261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [28, 16, 106, 115, 108, 19, 113], ⟨areaIndex (4, 6, 9), true, ((mkRat (59057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 26, 13, 108, 110, 111, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (13511) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 121, 12, 8, 5, 119], ⟨areaIndex (0, 3, 6), true, ((mkRat (24111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [39, 121, 12, 8, 39], ⟨areaIndex (0, 4, 6), false, ((mkRat (177441) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 6, false⟩, [38, 26, 117, 113, 16, 17, 116], ⟨areaIndex (1, 6, 9), true, ((mkRat (107033) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [121, 8, 12], ⟨areaIndex (0, 4, 9), true, ((mkRat (152057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [2, 8, 3, 123, 32], ⟨areaIndex (0, 2, 6), true, ((mkRat (52877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 126, 3, 119, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (237921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 111, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (4767) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [112, 129, 23, 5, 47], ⟨areaIndex (3, 4, 7), true, ((mkRat (31093) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [113, 0, 19, 5, 39], ⟨areaIndex (1, 3, 4), true, ((mkRat (178489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [130, 10, 24, 5, 34], ⟨areaIndex (3, 4, 8), true, ((mkRat (382629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [130, 126, 25, 5, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (139177) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [131, 41, 17, 118, 16, 10, 30], ⟨areaIndex (3, 4, 6), true, ((mkRat (179089) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [120, 12, 16, 128, 15, 119, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (41567) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [132, 115, 10, 16, 118, 17, 32], ⟨areaIndex (1, 6, 8), true, ((mkRat (7907) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [5, 27, 10, 122, 118, 25, 38], ⟨areaIndex (0, 7, 9), true, ((mkRat (33563) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 27, 130, 13, 129, 26, 34], ⟨areaIndex (3, 8, 9), true, ((mkRat (120017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [136, 115, 41], ⟨areaIndex (0, 1, 8), true, ((mkRat (38751) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [133, 5, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (520289) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [135, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (88067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [51, 125, 12, 115, 10, 18, 26], ⟨areaIndex (4, 6, 8), true, ((mkRat (39313) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 3, false⟩, [39, 121, 12, 8, 5, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (241111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, false⟩, [39, 121, 12, 8, 9, 137], ⟨areaIndex (0, 6, 7), true, ((mkRat (159997) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [16, 143, 115], ⟨areaIndex (0, 1, 3), true, ((mkRat (54271) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 9⟩), [2, 126, 3, 140, 32], ⟨areaIndex (0, 2, 9), true, ((mkRat (118961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [20, 5, 130, 2, 37], ⟨areaIndex (0, 3, 7), true, ((mkRat (30509) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 3 6), [141, 12, 16, 146, 15, 140, 51], ⟨areaIndex (2, 3, 6), true, ((mkRat (16627) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [148, 15, 16], ⟨areaIndex (1, 2, 3), true, ((mkRat (35227) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [35, 26, 13, 126, 147, 130, 23], ⟨areaIndex (3, 7, 9), true, ((mkRat (108089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 3, 7, false⟩, [39, 121, 12, 8, 147, 130, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (2503) 20000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 145 (0, 1, 3) false, [((mkRat (-54271) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 139 (0, 1, 8) false, [((mkRat (-38751) 100000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 20 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 149 (1, 2, 3) true, [((mkRat (-35227) 100000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 132 (3, 4, 8) false, [((mkRat (-1382629) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 24 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 18 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 134 (3, 4, 6) true, [((mkRat (820911) 1000000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 127 (0, 2, 6) true, [((mkRat (-52877) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 151 (3, 6, 7) false, [((mkRat (-2503) 20000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 142 (4, 6, 8) true, [((mkRat (-39313) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 115 (0, 1, 6) false, [((mkRat (-100057) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 150 (3, 7, 9) true, [((mkRat (-108089) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 133 (3, 4, 9) false, [((mkRat (-1139177) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 25 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 138 (3, 8, 9) true, [((mkRat (-120017) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 144 (0, 6, 7) false, [((mkRat (-159997) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 41 (0, 6, 8) false, [((mkRat (-129313) 1000000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 13 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 16 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 8 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 124 (0, 4, 6) false, [((mkRat (177441) 500000), []), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 15 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    ⟨.endpoint 12 (0, 6, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 13]), (1, [7, 12])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (54271) 125000))⟩,
    ⟨2, 3, false, ((mkRat (181563) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (759311) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (47413) 100000))⟩,
    ⟨4, 0, true, ((mkRat (256109) 500000))⟩,
    ⟨4, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (167543) 200000))⟩,
    ⟨7, 2, false, ((mkRat (226723) 1000000))⟩,
    ⟨7, 8, true, ((mkRat (948719) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (490623) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨8, 11, true, ((mkRat (354393) 500000))⟩,
    ⟨9, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨9, 11, true, ((mkRat (896491) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (884829) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (867143) 1000000))⟩,
    ⟨12, 7, true, ((mkRat (126241) 1000000))⟩,
    ⟨13, 6, false, ((mkRat (377009) 500000))⟩,
    ⟨14, 7, false, ((mkRat (727351) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (2827) 25000))⟩,
    ⟨16, 12, false, ((mkRat (787551) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (95453) 250000))⟩,
    ⟨18, 13, true, ((mkRat (18753) 40000))⟩,
    ⟨19, 12, true, ((mkRat (494747) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (696033) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (745279) 1000000))⟩,
    ⟨21, 7, true, ((mkRat (53869) 250000))⟩,
    ⟨22, 6, false, ((mkRat (259407) 500000))⟩,
    ⟨22, 7, true, ((mkRat (11291) 40000))⟩,
    ⟨23, 12, false, ((mkRat (345137) 500000))⟩,
    ⟨24, 7, false, ((mkRat (717411) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (120183) 1000000))⟩,
    ⟨26, 6, false, ((mkRat (242569) 500000))⟩,
    ⟨0, 1, true, ((mkRat (25637) 62500))⟩,
    ⟨0, 2, true, ((mkRat (13877) 125000))⟩,
    ⟨2, 3, false, ((mkRat (137477) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (195083) 250000))⟩,
    ⟨4, 0, true, ((mkRat (169119) 250000))⟩,
    ⟨4, 3, true, ((mkRat (21021) 200000))⟩,
    ⟨5, 1, false, ((mkRat (826079) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (80923) 100000))⟩,
    ⟨7, 2, false, ((mkRat (94821) 500000))⟩,
    ⟨7, 8, true, ((mkRat (978011) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (267191) 500000))⟩,
    ⟨7, 10, false, ((mkRat (814739) 1000000))⟩,
    ⟨9, 9, false, ((mkRat (15171) 25000))⟩,
    ⟨9, 11, true, ((mkRat (188219) 200000))⟩,
    ⟨10, 0, false, ((mkRat (109709) 125000))⟩,
    ⟨17, 13, false, ((mkRat (868947) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (550527) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (198601) 250000))⟩,
    ⟨22, 6, false, ((mkRat (483681) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (148769) 500000))⟩,
    ⟨23, 12, false, ((mkRat (653457) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (701983) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (7767) 62500))⟩,
    ⟨26, 6, false, ((mkRat (451389) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (490397) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (28731) 250000))⟩,
    ⟨2, 3, false, ((mkRat (128297) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (792913) 1000000))⟩,
    ⟨4, 0, true, ((mkRat (9061) 12500))⟩,
    ⟨4, 3, true, ((mkRat (52981) 500000))⟩,
    ⟨6, 1, false, ((mkRat (763633) 1000000))⟩,
    ⟨7, 2, false, ((mkRat (78877) 500000))⟩,
    ⟨7, 8, true, ((mkRat (61829) 62500))⟩,
    ⟨7, 9, true, ((mkRat (56401) 100000))⟩,
    ⟨7, 10, false, ((mkRat (12671) 15625))⟩,
    ⟨9, 9, false, ((mkRat (302123) 500000))⟩,
    ⟨9, 11, true, ((mkRat (967887) 1000000))⟩,
    ⟨10, 0, false, ((mkRat (872909) 1000000))⟩,
    ⟨27, 6, true, ((mkRat (143787) 1000000))⟩,
    ⟨17, 13, false, ((mkRat (434041) 500000))⟩,
    ⟨19, 12, true, ((mkRat (586531) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (104381) 125000))⟩,
    ⟨22, 7, true, ((mkRat (165537) 500000))⟩,
    ⟨28, 6, false, ((mkRat (218979) 500000))⟩,
    ⟨23, 12, false, ((mkRat (631237) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (16927) 25000))⟩],
    [((mkRat (9061) 12500), (mkRat (872909) 1000000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143787) 1000000), (mkRat (218979) 500000)), ((mkRat (165537) 500000), (mkRat (16927) 25000)), ((mkRat (61829) 62500), 1), ((mkRat (56401) 100000), (mkRat (302123) 500000)), ((mkRat (792913) 1000000), (mkRat (12671) 15625)), ((mkRat (967887) 1000000), 1), ((mkRat (586531) 1000000), (mkRat (631237) 1000000)), ((mkRat (104381) 125000), (mkRat (434041) 500000))]⟩⟩

def ppmp_node_rmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-65496093417) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-367733919151) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-1422991681) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-237579341823) 500000000000)),
    .box (0, 7, 9) true ((mkRat (-44466049237) 100000000000)),
    .box (1, 2, 9) true ((mkRat (-59898830997) 125000000000)),
    .box (1, 3, 9) true ((mkRat (-76319915461) 200000000000)),
    .box (1, 6, 7) true ((mkRat (1158374213) 50000000000)),
    .box (1, 6, 8) true ((mkRat (-72842488909) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (-2742306751) 62500000000)),
    .box (1, 7, 9) true ((mkRat (-119718178053) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-26402336029) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-5522407127) 15625000000)),
    .box (2, 6, 7) false ((mkRat (-48684503387) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-150910208577) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (-18904137497) 250000000000)),
    .box (2, 7, 9) true ((mkRat (-16442836453) 62500000000)),
    .box (2, 8, 9) true ((mkRat (-3492980649) 31250000000)),
    .box (3, 6, 8) false ((mkRat (-2717055533) 7812500000)),
    .box (3, 6, 9) false ((mkRat (-82971236227) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-702444729) 5000000000)),
    .box (4, 6, 9) true ((mkRat (-12111715251) 125000000000)),
    .box (6, 7, 9) true ((mkRat (-9790987209) 100000000000)),
    .box (6, 8, 9) true ((mkRat (3429138627) 62500000000))],
    ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (490397) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (489880317531) 500000000000))),
    (.floor (0, 3, 8) true, ((mkRat (13124333441) 15625000000))),
    (.floor (0, 4, 7) false, ((mkRat (455870525469) 500000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 9) true, ((mkRat (59898830997) 125000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (111991605973) 1000000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (11060629939) 15625000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (763633) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123477802889) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (227218816597) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (354192378853) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (104439826693) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (804931197699) 1000000000000))),
    (.cap (1, 6, 8) true .box, ((mkRat (247529181209) 500000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (110927692351) 1000000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (15368255109) 50000000000)))], #[⟨.relation (.fan (0, 1, 8) 9), [19, 15, 9], ⟨areaIndex (0, 1, 9), false, ((mkRat (521881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [25, 10, 14], ⟨areaIndex (2, 6, 8), false, ((mkRat (108233) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [26, 15, 17], ⟨areaIndex (1, 6, 9), false, ((mkRat (309059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 8⟩), [3, 1, 20, 18, 23], ⟨areaIndex (0, 1, 2), true, ((mkRat (11241) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [4, 1, 22, 18, 23], ⟨areaIndex (0, 1, 3), true, ((mkRat (816177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 8, 9⟩), [23, 29, 0, 9, 1], ⟨areaIndex (0, 4, 9), false, ((mkRat (130059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [2, 7, 3, 5, 21], ⟨areaIndex (0, 2, 8), true, ((mkRat (60291) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 6⟩), [10, 33, 12, 32, 24], ⟨areaIndex (0, 1, 6), true, ((mkRat (209417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 8, 9⟩), [11, 1, 15, 32, 29], ⟨areaIndex (1, 2, 8), true, ((mkRat (701331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 8, 9⟩), [13, 1, 27, 18, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (99867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [28, 34, 16, 7, 6], ⟨areaIndex (4, 8, 9), false, ((mkRat (6537) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [14, 8, 36, 17, 31], ⟨areaIndex (0, 6, 8), true, ((mkRat (146971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 6⟩), [30, 19, 37, 40, 35], ⟨areaIndex (1, 6, 8), false, ((mkRat (210841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [38, 9, 15, 7, 39], ⟨areaIndex (0, 1, 8), true, ((mkRat (352941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 9⟩), [39, 19, 15, 7, 38], ⟨areaIndex (0, 8, 9), false, ((mkRat (95093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 9⟩), [15, 40, 42, 17, 43], ⟨areaIndex (1, 6, 8), true, ((mkRat (834081) 1000000))⟩⟩]⟩, .interval 44 41⟩

def ppmp_node_rmmmpmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmmpmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmpmStage0SignData1 : List SignStep := (ppmp_node_rmmmpmStage0.signs.drop 0).take 8
def ppmp_node_rmmmpmStage0Facts1 : List SFact := ppmp_node_rmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmStage0Facts0
theorem ppmp_node_rmmmpmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts0 ppmp_node_rmmmpmStage0SignData1 = some ppmp_node_rmmmpmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmpmStage0SignData2 : List SignStep := (ppmp_node_rmmmpmStage0.signs.drop 8).take 8
def ppmp_node_rmmmpmStage0Facts2 : List SFact := ppmp_node_rmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmStage0Facts1
theorem ppmp_node_rmmmpmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts1 ppmp_node_rmmmpmStage0SignData2 = some ppmp_node_rmmmpmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmpmStage0SignData3 : List SignStep := (ppmp_node_rmmmpmStage0.signs.drop 16).take 6
def ppmp_node_rmmmpmStage0Facts3 : List SFact := ppmp_node_rmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmStage0Facts2
theorem ppmp_node_rmmmpmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts2 ppmp_node_rmmmpmStage0SignData3 = some ppmp_node_rmmmpmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts0 ppmp_node_rmmmpmStage0.signs = some ppmp_node_rmmmpmStage0Facts3 := by
  let chunks := ppmp_node_rmmmpmStage0SignData1 ++ (ppmp_node_rmmmpmStage0SignData2 ++ (ppmp_node_rmmmpmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts0 steps = some ppmp_node_rmmmpmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmpmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmpmStage0Signs2_checked (ppmp_node_rmmmpmStage0Signs3_checked)))

theorem ppmp_node_rmmmpmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmpmStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Seeds_checked : ppmp_node_rmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmpmStage0Seeds0_checked, ppmp_node_rmmmpmStage0Seeds1_checked, ppmp_node_rmmmpmStage0Seeds2_checked, ppmp_node_rmmmpmStage0Seeds3_checked, ppmp_node_rmmmpmStage0Seeds4_checked]

def ppmp_node_rmmmpmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨28, true, ((mkRat (67633813941) 250000000000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨39, true, ((mkRat (23270584663) 100000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨23, false, ((mkRat (208274374561) 1000000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨148, false, ((mkRat (456059201129) 1000000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨49, false, ((mkRat (141499) 250000))⟩,
    ⟨36, true, ((mkRat (193857) 1000000))⟩,
    ⟨68, true, ((mkRat (129313) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨348, true, ((mkRat (368079) 1000000))⟩,
    ⟨349, true, ((mkRat (129313) 1000000))⟩,
    ⟨236, true, ((mkRat (16891) 125000))⟩,
    ⟨38, false, ((mkRat (471001) 500000))⟩,
    ⟨39, true, ((mkRat (20417) 40000))⟩,
    ⟨123, true, ((mkRat (40141) 125000))⟩,
    ⟨469, true, ((mkRat (114409) 1000000))⟩,
    ⟨19, false, ((mkRat (4969) 8000))⟩,
    ⟨149, false, ((mkRat (185159) 500000))⟩,
    ⟨36, true, ((mkRat (23949) 100000))⟩,
    ⟨146, false, ((mkRat (278847) 1000000))⟩,
    ⟨49, true, ((mkRat (300409) 1000000))⟩,
    ⟨29, true, ((mkRat (58401) 250000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (152007) 1000000))⟩,
    ⟨348, true, ((mkRat (380161) 1000000))⟩,
    ⟨349, true, ((mkRat (34379) 250000))⟩,
    ⟨236, true, ((mkRat (39871) 250000))⟩,
    ⟨16, true, ((mkRat (99749) 1000000))⟩,
    ⟨39, true, ((mkRat (129657) 250000))⟩,
    ⟨123, true, ((mkRat (86371) 250000))⟩,
    ⟨469, true, ((mkRat (117571) 1000000))⟩,
    ⟨36, true, ((mkRat (120419) 500000))⟩,
    ⟨146, false, ((mkRat (139) 500))⟩,
    ⟨49, true, ((mkRat (303571) 1000000))⟩,
    ⟨29, true, ((mkRat (118601) 500000))⟩,
    ⟨37, true, ((mkRat (76033) 500000))⟩,
    ⟨347, true, ((mkRat (19359) 125000))⟩,
    ⟨348, true, ((mkRat (191103) 500000))⟩,
    ⟨349, true, ((mkRat (27781) 200000))⟩,
    ⟨236, true, ((mkRat (164897) 1000000))⟩,
    ⟨16, true, ((mkRat (25003) 250000))⟩,
    ⟨39, true, ((mkRat (520017) 1000000))⟩,
    ⟨123, true, ((mkRat (350897) 1000000))⟩,
    ⟨469, true, ((mkRat (7377) 62500))⟩,
    ⟨36, true, ((mkRat (120533) 500000))⟩,
    ⟨146, false, ((mkRat (277877) 1000000))⟩,
    ⟨49, true, ((mkRat (9501) 31250))⟩,
    ⟨29, true, ((mkRat (59451) 250000))⟩,
    ⟨37, true, ((mkRat (152463) 1000000))⟩,
    ⟨347, true, ((mkRat (38841) 250000))⟩,
    ⟨348, true, ((mkRat (382557) 1000000))⟩,
    ⟨349, true, ((mkRat (34783) 250000))⟩,
    ⟨236, true, ((mkRat (83003) 500000))⟩,
    ⟨16, true, ((mkRat (2001) 20000))⟩,
    ⟨39, true, ((mkRat (130061) 250000))⟩,
    ⟨123, true, ((mkRat (176003) 500000))⟩,
    ⟨469, true, ((mkRat (59051) 500000))⟩,
    ⟨36, true, ((mkRat (241103) 1000000))⟩,
    ⟨146, false, ((mkRat (138929) 500000))⟩,
    ⟨49, true, ((mkRat (152051) 500000))⟩,
    ⟨29, true, ((mkRat (118951) 500000))⟩,
    ⟨37, true, ((mkRat (152531) 1000000))⟩,
    ⟨347, true, ((mkRat (19431) 125000))⟩,
    ⟨348, true, ((mkRat (382617) 1000000))⟩,
    ⟨349, true, ((mkRat (139169) 1000000))⟩,
    ⟨236, true, ((mkRat (166221) 1000000))⟩,
    ⟨16, true, ((mkRat (12507) 125000))⟩,
    ⟨38, true, ((mkRat (577729) 1000000))⟩,
    ⟨39, true, ((mkRat (520281) 1000000))⟩,
    ⟨123, true, ((mkRat (352221) 1000000))⟩,
    ⟨469, true, ((mkRat (3691) 31250))⟩,
    ⟨36, true, ((mkRat (241109) 1000000))⟩,
    ⟨146, false, ((mkRat (55571) 200000))⟩,
    ⟨49, true, ((mkRat (19007) 62500))⟩,
    ⟨29, true, ((mkRat (118959) 500000))⟩,
    ⟨37, true, ((mkRat (76271) 500000))⟩,
    ⟨347, true, ((mkRat (77731) 500000))⟩,
    ⟨348, true, ((mkRat (382627) 1000000))⟩,
    ⟨349, true, ((mkRat (5567) 40000))⟩,
    ⟨236, true, ((mkRat (166261) 1000000))⟩,
    ⟨16, true, ((mkRat (100057) 1000000))⟩,
    ⟨168, true, ((mkRat (158139) 1000000))⟩,
    ⟨389, true, ((mkRat (7501) 62500))⟩,
    ⟨38, true, ((mkRat (577739) 1000000))⟩,
    ⟨39, true, ((mkRat (520287) 1000000))⟩,
    ⟨123, true, ((mkRat (352261) 1000000))⟩,
    ⟨469, true, ((mkRat (59057) 500000))⟩,
    ⟨379, true, ((mkRat (13511) 125000))⟩,
    ⟨36, true, ((mkRat (24111) 100000))⟩,
    ⟨46, false, ((mkRat (177441) 500000))⟩,
    ⟨169, true, ((mkRat (107033) 1000000))⟩,
    ⟨49, true, ((mkRat (152057) 500000))⟩,
    ⟨26, true, ((mkRat (52877) 500000))⟩,
    ⟨29, true, ((mkRat (237921) 1000000))⟩,
    ⟨37, true, ((mkRat (4767) 31250))⟩,
    ⟨347, true, ((mkRat (31093) 200000))⟩,
    ⟨134, true, ((mkRat (178489) 1000000))⟩,
    ⟨348, true, ((mkRat (382629) 1000000))⟩,
    ⟨349, true, ((mkRat (139177) 1000000))⟩,
    ⟨346, true, ((mkRat (179089) 1000000))⟩,
    ⟨236, true, ((mkRat (41567) 250000))⟩,
    ⟨168, true, ((mkRat (7907) 50000))⟩,
    ⟨79, true, ((mkRat (33563) 100000))⟩,
    ⟨389, true, ((mkRat (120017) 1000000))⟩,
    ⟨18, true, ((mkRat (38751) 100000))⟩,
    ⟨39, true, ((mkRat (520289) 1000000))⟩,
    ⟨123, true, ((mkRat (88067) 250000))⟩,
    ⟨468, true, ((mkRat (39313) 200000))⟩,
    ⟨36, true, ((mkRat (241111) 1000000))⟩,
    ⟨67, true, ((mkRat (159997) 1000000))⟩,
    ⟨13, true, ((mkRat (54271) 125000))⟩,
    ⟨29, true, ((mkRat (118961) 500000))⟩,
    ⟨37, true, ((mkRat (30509) 200000))⟩,
    ⟨236, true, ((mkRat (16627) 100000))⟩,
    ⟨123, true, ((mkRat (35227) 100000))⟩,
    ⟨379, true, ((mkRat (108089) 1000000))⟩,
    ⟨367, true, ((mkRat (2503) 20000))⟩]
theorem ppmp_node_rmmmpmStage0Records_eq : ppmp_node_rmmmpmStage0Records = ppmp_node_rmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmpmStage0Area0_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area1_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area2_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area3_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area4_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area5_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area6_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area7_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area8_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area9_checked :
    ppmp_node_rmmmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records (108,5) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Area_checked :
    ppmp_node_rmmmpmStage0.area.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 5)] ppmp_node_rmmmpmStage0Records_eq (by decide +kernel) ppmp_node_rmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmpmStage0Area0_checked, ppmp_node_rmmmpmStage0Area1_checked, ppmp_node_rmmmpmStage0Area2_checked, ppmp_node_rmmmpmStage0Area3_checked, ppmp_node_rmmmpmStage0Area4_checked, ppmp_node_rmmmpmStage0Area5_checked, ppmp_node_rmmmpmStage0Area6_checked, ppmp_node_rmmmpmStage0Area7_checked, ppmp_node_rmmmpmStage0Area8_checked, ppmp_node_rmmmpmStage0Area9_checked]

theorem ppmp_node_rmmmpmStage0Factors0_checked :
    (listSlice ppmp_node_rmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Factors1_checked :
    (listSlice ppmp_node_rmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Factors2_checked :
    (listSlice ppmp_node_rmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Factors3_checked :
    (listSlice ppmp_node_rmmmpmStage0.coordinate.factors (24,5)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Factors_checked : ppmp_node_rmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmpmStage0Factors0_checked, ppmp_node_rmmmpmStage0Factors1_checked, ppmp_node_rmmmpmStage0Factors2_checked, ppmp_node_rmmmpmStage0Factors3_checked]

def ppmp_node_rmmmpmStage0CutData1 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmpmStage0CutBox1 : Box := [((mkRat (54271) 125000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmpmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0CutData1 = some ppmp_node_rmmmpmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData2 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmpmStage0CutBox2 : Box := [((mkRat (256109) 500000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmpmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox1 ppmp_node_rmmmpmStage0CutData2 = some ppmp_node_rmmmpmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData3 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmpmStage0CutBox3 : Box := [((mkRat (256109) 500000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (613113) 1000000)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (354393) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmpmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox2 ppmp_node_rmmmpmStage0CutData3 = some ppmp_node_rmmmpmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData4 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmpmStage0CutBox4 : Box := [((mkRat (256109) 500000), (mkRat (884829) 1000000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (126241) 1000000), (mkRat (867143) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmpmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox3 ppmp_node_rmmmpmStage0CutData4 = some ppmp_node_rmmmpmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData5 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmpmStage0CutBox5 : Box := [((mkRat (256109) 500000), (mkRat (884829) 1000000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2827) 25000), (mkRat (377009) 500000)), ((mkRat (126241) 1000000), (mkRat (727351) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (787551) 1000000)), ((mkRat (211741) 500000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox4 ppmp_node_rmmmpmStage0CutData5 = some ppmp_node_rmmmpmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData6 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmpmStage0CutBox6 : Box := [((mkRat (256109) 500000), (mkRat (884829) 1000000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2827) 25000), (mkRat (377009) 500000)), ((mkRat (126241) 1000000), (mkRat (727351) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (494747) 1000000), (mkRat (745279) 1000000)), ((mkRat (696033) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox5 ppmp_node_rmmmpmStage0CutData6 = some ppmp_node_rmmmpmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData7 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmpmStage0CutBox7 : Box := [((mkRat (256109) 500000), (mkRat (884829) 1000000)), ((mkRat (99601) 250000), (mkRat (167543) 200000)), ((mkRat (104233) 1000000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (181563) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (2827) 25000), (mkRat (259407) 500000)), ((mkRat (11291) 40000), (mkRat (717411) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (494747) 1000000), (mkRat (345137) 500000)), ((mkRat (696033) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox6 ppmp_node_rmmmpmStage0CutData7 = some ppmp_node_rmmmpmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData8 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmpmStage0CutBox8 : Box := [((mkRat (256109) 500000), (mkRat (884829) 1000000)), ((mkRat (25637) 62500), (mkRat (167543) 200000)), ((mkRat (13877) 125000), (mkRat (226723) 1000000)), ((mkRat (96301) 1000000), (mkRat (137477) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120183) 1000000), (mkRat (242569) 500000)), ((mkRat (11291) 40000), (mkRat (717411) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (759311) 1000000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (494747) 1000000), (mkRat (345137) 500000)), ((mkRat (696033) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox7 ppmp_node_rmmmpmStage0CutData8 = some ppmp_node_rmmmpmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData9 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmpmStage0CutBox9 : Box := [((mkRat (169119) 250000), (mkRat (884829) 1000000)), ((mkRat (25637) 62500), (mkRat (80923) 100000)), ((mkRat (13877) 125000), (mkRat (226723) 1000000)), ((mkRat (21021) 200000), (mkRat (137477) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120183) 1000000), (mkRat (242569) 500000)), ((mkRat (11291) 40000), (mkRat (717411) 1000000)), ((mkRat (948719) 1000000), 1), ((mkRat (490623) 1000000), (mkRat (38313) 62500)), ((mkRat (195083) 250000), (mkRat (408623) 500000)), ((mkRat (896491) 1000000), 1), ((mkRat (494747) 1000000), (mkRat (345137) 500000)), ((mkRat (696033) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox8 ppmp_node_rmmmpmStage0CutData9 = some ppmp_node_rmmmpmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData10 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmpmStage0CutBox10 : Box := [((mkRat (169119) 250000), (mkRat (884829) 1000000)), ((mkRat (25637) 62500), (mkRat (80923) 100000)), ((mkRat (13877) 125000), (mkRat (94821) 500000)), ((mkRat (21021) 200000), (mkRat (137477) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120183) 1000000), (mkRat (242569) 500000)), ((mkRat (11291) 40000), (mkRat (717411) 1000000)), ((mkRat (978011) 1000000), 1), ((mkRat (267191) 500000), (mkRat (15171) 25000)), ((mkRat (195083) 250000), (mkRat (814739) 1000000)), ((mkRat (896491) 1000000), 1), ((mkRat (494747) 1000000), (mkRat (345137) 500000)), ((mkRat (696033) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox9 ppmp_node_rmmmpmStage0CutData10 = some ppmp_node_rmmmpmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData11 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmpmStage0CutBox11 : Box := [((mkRat (169119) 250000), (mkRat (109709) 125000)), ((mkRat (25637) 62500), (mkRat (80923) 100000)), ((mkRat (13877) 125000), (mkRat (94821) 500000)), ((mkRat (21021) 200000), (mkRat (137477) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (120183) 1000000), (mkRat (242569) 500000)), ((mkRat (11291) 40000), (mkRat (717411) 1000000)), ((mkRat (978011) 1000000), 1), ((mkRat (267191) 500000), (mkRat (15171) 25000)), ((mkRat (195083) 250000), (mkRat (814739) 1000000)), ((mkRat (188219) 200000), 1), ((mkRat (550527) 1000000), (mkRat (345137) 500000)), ((mkRat (198601) 250000), (mkRat (868947) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox10 ppmp_node_rmmmpmStage0CutData11 = some ppmp_node_rmmmpmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData12 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmpmStage0CutBox12 : Box := [((mkRat (169119) 250000), (mkRat (109709) 125000)), ((mkRat (25637) 62500), (mkRat (80923) 100000)), ((mkRat (13877) 125000), (mkRat (94821) 500000)), ((mkRat (21021) 200000), (mkRat (137477) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7767) 62500), (mkRat (483681) 1000000)), ((mkRat (148769) 500000), (mkRat (701983) 1000000)), ((mkRat (978011) 1000000), 1), ((mkRat (267191) 500000), (mkRat (15171) 25000)), ((mkRat (195083) 250000), (mkRat (814739) 1000000)), ((mkRat (188219) 200000), 1), ((mkRat (550527) 1000000), (mkRat (653457) 1000000)), ((mkRat (198601) 250000), (mkRat (868947) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut12_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox11 ppmp_node_rmmmpmStage0CutData12 = some ppmp_node_rmmmpmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData13 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmpmStage0CutBox13 : Box := [((mkRat (169119) 250000), (mkRat (109709) 125000)), ((mkRat (490397) 1000000), (mkRat (80923) 100000)), ((mkRat (28731) 250000), (mkRat (94821) 500000)), ((mkRat (21021) 200000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7767) 62500), (mkRat (451389) 1000000)), ((mkRat (148769) 500000), (mkRat (701983) 1000000)), ((mkRat (978011) 1000000), 1), ((mkRat (267191) 500000), (mkRat (15171) 25000)), ((mkRat (792913) 1000000), (mkRat (814739) 1000000)), ((mkRat (188219) 200000), 1), ((mkRat (550527) 1000000), (mkRat (653457) 1000000)), ((mkRat (198601) 250000), (mkRat (868947) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut13_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox12 ppmp_node_rmmmpmStage0CutData13 = some ppmp_node_rmmmpmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData14 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmmmpmStage0CutBox14 : Box := [((mkRat (9061) 12500), (mkRat (109709) 125000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7767) 62500), (mkRat (451389) 1000000)), ((mkRat (148769) 500000), (mkRat (701983) 1000000)), ((mkRat (61829) 62500), 1), ((mkRat (267191) 500000), (mkRat (15171) 25000)), ((mkRat (792913) 1000000), (mkRat (814739) 1000000)), ((mkRat (188219) 200000), 1), ((mkRat (550527) 1000000), (mkRat (653457) 1000000)), ((mkRat (198601) 250000), (mkRat (868947) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut14_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox13 ppmp_node_rmmmpmStage0CutData14 = some ppmp_node_rmmmpmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData15 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 70).take 5
def ppmp_node_rmmmpmStage0CutBox15 : Box := [((mkRat (9061) 12500), (mkRat (872909) 1000000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (7767) 62500), (mkRat (451389) 1000000)), ((mkRat (148769) 500000), (mkRat (701983) 1000000)), ((mkRat (61829) 62500), 1), ((mkRat (56401) 100000), (mkRat (302123) 500000)), ((mkRat (792913) 1000000), (mkRat (12671) 15625)), ((mkRat (967887) 1000000), 1), ((mkRat (550527) 1000000), (mkRat (653457) 1000000)), ((mkRat (198601) 250000), (mkRat (868947) 1000000))]
theorem ppmp_node_rmmmpmStage0Cut15_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox14 ppmp_node_rmmmpmStage0CutData15 = some ppmp_node_rmmmpmStage0CutBox15 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData16 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 75).take 5
def ppmp_node_rmmmpmStage0CutBox16 : Box := [((mkRat (9061) 12500), (mkRat (872909) 1000000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143787) 1000000), (mkRat (451389) 1000000)), ((mkRat (165537) 500000), (mkRat (701983) 1000000)), ((mkRat (61829) 62500), 1), ((mkRat (56401) 100000), (mkRat (302123) 500000)), ((mkRat (792913) 1000000), (mkRat (12671) 15625)), ((mkRat (967887) 1000000), 1), ((mkRat (586531) 1000000), (mkRat (653457) 1000000)), ((mkRat (104381) 125000), (mkRat (434041) 500000))]
theorem ppmp_node_rmmmpmStage0Cut16_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox15 ppmp_node_rmmmpmStage0CutData16 = some ppmp_node_rmmmpmStage0CutBox16 := by
  decide +kernel

def ppmp_node_rmmmpmStage0CutData17 : List Cut := (ppmp_node_rmmmpmStage0.coordinate.updates.drop 80).take 3
def ppmp_node_rmmmpmStage0CutBox17 : Box := [((mkRat (9061) 12500), (mkRat (872909) 1000000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143787) 1000000), (mkRat (218979) 500000)), ((mkRat (165537) 500000), (mkRat (16927) 25000)), ((mkRat (61829) 62500), 1), ((mkRat (56401) 100000), (mkRat (302123) 500000)), ((mkRat (792913) 1000000), (mkRat (12671) 15625)), ((mkRat (967887) 1000000), 1), ((mkRat (586531) 1000000), (mkRat (631237) 1000000)), ((mkRat (104381) 125000), (mkRat (434041) 500000))]
theorem ppmp_node_rmmmpmStage0Cut17_checked : fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0CutBox16 ppmp_node_rmmmpmStage0CutData17 = some ppmp_node_rmmmpmStage0CutBox17 := by
  decide +kernel

theorem ppmp_node_rmmmpmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0.coordinate.updates = some ppmp_node_rmmmpmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmpmStage0CutData1 ++ (ppmp_node_rmmmpmStage0CutData2 ++ (ppmp_node_rmmmpmStage0CutData3 ++ (ppmp_node_rmmmpmStage0CutData4 ++ (ppmp_node_rmmmpmStage0CutData5 ++ (ppmp_node_rmmmpmStage0CutData6 ++ (ppmp_node_rmmmpmStage0CutData7 ++ (ppmp_node_rmmmpmStage0CutData8 ++ (ppmp_node_rmmmpmStage0CutData9 ++ (ppmp_node_rmmmpmStage0CutData10 ++ (ppmp_node_rmmmpmStage0CutData11 ++ (ppmp_node_rmmmpmStage0CutData12 ++ (ppmp_node_rmmmpmStage0CutData13 ++ (ppmp_node_rmmmpmStage0CutData14 ++ (ppmp_node_rmmmpmStage0CutData15 ++ (ppmp_node_rmmmpmStage0CutData16 ++ (ppmp_node_rmmmpmStage0CutData17))))))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmpmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmpmStage0CutBox17 = ppmp_node_rmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0Input updates = some ppmp_node_rmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut14_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut15_checked (fastRefineBox_compose ppmp_node_rmmmpmStage0Cut16_checked (ppmp_node_rmmmpmStage0Cut17_checked))))))))))))))))))

theorem ppmp_node_rmmmpmStage0Coordinate_checked :
    ppmp_node_rmmmpmStage0.coordinate.check .ppmp ppmp_node_rmmmpmStage0Input ppmp_node_rmmmpmStage0Facts3 ppmp_node_rmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmpmStage0Factors_checked ppmp_node_rmmmpmStage0Cuts_checked

theorem ppmp_node_rmmmpmStage0_checked : ppmp_node_rmmmpmStage0.check .ppmp ppmp_node_rmmmpmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmpmStage0Signs_checked ppmp_node_rmmmpmStage0Area_checked (ppmp_node_rmmmpmStage0Records_eq ▸ ppmp_node_rmmmpmStage0Coordinate_checked)

def ppmp_node_rmmmpmEndInput : Box := [((mkRat (9061) 12500), (mkRat (872909) 1000000)), ((mkRat (490397) 1000000), (mkRat (763633) 1000000)), ((mkRat (28731) 250000), (mkRat (78877) 500000)), ((mkRat (52981) 500000), (mkRat (128297) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (143787) 1000000), (mkRat (218979) 500000)), ((mkRat (165537) 500000), (mkRat (16927) 25000)), ((mkRat (61829) 62500), 1), ((mkRat (56401) 100000), (mkRat (302123) 500000)), ((mkRat (792913) 1000000), (mkRat (12671) 15625)), ((mkRat (967887) 1000000), 1), ((mkRat (586531) 1000000), (mkRat (631237) 1000000)), ((mkRat (104381) 125000), (mkRat (434041) 500000))]

def ppmp_node_rmmmpmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmpmEndSignData1 : List SignStep := (ppmp_node_rmmmpmEnd.signs.drop 0).take 8
def ppmp_node_rmmmpmEndFacts1 : List SFact := ppmp_node_rmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmEndFacts0
theorem ppmp_node_rmmmpmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts0 ppmp_node_rmmmpmEndSignData1 = some ppmp_node_rmmmpmEndFacts1 := by
  decide +kernel

def ppmp_node_rmmmpmEndSignData2 : List SignStep := (ppmp_node_rmmmpmEnd.signs.drop 8).take 8
def ppmp_node_rmmmpmEndFacts2 : List SFact := ppmp_node_rmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmEndFacts1
theorem ppmp_node_rmmmpmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts1 ppmp_node_rmmmpmEndSignData2 = some ppmp_node_rmmmpmEndFacts2 := by
  decide +kernel

def ppmp_node_rmmmpmEndSignData3 : List SignStep := (ppmp_node_rmmmpmEnd.signs.drop 16).take 8
def ppmp_node_rmmmpmEndFacts3 : List SFact := ppmp_node_rmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmpmEndFacts2
theorem ppmp_node_rmmmpmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts2 ppmp_node_rmmmpmEndSignData3 = some ppmp_node_rmmmpmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmmpmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts0 ppmp_node_rmmmpmEnd.signs = some ppmp_node_rmmmpmEndFacts3 := by
  let chunks := ppmp_node_rmmmpmEndSignData1 ++ (ppmp_node_rmmmpmEndSignData2 ++ (ppmp_node_rmmmpmEndSignData3))
  have hSteps : chunks = ppmp_node_rmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts0 steps = some ppmp_node_rmmmpmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmmpmEndSigns1_checked (replaySigns_compose ppmp_node_rmmmpmEndSigns2_checked (ppmp_node_rmmmpmEndSigns3_checked)))

theorem ppmp_node_rmmmpmEndSeeds0_checked :
    (listSlice ppmp_node_rmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndSeeds1_checked :
    (listSlice ppmp_node_rmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndSeeds2_checked :
    (listSlice ppmp_node_rmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndSeeds3_checked :
    (listSlice ppmp_node_rmmmpmEnd.area.seeds (24,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndSeeds_checked : ppmp_node_rmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmpmEndSeeds0_checked, ppmp_node_rmmmpmEndSeeds1_checked, ppmp_node_rmmmpmEndSeeds2_checked, ppmp_node_rmmmpmEndSeeds3_checked]

def ppmp_node_rmmmpmEndRecords : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (490397) 1000000))⟩,
    ⟨34, true, ((mkRat (489880317531) 500000000000))⟩,
    ⟨38, true, ((mkRat (13124333441) 15625000000))⟩,
    ⟨47, true, ((mkRat (455870525469) 500000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨129, true, ((mkRat (59898830997) 125000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (111991605973) 1000000000000))⟩,
    ⟨18, false, ((mkRat (11060629939) 15625000000))⟩,
    ⟨28, false, ((mkRat (763633) 1000000))⟩,
    ⟨34, false, ((mkRat (123477802889) 125000000000))⟩,
    ⟨38, false, ((mkRat (227218816597) 250000000000))⟩,
    ⟨48, false, ((mkRat (354192378853) 500000000000))⟩,
    ⟨123, false, ((mkRat (104439826693) 200000000000))⟩,
    ⟨128, false, ((mkRat (804931197699) 1000000000000))⟩,
    ⟨168, false, ((mkRat (247529181209) 500000000000))⟩,
    ⟨189, false, ((mkRat (110927692351) 1000000000000))⟩,
    ⟨478, false, ((mkRat (15368255109) 50000000000))⟩,
    ⟨19, false, ((mkRat (521881) 1000000))⟩,
    ⟨268, false, ((mkRat (108233) 250000))⟩,
    ⟨169, false, ((mkRat (309059) 1000000))⟩,
    ⟨12, true, ((mkRat (11241) 31250))⟩,
    ⟨13, true, ((mkRat (816177) 1000000))⟩,
    ⟨49, false, ((mkRat (130059) 250000))⟩,
    ⟨28, true, ((mkRat (60291) 125000))⟩,
    ⟨16, true, ((mkRat (209417) 1000000))⟩,
    ⟨128, true, ((mkRat (701331) 1000000))⟩,
    ⟨148, true, ((mkRat (99867) 1000000))⟩,
    ⟨489, false, ((mkRat (6537) 62500))⟩,
    ⟨68, true, ((mkRat (146971) 1000000))⟩,
    ⟨168, false, ((mkRat (210841) 500000))⟩,
    ⟨18, true, ((mkRat (352941) 500000))⟩,
    ⟨89, false, ((mkRat (95093) 1000000))⟩,
    ⟨168, true, ((mkRat (834081) 1000000))⟩]
theorem ppmp_node_rmmmpmEndRecords_eq : ppmp_node_rmmmpmEndRecords = ppmp_node_rmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmpmEndArea0_checked :
    ppmp_node_rmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 ppmp_node_rmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndArea1_checked :
    ppmp_node_rmmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 ppmp_node_rmmmpmEndRecords (12,4) = true := by
  decide +kernel

theorem ppmp_node_rmmmpmEndArea_checked :
    ppmp_node_rmmmpmEnd.area.check .ppmp ppmp_node_rmmmpmEndInput ppmp_node_rmmmpmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmpmEndRecords [(0, 12), (12, 4)] ppmp_node_rmmmpmEndRecords_eq (by decide +kernel) ppmp_node_rmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmpmEndArea0_checked, ppmp_node_rmmmpmEndArea1_checked]

theorem ppmp_node_rmmmpmEnd_checked : ppmp_node_rmmmpmEnd.check .ppmp ppmp_node_rmmmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmmpmEndSigns_checked ppmp_node_rmmmpmEndArea_checked
  rw [← ppmp_node_rmmmpmEndRecords_eq]
  decide +kernel

def ppmp_node_rmmmpm : Branch :=
  .refine ppmp_node_rmmmpmStage0 (.area ppmp_node_rmmmpmEnd)

theorem ppmp_node_rmmmpm_checked : ppmp_node_rmmmpm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  change ppmp_node_rmmmpmStage0.check .ppmp ppmp_node_rmmmpmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) && (ppmp_node_rmmmpmEnd.check .ppmp ppmp_node_rmmmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))) = true
  rw [ppmp_node_rmmmpmStage0_checked, ppmp_node_rmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
